import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Basic

namespace Research.OrderedWidth

open Finset

theorem chargeStep (k n t a b : ℕ) (prev : n^2 ≤ k*a) (now : t^2 ≤ b) :
    (n+t)^2 ≤ (k+1)*(a+b) := by
  by_cases zero : k = 0
  · subst k
    simp at prev
    simp [prev]
    omega
  have hk : 0 < k := Nat.pos_of_ne_zero zero
  apply Nat.le_of_mul_le_mul_left _ hk
  have x := Nat.mul_le_mul_left (k+1) prev
  have y := Nat.mul_le_mul_left (k*(k+1)) now
  have z : 2*n*(k*t) ≤ n^2 + (k*t)^2 := by
    have e : (2:ℤ)*n*(k*t) ≤ (n:ℤ)^2 + ((k:ℤ)*t)^2 := by
      nlinarith only [sq_nonneg ((n:ℤ) - k*t)]
    exact_mod_cast e
  nlinarith only [x,y,z]

section
variable {I : Type}

/-- Greedily eliminate the lightest row and all its targets. The chosen
diagonal is triangular regardless of the field or nonzero entries. -/
theorem triangleSelect (A : I → I → Prop) [DecidableRel A]
    (s : Finset I) (diag : ∀ i ∈ s, A i i) (cost : I → ℕ)
    (cover : ∀ i ∈ s, (s.filter (A i)).card ≤ cost i) :
    ∃ (k : ℕ) (f : Fin k → I), (∀ i, f i ∈ s) ∧
      (∀ i j, i < j → ¬ A (f i) (f j)) ∧ s.card^2 ≤ k * ∑ i ∈ s, cost i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases non : s.Nonempty
    · obtain ⟨v,hv,least⟩ := exists_min_image s cost non
      let hit := s.filter (A v)
      let rest := s \ hit
      have vh : v ∈ hit := mem_filter.mpr ⟨hv,diag v hv⟩
      have sub : hit ⊆ s := filter_subset _ _
      have smaller : rest ⊂ s :=
        ⟨sdiff_subset, fun rev => (mem_sdiff.mp (rev hv)).2 vh⟩
      have tail (i) (hi : i ∈ rest) : (rest.filter (A i)).card ≤ cost i :=
        le_trans (card_le_card (filter_subset_filter _ smaller.1)) (cover i (smaller.1 hi))
      obtain ⟨k,f,mem,tri,pay⟩ := ih rest smaller (fun i hi => diag i (smaller.1 hi)) tail
      refine ⟨k+1,Fin.cons v f,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hv
        | succ i => simpa using smaller.1 (mem i)
      · intro i j lt
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ lt).elim
        | succ j =>
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero,Fin.cons_succ]
            exact fun h => (mem_sdiff.mp (mem j)).2
              (mem_filter.mpr ⟨smaller.1 (mem j),h⟩)
          | succ i => simpa using tri i j (Fin.succ_lt_succ_iff.mp lt)
      · have costHit : hit.card^2 ≤ ∑ i ∈ hit, cost i := by
          have h := sum_le_sum (s := hit) (f := fun _ => hit.card) (g := cost)
            (fun i hi => (cover v hv).trans (least i (sub hi)))
          simpa [pow_two] using h
        have e := chargeStep k rest.card hit.card _ _ pay costHit
        unfold rest at e
        rw [card_sdiff_add_card_eq_card sub,sum_sdiff sub] at e
        exact e
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact ⟨0,Fin.elim0,by simp⟩

end


section
variable {I T : Type} [Fintype I]

/-- A matching of M inputs inside an accepted set of size K forces a
triangular submatrix of order at least M²/K. No symmetry is required. -/
theorem matchingTriangle (A : Finset T) (mix : I → I → T)
    (inj : ∀ i j u v, mix i j = mix u v → i = u ∧ j = v)
    (diag : ∀ i, mix i i ∈ A) :
    ∃ (k : ℕ) (f : Fin k → I),
      (∀ i j, i < j → mix (f i) (f j) ∉ A) ∧ (Fintype.card I)^2 ≤ k*A.card := by
  classical
  let edge := fun i j => mix i j ∈ A
  let row := fun i => univ.filter (edge i)
  let pairs : Finset (Σ _ : I, I) := univ.sigma row
  have count : pairs.card ≤ A.card := by
    apply card_le_card_of_injOn (fun p => mix p.1 p.2)
    · intro p hp
      exact (mem_filter.mp (mem_sigma.mp hp).2).2
    · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ he
      obtain ⟨rfl,rfl⟩ := inj i j u v he
      rfl
  obtain ⟨k,f,_,tri,lb⟩ := triangleSelect edge univ (fun i _ => diag i)
    (fun i => (row i).card) (fun _ _ => le_rfl)
  unfold pairs at count
  rw [card_sigma] at count
  exact ⟨k,f,tri,le_trans lb (Nat.mul_le_mul_left k count)⟩


/-- Clear one prefix coordinate at a time. Only zeroes strictly above
the diagonal are needed, over a field of arbitrary characteristic. -/
theorem triangularWidth {K Q : Type} [Field K] (k : ℕ) (s : Finset Q)
    (L : Fin k → Q → K) (R : Q → Fin k → K)
    (diag : ∀ i, ∑ q ∈ s, L i q * R q i ≠ 0)
    (zero : ∀ i j, i < j → ∑ q ∈ s, L i q * R q j = 0) :
    k ≤ s.card := by
  classical
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨q,hq,non⟩ : ∃ q ∈ s, L 0 q ≠ 0 := by
      by_contra! h
      exact diag 0 (sum_eq_zero (fun t ht => by rw [h t ht,zero_mul]))
    let U := fun (i : Fin k) t => L i.succ t - (L i.succ q / L 0 q)*L 0 t
    let V := fun t (j : Fin k) => R t j.succ
    have eq (i j : Fin k) :
        ∑ t ∈ s.erase q, U i t * V t j = ∑ t ∈ s, L i.succ t * R t j.succ := by
      have clear : U i q = 0 := by simp [U,div_mul_cancel₀ _ non]
      have add := add_sum_erase s (fun t => U i t * V t j) hq
      rw [clear,zero_mul,zero_add] at add
      rw [add]
      unfold U V
      simp_rw [sub_mul,mul_assoc]
      rw [sum_sub_distrib,← mul_sum,zero 0 j.succ (Fin.succ_pos j),mul_zero,sub_zero]
    have e := ih (s.erase q) U V
      (fun i => by rw [eq]; exact diag i.succ)
      (fun i j lt => by rw [eq]; exact zero _ _ (Fin.succ_lt_succ_iff.mpr lt))
    have count := card_erase_add_one hq
    omega

theorem matchingFactor {K Q : Type} [Field K] [Fintype Q]
    (A : Finset T) (mix : I → I → T)
    (inj : ∀ i j u v, mix i j = mix u v → i = u ∧ j = v)
    (diag : ∀ i, mix i i ∈ A) (L : Matrix I Q K) (R : Matrix Q I K)
    (support : ∀ i j, (L*R) i j ≠ 0 ↔ mix i j ∈ A) :
    (Fintype.card I)^2 ≤ Fintype.card Q*A.card := by
  obtain ⟨k,f,tri,lb⟩ := matchingTriangle A mix inj diag
  have bound := triangularWidth k univ (fun i q => L (f i) q) (fun q j => R q (f j))
    (fun i => (support _ _).mpr (diag _))
    (fun i j lt => by_contra fun nz => tri i j lt ((support _ _).mp nz))
  exact lb.trans (Nat.mul_le_mul_right _ bound)

theorem matchingCover {Q : Type} [Fintype Q] (A : Finset T) (mix : I → I → T)
    (inj : ∀ i j u v, mix i j = mix u v → i = u ∧ j = v)
    (diag : ∀ i, mix i i ∈ A) (L R : I → Q → Prop)
    (cover : ∀ i j, mix i j ∈ A ↔ ∃ q, L i q ∧ R j q) :
    (Fintype.card I)^2 ≤ Fintype.card Q*A.card := by
  obtain ⟨k,f,tri,lb⟩ := matchingTriangle A mix inj diag
  choose q l r using fun i => (cover (f i) (f i)).mp (diag _)
  have strict (i j) (lt : i < j) (eq : q i = q j) : False :=
    tri i j lt ((cover _ _).mpr ⟨q i,l i,eq.symm ▸ r j⟩)
  have one : Function.Injective q := by
    intro i j eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact (strict i j lt eq).elim
    · exact e
    · exact (strict j i gt eq.symm).elim
  have le := Fintype.card_le_of_injective _ one
  rw [Fintype.card_fin] at le
  exact lb.trans (Nat.mul_le_mul_right _ le)

end


section
variable {P I Q : Type}

/-- A read instruction can use arbitrary transitions for each of the
two bit values. A list imposes a fixed query order, with no uniformity
requirement across layers. -/
abbrev Read (P A : Type) := P × (Bool → A)

def readValues {A : Type} (steps : List (Read P A)) (x : P → Bool) : List A :=
  steps.map (fun t => t.2 (x t.1))

def joinBits (side : P → Bool) (words : I → P → Bool) (i j : I) :=
  fun p => if side p then words i p else words j p

def Recovers (side : P → Bool) (words : I → P → Bool) : Prop :=
  ∀ b i j, (∀ p, side p = b → words i p = words j p) → i = j

theorem joinInj {side : P → Bool} {words : I → P → Bool} (recover : Recovers side words)
    (i j u v : I) (e : joinBits side words i j = joinBits side words u v) :
    i = u ∧ j = v := by
  constructor
  · apply recover true
    intro p hp
    simpa [joinBits,hp] using congrFun e p
  · apply recover false
    intro p hp
    simpa [joinBits,hp] using congrFun e p

theorem joinSelf (side : P → Bool) (words : I → P → Bool) (i : I) :
    joinBits side words i i = words i := by
  funext p
  simp [joinBits]

theorem readJoin {A : Type} (side : P → Bool) (words : I → P → Bool)
    (first last : List (Read P A))
    (pre : ∀ t ∈ first, side t.1 = true) (post : ∀ t ∈ last, side t.1 = false)
    (i j : I) :
    readValues (first ++ last) (joinBits side words i j) =
      readValues first (words i) ++ readValues last (words j) := by
  unfold readValues
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro t ht
    simp [joinBits,pre t ht]
  · apply List.map_congr_left
    intro t ht
    simp [joinBits,post t ht]

def path : List (Q → Q → Prop) → Q → Q → Prop
  | [], s, t => s = t
  | f :: fs, s, t => ∃ u, f s u ∧ path fs u t

theorem pathAppend (xs ys : List (Q → Q → Prop)) (s t : Q) :
    path (xs ++ ys) s t ↔ ∃ u, path xs s u ∧ path ys u t := by
  induction xs generalizing s with
  | nil => simp [path]
  | cons x xs ih =>
    simp only [List.cons_append,path,ih]
    constructor
    · rintro ⟨u,hu,v,hv,e⟩
      exact ⟨v,⟨u,hu,hv⟩,e⟩
    · rintro ⟨v,⟨u,hu,hv⟩,e⟩
      exact ⟨u,hu,v,hv,e⟩

variable [Fintype I]

/-- Only the set of reachable states at this cut is charged. -/
theorem nondetWidth (A : Finset (P → Bool)) (side : P → Bool)
    (words : I → P → Bool) (recover : Recovers side words) (accepted : ∀ i, words i ∈ A)
    (first last : List (Read P (Q → Q → Prop))) (s t : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, path (readValues first x) s u → u ∈ cut)
    (correct : ∀ x, x ∈ A ↔ path (readValues (first ++ last) x) s t) :
    (Fintype.card I)^2 ≤ cut.card*A.card := by
  let L := fun i (q : ↥cut) => path (readValues first (words i)) s q.val
  let R := fun i (q : ↥cut) => path (readValues last (words i)) q.val t
  have cover (i j : I) : joinBits side words i j ∈ A ↔ ∃ q, L i q ∧ R j q := by
    rw [correct,readJoin side words first last pre post,pathAppend]
    constructor
    · rintro ⟨q,h,g⟩
      exact ⟨⟨q,reach _ _ h⟩,h,g⟩
    · rintro ⟨q,h,g⟩
      exact ⟨q.val,h,g⟩
  simpa using matchingCover A _ (joinInj recover)
    (fun i => by rw [joinSelf]; exact accepted i) L R cover

/-- Arbitrary field edge weights, with acceptance by a nonzero path
sum. Support of the prefix vector suffices at the distinguished cut. -/
theorem weightedWidth {K : Type} [Field K] [Fintype Q] [DecidableEq Q]
    (A : Finset (P → Bool)) (side : P → Bool)
    (words : I → P → Bool) (recover : Recovers side words) (accepted : ∀ i, words i ∈ A)
    (first last : List (Read P (Matrix Q Q K))) (s t : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, u ∉ cut → (readValues first x).prod s u = 0)
    (correct : ∀ x, x ∈ A ↔ (readValues (first ++ last) x).prod s t ≠ 0) :
    (Fintype.card I)^2 ≤ cut.card*A.card := by
  let L := Matrix.of (fun i (q : ↥cut) => (readValues first (words i)).prod s q.val)
  let R := Matrix.of (fun (q : ↥cut) i => (readValues last (words i)).prod q.val t)
  have support (i j : I) : (L*R) i j ≠ 0 ↔ joinBits side words i j ∈ A := by
    rw [correct,readJoin side words first last pre post,List.prod_append,
        Matrix.mul_apply,Matrix.mul_apply]
    have eq : (∑ q : ↥cut, L i q * R q j) =
        ∑ q ∈ cut, (readValues first (words i)).prod s q *
          (readValues last (words j)).prod q t := by
      exact Finset.sum_coe_sort cut (fun q => (readValues first (words i)).prod s q *
        (readValues last (words j)).prod q t)
    rw [eq,Finset.sum_subset (Finset.subset_univ cut)]
    intro q _ h
    rw [reach _ _ h,zero_mul]
  simpa using matchingFactor A _ (joinInj recover)
    (fun i => by rw [joinSelf]; exact accepted i) L R support

end

end Research.OrderedWidth

#print axioms Research.OrderedWidth.chargeStep
#print axioms Research.OrderedWidth.triangleSelect
#print axioms Research.OrderedWidth.matchingTriangle
#print axioms Research.OrderedWidth.matchingCover
#print axioms Research.OrderedWidth.joinInj
#print axioms Research.OrderedWidth.joinSelf
#print axioms Research.OrderedWidth.readJoin
#print axioms Research.OrderedWidth.pathAppend
#print axioms Research.OrderedWidth.nondetWidth
#print axioms Research.OrderedWidth.weightedWidth
#print axioms Research.OrderedWidth.triangularWidth
#print axioms Research.OrderedWidth.matchingFactor
