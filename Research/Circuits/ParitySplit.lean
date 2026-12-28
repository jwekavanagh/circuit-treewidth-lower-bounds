import Research.Circuits.LookupBank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Research.ParitySplit
open Research.B2 Research.LookupBank Finset

variable {n r m : ℕ}

def dot : {n : ℕ} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | _+1, a, x => (a 0 && x 0) ^^ dot (fun i => a i.succ) (fun i => x i.succ)

def flip (i : Fin n) (a : Bits n) : Bits n :=
  fun j => if j = i then !(a j) else a j

theorem toggle (i : Fin n) (a x : Bits n) :
    dot (flip i a) x = (x i ^^ dot a x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dot,flip]
      cases a 0 <;> cases x 0 <;> simp
    · have t : (fun k : Fin n => flip j.succ a k.succ) =
          flip j (fun k => a k.succ) := by funext k; simp [flip]
      rw [dot,dot,t,ih]
      simp only [flip,Ne.symm (Fin.succ_ne_zero j),ite_false]
      exact Bool.xor_left_comm _ _ _

def sign (a x : Bits n) : ℤ := if dot a x then -1 else 1

theorem orthogonal (x y : Bits n) :
    (∑ a, sign a x * sign a y) = if x = y then (2:ℤ)^n else 0 := by
  split
  next eq =>
    subst y
    have h (a : Bits n) : sign a x * sign a x = 1 := by
      unfold sign; split <;> decide
    simp [h,Bits]
  next ne =>
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! no
      exact ne (funext no)
    let e := Function.Involutive.toPerm (flip i) (by
      intro a; funext j; by_cases h : j = i <;> simp [flip,h])
    have eq : (∑ a, sign a x * sign a y) = ∑ a, -(sign a x * sign a y) := by
      apply Fintype.sum_equiv e
      intro a
      change sign a x * sign a y = -(sign (flip i a) x * sign (flip i a) y)
      unfold sign
      rw [toggle,toggle]
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi
      all_goals cases dot a x <;> cases dot a y <;> decide
    rw [sum_neg_distrib] at eq
    omega

def imbalance (s : Finset (Bits n)) (a : Bits n) : ℤ := ∑ x ∈ s, sign a x

theorem moment (s : Finset (Bits n)) :
    (∑ a, imbalance s a ^ 2) = s.card * (2:ℤ)^n := by
  simp only [imbalance,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl (g := fun _ => (2:ℤ)^n) ?_).trans (by simp)
  intro x hx
  rw [sum_comm]
  simp [orthogonal,hx]

variable {I : Type} [Fintype I] [DecidableEq I]

def bucket (f : Bits n → I) (i : I) := univ.filter fun x => f x = i

theorem splitAll (f : Bits n → I) :
    ∃ a : Bits n, ∀ i, imbalance (bucket f i) a ^ 2 ≤ (2:ℤ)^n := by
  let E := fun a => ∑ i, imbalance (bucket f i) a ^ 2
  have total : ∑ a, E a = ∑ _a : Bits n, (2:ℤ)^n := by
    unfold E
    rw [sum_comm]
    simp only [moment,← sum_mul]
    have count : (∑ i, ((bucket f i).card : ℤ)) = ∑ _x : Bits n, (1:ℤ) := by
      simpa [bucket] using sum_fiberwise (univ : Finset (Bits n)) f (fun _ => (1:ℤ))
    rw [count]
    simp
  obtain ⟨a,ha⟩ : ∃ a, E a ≤ (2:ℤ)^n := by
    by_contra! bad
    exact (ne_of_lt (sum_lt_sum_of_nonempty univ_nonempty (fun a _ => bad a))) total.symm
  exact ⟨a,fun i => (single_le_sum (f := fun i => imbalance (bucket f i) a ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans ha⟩

omit [Fintype I] in
theorem child (f : Bits n → I) (a : Bits n) (i : I) (b : Bool) (B : ℕ)
    (bound : (2:ℤ)^n ≤ (B:ℤ)^2) (good : imbalance (bucket f i) a ^ 2 ≤ (2:ℤ)^n) :
    (bucket f i).card + B ≤ 2*((bucket (fun x => (f x,dot a x)) (i,b)).card+B) := by
  have e : (2:ℤ)*((bucket (fun x => (f x,dot a x)) (i,b)).card:ℤ) =
      (bucket f i).card + (if b then -1 else 1)*imbalance (bucket f i) a := by
    calc
      _ = ∑ x ∈ bucket f i, if dot a x = b then (2:ℤ) else 0 := by
        rw [← sum_filter]
        simp [bucket,filter_filter,mul_comm]
      _ = ∑ x ∈ bucket f i, ((1:ℤ)+(if b then -1 else 1)*sign a x) := by
        apply sum_congr rfl
        intro x _
        unfold sign
        cases b <;> cases dot a x <;> decide
      _ = _ := by rw [sum_add_distrib,← mul_sum]; simp [imbalance]
  have lo : -(B:ℤ) ≤ imbalance (bucket f i) a := by
    by_contra! h; nlinarith
  have hi : imbalance (bucket f i) a ≤ (B:ℤ) := by
    by_contra! h; nlinarith
  cases b <;> simp at e <;> omega

variable {A : Set (Table n)} {k : ℕ}

theorem parity (h : Store A k) (a : Bits m) (u : Fin m → Table n) (hu : ∀ i, u i ∈ A) :
    Store (insert (fun x => dot a (fun i => u i x)) A) (k+m) := by
  induction m with
  | zero => exact h.constant false
  | succ m ih =>
    let t := fun x => dot (fun i : Fin m => a i.succ) (fun i => u i.succ x)
    have prev := ih (fun i => a i.succ) (fun i => u i.succ) (fun i => hu i.succ)
    have add := prev.gate (f := u 0) (g := t) (fun v w => (a 0 && v) ^^ w)
      (Or.inr (hu 0)) (Or.inl rfl)
    exact add.keep (fun _ hf => hf.imp_right Or.inr) (by omega)

def raw (n : ℕ) := Set.range (fun i : Fin n => fun x : Bits n => x i)

theorem refineBuckets (r B d : ℕ) (bound : (2:ℤ)^n ≤ (B:ℤ)^2)
    (f : Bits n → I) (size : ∀ i, 2^r*d ≤ (bucket f i).card+B)
    (h : Store A k) (inputs : raw n ⊆ A) :
    ∃ (C : Set (Table n)) (u : Fin r → Table n), A ⊆ C ∧ Store C (k+r*n) ∧
      (∀ i, u i ∈ C) ∧ ∀ i w, d ≤ (bucket (fun x => (f x,fun t => u t x)) (i,w)).card+B := by
  induction r generalizing I A k with
  | zero =>
    refine ⟨A,Fin.elim0,Set.Subset.refl _,by simpa using h,fun i => Fin.elim0 i,?_⟩
    intro i w
    have e : bucket (fun x => (f x,fun t : Fin 0 => (Fin.elim0 t : Table n) x)) (i,w) =
        bucket f i := by
      ext x
      simp [bucket,Subsingleton.elim (fun t : Fin 0 => (Fin.elim0 t : Table n) x) w]
    rw [e]
    simpa using size i
  | succ r ih =>
    obtain ⟨a,good⟩ := splitAll f
    let g := fun x => (f x,dot a x)
    have step : ∀ i, 2^r*d ≤ (bucket g i).card+B := by
      rintro ⟨i,b⟩
      have le := (size i).trans (child f a i b B bound (good i))
      rw [pow_succ',mul_assoc] at le
      exact Nat.le_of_mul_le_mul_left le (by decide)
    have next := parity h a (fun i x => x i) (fun i => inputs ⟨i,rfl⟩)
    obtain ⟨C,u,sub,hc,hu,hd⟩ := ih g step next (fun _ hx => Or.inr (inputs hx))
    let v : Fin (r+1) → Table n := Fin.cases (dot a) u
    refine ⟨C,v,fun _ hx => sub (Or.inr hx),by rw [add_mul,one_mul]; convert hc using 1; omega,
      Fin.cases (sub (Or.inl rfl)) hu,?_⟩
    intro i w
    refine (hd (i,w 0) (fun j => w j.succ)).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro x hx
    simp only [bucket,mem_filter,g,Prod.mk.injEq] at hx ⊢
    exact ⟨hx.1,hx.2.1.1,funext (Fin.cases hx.2.1.2 (fun j => congrFun hx.2.2 j))⟩

theorem encode {q a : ℕ} (h : q ≤ 2^a) : Nonempty (Fin q ↪ Bits a) :=
  Function.Embedding.nonempty_of_card_le (by simpa [Bits] using h)

theorem family {q p l a b c s B : ℕ} (side : Bits n → Bool)
    (bound : (2:ℤ)^n ≤ (B:ℤ)^2)
    (size : ∀ i, 2^(a+b+c)*(B+1) ≤ (bucket side i).card+B)
    (hq : 0 < q) (hp : 0 < p) (qa : q ≤ 2^a) (pb : p ≤ 2^b) (lc : l ≤ 2^c)
    (cap : (a+b+c)*n+cost a b c q p l ≤ s) :
    ∃ words : Data q p l → Table n,
      (∀ v d e, (∀ x, side x = v → words d x = words e x) → d = e) ∧
      ∀ d, MCSP (words d) s := by
  obtain ⟨hi⟩ := encode qa
  obtain ⟨mi⟩ := encode pb
  obtain ⟨lo⟩ := encode lc
  simp only [pow_add,mul_assoc] at size
  obtain ⟨A,H,sh,hH,ah,dh⟩ := refineBuckets a B _ bound side size (start n)
    (Set.Subset.refl (raw n))
  obtain ⟨D,M,sm,hM,am,dm⟩ := refineBuckets b B _ bound (fun x => (side x,fun t => H t x)) (fun i => dh i.1 i.2) hH sh
  obtain ⟨E,L,sl,hL,al,dl⟩ := refineBuckets c B _ bound (fun x => ((side x,fun t => H t x),fun t => M t x)) (fun i => dm i.1 i.2) hM (sh.trans sm)
  have cover : Covers H M L hi mi lo side := by
    intro v j i z
    have pos := dl ((v,hi j),mi i) (lo z)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (bucket
      (fun x => (((side x,fun t => H t x),fun t => M t x),fun t => L t x))
      (((v,hi j),mi i),lo z)).card from by omega)
    simp only [bucket,mem_filter,Prod.mk.injEq] at hx
    exact ⟨x,hx.2.1.1.1,hx.2.1.1.2,hx.2.1.2,hx.2.2⟩
  refine ⟨packed H M L hi mi lo,recover H M L hi mi lo hi.injective mi.injective lo.injective
    side cover,fun d => ?_⟩
  obtain ⟨w,e,le⟩ := physical H M L hi mi lo hL (fun i => sl (sm (ah i)))
    (fun i => sl (am i)) al hq hp d
  simp only [add_mul,zero_add] at cap le
  exact ⟨w,e,le.trans cap⟩

end Research.ParitySplit

#print axioms Research.ParitySplit.toggle
#print axioms Research.ParitySplit.orthogonal
#print axioms Research.ParitySplit.moment
#print axioms Research.ParitySplit.splitAll
#print axioms Research.ParitySplit.child
#print axioms Research.ParitySplit.parity
#print axioms Research.ParitySplit.refineBuckets
#print axioms Research.ParitySplit.encode
#print axioms Research.ParitySplit.family
