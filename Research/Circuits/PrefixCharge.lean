import Research.Circuits.DensityCut
import Research.Circuits.DensityPieces

namespace Research.PrefixCharge
open Research.DensityStep Research.DensityCut Research.DensityPieces Finset
open scoped Classical
variable {V Q : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q]

def Small (A : Finset (Word V)) (P : Finset V) (L : ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Word V), (∀ i, f i ∈ A) →
    (∀ i j, i < j → mix P (f i) (f j) ∉ A) → k ≤ 2^L

omit [DecidableEq V] in
/-- Count by retaining the unused bits. -/
theorem fibers (x : Word Q → Word V) (S : Finset V) (R : Finset Q)
    (read : ∀ i j, (∀ v ∈ S, x i v = x j v) → ∀ a ∈ R, i a = j a)
    (T : Finset (Word V)) :
    (∑ i, (slice T S (x i)).card) * 2^R.card ≤ T.card * Fintype.card (Word Q) := by
  let F := fun i => slice T S (x i)
  let L := univ.sigma F
  let enc : ↥L → ↥T × (↥(univ \ R) → Bool) :=
    fun p => (⟨p.val.2,(mem.mp (mem_sigma.mp p.property).2).1⟩,fun a => p.val.1 a.val)
  have inj : Function.Injective enc := by
    rintro ⟨⟨i,u⟩,hu⟩ ⟨⟨j,v⟩,hv⟩ eq
    have same : u = v := congrArg (fun p => p.1.val) eq
    subst v
    have ij : i = j := by
      funext a
      by_cases ha : a ∈ R
      · apply read i j _ a ha
        intro b hb
        exact ((mem.mp (mem_sigma.mp hu).2).2 b hb).symm.trans
          ((mem.mp (mem_sigma.mp hv).2).2 b hb)
      exact congrArg (fun p => p.2 ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩) eq
    subst j
    rfl
  have h := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,L,card_sigma] at h
  have b := Nat.mul_le_mul_right (2^R.card) h
  rw [mul_assoc T.card,← pow_add,card_sdiff_add_card_eq_card (subset_univ R),card_univ] at b
  simpa only [Word,Fintype.card_fun,Fintype.card_bool] using b

theorem charge (A : Finset (Word V)) (P S : Finset V) (dis : Disjoint P S)
    (x : Word Q → Word V) (R : Finset Q)
    (read : ∀ i j, (∀ v ∈ S, x i v = x j v) → ∀ a ∈ R, i a = j a)
    (T : Finset (Word V)) (sub : T ⊆ A) :
    ∃ (k : ℕ) (f : Fin k → Word V), (∀ i, f i ∈ T) ∧
      (∀ i j, i < j → mix P (f i) (f j) ∉ A) ∧
      (∑ i, ((slice T (P ∪ S) (x i)).card : ℚ) / (slice A P (x i)).card * 2^R.card) ≤
        (Fintype.card (Word Q) : ℚ) * k := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases non : T.Nonempty
    · let d := fun z => (slice A P z).card
      obtain ⟨v,hv,least⟩ := exists_min_image T d non
      let hit := T.filter (fun z => mix P v z ∈ A)
      let rest := T \ hit
      have vh : v ∈ hit := mem_filter.mpr ⟨hv,by simpa [show mix P v v = v by funext b; simp [mix]] using sub hv⟩
      have smaller : rest ⊂ T :=
        ⟨sdiff_subset, fun rev => (mem_sdiff.mp (rev hv)).2 vh⟩
      obtain ⟨k,f,m,tri,pay⟩ := ih rest smaller (smaller.1.trans sub)
      refine ⟨k+1,Fin.cons v f,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hv
        | succ i => simpa using smaller.1 (m i)
      · intro i j lt
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ lt).elim
        | succ j =>
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero,Fin.cons_succ]
            exact fun h => (mem_sdiff.mp (m j)).2 (mem_filter.mpr ⟨smaller.1 (m j),h⟩)
          | succ i => simpa using tri i j (Fin.succ_lt_succ_iff.mp lt)
      have vp : 0 < (d v : ℚ) := by
        have p : 0 < (slice A P v).card := card_pos.mpr ⟨v,mem.mpr ⟨sub hv,fun _ _ => rfl⟩⟩
        exact_mod_cast p
      let Y := slice A P v
      have each (i : Word Q) :
          ((slice hit (P ∪ S) (x i)).card : ℚ) / d (x i) ≤ (slice Y S (x i)).card / (d v : ℚ) := by
        by_cases non : (slice hit (P ∪ S) (x i)).Nonempty
        · obtain ⟨z,hz⟩ := non
          have zz := mem.mp hz
          have de : d z = d (x i) := by
            have eq : slice A P z = slice A P (x i) := by
              ext y
              rw [mem,mem]
              exact and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb =>
                by rw [zz.2 b (mem_union_left _ hb)]
            exact congrArg card eq
          have le := least z (mem_filter.mp zz.1).1
          rw [de] at le
          have cnt : (slice hit (P ∪ S) (x i)).card ≤ (slice Y S (x i)).card := by
            apply card_le_card_of_injOn (mix P v)
            · intro y hy
              obtain ⟨m,e⟩ := mem.mp hy
              refine mem.mpr ⟨mem.mpr ⟨(mem_filter.mp m).2,?_⟩,?_⟩
              · intro b hb; simp [mix,hb]
              · intro b hb
                simp [mix,disjoint_right.mp dis hb,e b (mem_union_right _ hb)]
            · intro y hy u hu eq
              funext b
              by_cases hb : b ∈ P
              · exact ((mem.mp hy).2 b (mem_union_left _ hb)).trans
                  ((mem.mp hu).2 b (mem_union_left _ hb)).symm
              simpa [mix,hb] using congrFun eq b
          exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast cnt) vp (by exact_mod_cast le)
        · rw [not_nonempty_iff_eq_empty.mp non]
          simp only [card_empty,Nat.cast_zero,zero_div]
          exact div_nonneg (Nat.cast_nonneg _) vp.le
      have extra := sum_le_sum (s := univ) (fun i _ =>
        mul_le_mul_of_nonneg_right (each i) (by positivity : (0:ℚ) ≤ 2^R.card))
      have bound : (∑ i, ((slice Y S (x i)).card : ℚ) / d v * 2^R.card) ≤
          Fintype.card (Word Q) := by
        rw [← sum_mul,← sum_div,div_mul_eq_mul_div,div_le_iff₀ vp,← Nat.cast_sum,mul_comm _ (d v : ℚ)]
        exact_mod_cast fibers x S R read Y
      have split (i) : (slice T (P ∪ S) (x i)).card =
          (slice rest (P ∪ S) (x i)).card + (slice hit (P ∪ S) (x i)).card := by
        have eq : slice rest (P ∪ S) (x i) =
            slice T (P ∪ S) (x i) \ slice hit (P ∪ S) (x i) := by
          ext y
          simp only [mem_sdiff,mem,rest]
          tauto
        rw [eq,card_sdiff_add_card_eq_card]
        exact fun y hy => mem.mpr ⟨(mem_filter.mp (mem.mp hy).1).1,(mem.mp hy).2⟩
      simp only [split,Nat.cast_add,add_div,add_mul,sum_add_distrib,Nat.cast_one,mul_add,mul_one]
      exact add_le_add pay (extra.trans bound)
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact ⟨0,Fin.elim0,by simp,by simp,by simp [slice]⟩

theorem window (A : Finset (Word V)) (P S : Finset V) (dis : Disjoint P S)
    (x : Word Q → Word V) (ok : ∀ i, x i ∈ A) (R : Finset Q)
    (read : ∀ i j, (∀ v ∈ S, x i v = x j v) → ∀ a ∈ R, i a = j a)
    (L : ℕ) (small : Small A P L) :
    gain (Fintype.card (Word Q)) R.card * volume A x (P ∪ S) ≤
      gain (Fintype.card (Word Q)) L * volume A x P := by
  obtain ⟨k,f,m,t,b⟩ := charge A P S dis x R read A (by rfl)
  have ub : (k : ℚ) ≤ 2^L := by exact_mod_cast small k f m t
  let g := fun i => ((slice A (P ∪ S) (x i)).card : ℚ) / (slice A P (x i)).card * 2^R.card
  have h : ∑ i, g i ≤ ((univ : Finset (Word Q)).card : ℚ)*2^L := by
    rw [card_univ]
    exact b.trans (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg _))
  have a := DensityMean.mean _ g _ (by positivity) (fun i _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (positive A x ok P i).le) (by positivity)) h
  rw [card_univ] at a
  have prod : 0 ≤ volume A x P := prod_nonneg fun i _ => (positive A x ok P i).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a prod)
  unfold volume gain
  rw [← prod_mul_distrib,← card_univ,pow_card_mul_prod]
  apply prod_congr rfl
  intro i _
  dsimp [g]
  have h := (positive A x ok P i).ne'
  field_simp

end Research.PrefixCharge
#print axioms Research.PrefixCharge.window
#print axioms Research.PrefixCharge.fibers
#print axioms Research.PrefixCharge.charge
