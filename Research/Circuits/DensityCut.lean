import Research.Circuits.DensityStep
import Research.Circuits.DensityNet

namespace Research.DensityCut
open Research.SeparatorRank Research.DensityStep Finset
open scoped Classical

variable {V Q I : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

def mix (S : Finset V) (x y : Word V) : Word V := fun v => if v ∈ S then x v else y v

omit [Fintype I] in
/-- Contribution for a specified record. The injection retains all unused
payload coordinates, and recovers the used ones from the mixed table. -/
theorem inject (A : Finset (Word V)) (P S : Finset V) (dis : Disjoint P S)
    (x : Word Q → Word V) (R : Finset Q)
    (read : ∀ i j, (∀ v ∈ S, x i v = x j v) → ∀ a ∈ R, i a = j a)
    (recorder : Word V → I)
    (glue : ∀ y ∈ A, ∀ z ∈ A, recorder y = recorder z → mix S y z ∈ A)
    (d : I) (i : Word Q) :
    let T := fun j => (slice A (P ∪ S) (x j)).filter (fun z => recorder z = d)
    (univ.filter (fun k => 0 < (T k).card)).card * (T i).card * 2^R.card ≤
      (slice A P (x i)).card * Fintype.card (Word Q) := by
  intro T
  let L := univ.filter (fun j => 0 < (T j).card)
  have lift (j) (hj : j ∈ L) (z) (hz : z ∈ T i) : mix S (x j) z ∈ slice A P (x i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hj).2
    obtain ⟨ay,ry⟩ := mem_filter.mp hy
    obtain ⟨az,rz⟩ := mem_filter.mp hz
    obtain ⟨my,ey⟩ := mem.mp ay
    obtain ⟨mz,ez⟩ := mem.mp az
    have e : mix S (x j) z = mix S y z := by
      funext v
      by_cases hv : v ∈ S
      · simp [mix,hv,ey v (mem_union_right _ hv)]
      · simp [mix,hv]
    rw [e]
    refine mem.mpr ⟨glue y my z mz (ry.trans rz.symm),?_⟩
    intro v hv
    rw [mix,ite_eq_right (disjoint_left.mp dis hv)]
    exact ez v (mem_union_left _ hv)
  let enc : (↥L × ↥(T i)) → ↥(slice A P (x i)) × (↥(univ \ R) → Bool) :=
    fun p => (⟨_,lift p.1 p.1.property p.2 p.2.property⟩,fun a => p.1.val a.val)
  have inj : Function.Injective enc := by
    rintro ⟨⟨j,hj⟩,⟨z,hz⟩⟩ ⟨⟨k,hk⟩,⟨w,hw⟩⟩ eq
    have e : mix S (x j) z = mix S (x k) w := congrArg (fun p => p.1.val) eq
    have same := read j k (by
      intro v hv
      simpa [mix,hv] using congrFun e v)
    have jk : j = k := by
      funext a
      by_cases ha : a ∈ R
      · exact same a ha
      · exact congrArg (fun p => p.2 ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩) eq
    have zw : z = w := by
      funext v
      by_cases hv : v ∈ S
      · have sub := mem_union_right P hv
        exact ((mem.mp (mem_filter.mp hz).1).2 v sub).trans
          ((mem.mp (mem_filter.mp hw).1).2 v sub).symm
      simpa [mix,hv] using congrFun e v
    subst k w
    rfl
  have h := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at h
  have b := Nat.mul_le_mul_right (2^R.card) h
  rw [mul_assoc (slice A P (x i)).card,← pow_add,card_sdiff_add_card_eq_card (subset_univ R),card_univ] at b
  simpa only [Word,Fintype.card_fun,Fintype.card_bool] using b

theorem rectangle (A : Finset (Word V)) (P S : Finset V) (dis : Disjoint P S)
    (x : Word Q → Word V) (ok : ∀ i, x i ∈ A) (R : Finset Q)
    (read : ∀ i j, (∀ v ∈ S, x i v = x j v) → ∀ a ∈ R, i a = j a)
    (recorder : Word V → I)
    (glue : ∀ y ∈ A, ∀ z ∈ A, recorder y = recorder z → mix S y z ∈ A) :
    ((2:ℚ)^R.card)^Fintype.card (Word Q) * volume A x (P ∪ S) ≤
      (Fintype.card I : ℚ)^Fintype.card (Word Q) * volume A x P := by
  let u := fun i d => ((slice A (P ∪ S) (x i)).filter (fun z => recorder z = d)).card
  have h := step A x ok P S (2^R.card) u (by
    intro i
    dsimp [u]
    exact le_of_eq (card_eq_sum_card_fiberwise (f := recorder) (fun _ _ => mem_univ _))) (inject A P S dis x R read recorder glue)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end Research.DensityCut
#print axioms Research.DensityCut.inject
#print axioms Research.DensityCut.rectangle
