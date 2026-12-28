import Research.Circuits.DensityPieces

namespace Research.DensityBound
open Research.DensityPieces Research.DensityStep Research.SeparatorRank Finset

open scoped Classical
variable {V J U W : Type} [DecidableEq V] [Fintype V] [PartialOrder J] [Fintype J]
  [Fintype U] [Nonempty U] [Fintype W] [Nonempty W] {C : Net V}

/-- Apply the block accounting to all marked inputs. -/
theorem globalBound (D : C.Decomposition J) (w : ℕ) (width : ∀ b, (D.bag b).card ≤ w+1)
    (p Q M : ℕ) (pp : 1 ≤ p) (A : Finset (Word V)) (cap : A.card ≤ 2^M)
    (x : U → W → Word V) (ok : ∀ u i, x u i ∈ A)
    (leaf : ∀ (S Z P : Finset V), C.Closed Z S → Disjoint P S →
      (C.inputs ∩ S).card ≤ 3*p →
      ∃ h : U → ℕ, Fintype.card U * (C.inputs ∩ S).card * Q ≤
        (∑ u, h u)*Q + Fintype.card U * (C.inputs ∩ S).card * (3*p) ∧
        ∀ u, gain (Fintype.card W) (h u) * volume A (x u) (P ∪ S) ≤
          gain (Fintype.card W) (2*Z.card) * volume A (x u) P) :
    ∃ l : ℕ, l*p ≤ C.inputs.card ∧
      C.inputs.card * Q ≤ (4*(w+1)*l+M)*Q + C.inputs.card*(3*p) := by
  let F := fun u => volume A (x u)
  have pos (u : U) (P) : 0 ≤ F u P :=
    prod_nonneg fun i _ => (positive A (x u) (ok u) P i).le
  have cl : C.Closed ∅ univ := by intro v _ _ y _ _; simp
  have init : ∃ (h : U → ℕ) (l : ℕ), l*p ≤ C.inputs.card ∧
      Fintype.card U * C.inputs.card * Q ≤
        (∑ u, h u)*Q + Fintype.card U * C.inputs.card * (3*p) ∧
      ∀ u, gain (Fintype.card W) (h u) * F u univ ≤
        gain (Fintype.card W) (4*(w+1)*l) * F u ∅ := by
    by_cases big : p ≤ C.inputs.card
    · obtain ⟨h,l,hl,a,b⟩ := pieces D w width p Q (Fintype.card W) pp F pos leaf
        univ ∅ ∅ cl (by simp) (by simpa)
      rw [inter_univ,add_mul,one_mul] at hl
      exact ⟨h,l,by omega,by simpa using a,by simpa using b⟩
    · obtain ⟨h,a,b⟩ := leaf univ ∅ ∅ cl (by simp) (by rw [inter_univ]; omega)
      exact ⟨h,0,by simp,by simpa using a,by simpa [F] using b⟩
  obtain ⟨h,l,hl,a,b⟩ := init
  have limit (u : U) : h u ≤ 4*(w+1)*l+M := by
    have one : F u univ = 1 := by
      apply prod_eq_one
      intro i _
      have e : slice A univ (x u i) = {x u i} := by
        ext y
        rw [mem,mem_singleton]
        exact ⟨fun z => funext fun v => z.2 v (mem_univ v),by rintro rfl; exact ⟨ok u i,fun _ _ => rfl⟩⟩
      simp [e]
    have start : F u ∅ = (A.card : ℚ)^Fintype.card W := by
      simp [F,volume,slice]
    have ub : (A.card : ℚ) ≤ 2^M := by exact_mod_cast cap
    have e := b u
    rw [one,mul_one,start] at e
    have t := e.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ub (Fintype.card W)) (by unfold gain; positivity))
    unfold gain at t
    rw [← mul_pow,← pow_add,← pow_mul,← pow_mul] at t
    exact Nat.le_of_mul_le_mul_right ((pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp t)
      (Fintype.card_pos)
  have all := sum_le_sum (s := univ) (fun u _ => limit u)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at all
  refine ⟨l,hl,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := U))
  nlinarith only [a,Nat.mul_le_mul_right Q all]

theorem deficit {D M w Q k : ℕ} (pos : 0 < D) (hk : 1 ≤ k)
    (gap : D+k*M ≤ k*D)
    (trade : ∀ p : ℕ, 1 ≤ p → ∃ l : ℕ, l*p ≤ D ∧
      D*Q ≤ (4*(w+1)*l+M)*Q + D*(3*p)) :
    Q ≤ 96*k^2*(w+1) := by
  let p := Q/(6*k)
  have div : 6*k*p ≤ Q := Nat.mul_div_le _ _
  have rem : Q < 6*k*(p+1) := by
    have := Nat.mod_lt Q (show 0 < 6*k by omega)
    have e := Nat.mod_add_div Q (6*k)
    unfold p
    nlinarith only [this,e]
  by_cases pp : 1 ≤ p
  · obtain ⟨l,h,t⟩ := trade p pp
    have drop : D*Q ≤ 8*k*(w+1)*l*Q := by
      nlinarith only [Nat.mul_le_mul_left k t,Nat.mul_le_mul_right Q gap,
        Nat.mul_le_mul_left D div]
    have qp : 0 < Q := by nlinarith only [pp,hk,div,Nat.mul_le_mul hk pp]
    have dl := Nat.le_of_mul_le_mul_right drop qp
    have pl : p ≤ 8*k*(w+1) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [Nat.mul_le_mul_right p dl,Nat.mul_le_mul_left (8*k*(w+1)) h]
    nlinarith only [rem,Nat.mul_le_mul_left (6*k) pp,Nat.mul_le_mul_left (12*k) pl]
  · have zero : p = 0 := Nat.eq_zero_of_not_pos pp
    rw [zero] at rem
    nlinarith [Nat.mul_le_mul_left (k^2) (show 1 ≤ w+1 by omega)]

end Research.DensityBound
#print axioms Research.DensityBound.globalBound
#print axioms Research.DensityBound.deficit
