import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Research.DensityMean
open Finset
open scoped Classical
variable {W : Type}

/-- Multiplicative averaging without logarithms. -/
theorem mean (s : Finset W) (f : W → ℚ) (m : ℚ) (hm : 0 ≤ m)
    (hf : ∀ x ∈ s, 0 ≤ f x) (h : ∑ x ∈ s, f x ≤ s.card * m) :
    ∏ x ∈ s, f x ≤ m ^ s.card := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases all : ∀ x ∈ s, f x ≤ m
    · calc
        _ ≤ ∏ _x ∈ s, m := prod_le_prod₀ hf all
        _ = _ := prod_const _
    simp only [not_forall, not_le] at all
    obtain ⟨x,hx,gt⟩ := all
    have small : ∃ y ∈ s, f y < m := by
      by_contra! no
      have lt := sum_lt_sum no ⟨x,hx,gt⟩
      simp only [sum_const,nsmul_eq_mul] at lt
      exact (not_lt_of_ge h) lt
    obtain ⟨y,hy,lt⟩ := small
    have ne : y ≠ x := by rintro rfl; exact lt.asymm gt
    let t := s.erase x
    have yt : y ∈ t := mem_erase.mpr ⟨ne,hy⟩
    let g := fun z => if z = y then f x + f y - m else f z
    have gy : g y = f x + f y - m := ite_eq_left rfl
    have other (i) (hi : i ∈ t.erase y) : g i = f i := ite_eq_right (mem_erase.mp hi).1
    have pos : ∀ i ∈ t, 0 ≤ g i := by
      intro i hi
      by_cases e : i = y
      · subst i; rw [gy]; linarith [hf y hy]
      rw [other i (mem_erase.mpr ⟨e,hi⟩)]
      exact hf i (mem_erase.mp hi).2
    have count : s.card = t.card + 1 := (card_erase_add_one hx).symm
    have add : ∑ i ∈ t, g i ≤ t.card * m := by
      rw [← add_sum_erase _ g yt,gy,sum_congr (s₁ := t.erase y) rfl other]
      rw [← add_sum_erase _ f hx,← add_sum_erase _ f yt,count] at h
      push_cast at h
      linarith
    have bound := ih t (erase_ssubset hx) g pos add
    rw [← mul_prod_erase _ g yt,gy,prod_congr (s₁ := t.erase y) rfl other] at bound
    rw [← mul_prod_erase _ f hx,← mul_prod_erase _ f yt,count,pow_succ']
    have nonneg := prod_nonneg (f := f) (s := t.erase y)
      (fun i hi => hf i (mem_erase.mp (mem_erase.mp hi).2).2)
    have pair : f x * f y ≤ m * (f x + f y - m) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr lt.le)]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right pair nonneg).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bound hm)

end Research.DensityMean
#print axioms Research.DensityMean.mean
