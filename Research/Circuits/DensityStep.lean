import Mathlib.Algebra.BigOperators.Field
import Research.Circuits.DensityMean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace Research.DensityStep
open Finset
open scoped Classical

variable {V I W : Type} [Fintype I] [Fintype W]
abbrev Word (V : Type) := V → Bool

noncomputable def slice (A : Finset (Word V)) (P : Finset V) (x : Word V) :=
  A.filter (fun y => ∀ v ∈ P, y v = x v)

theorem mem {A : Finset (Word V)} {P : Finset V} {x y : Word V} :
    y ∈ slice A P x ↔ y ∈ A ∧ ∀ v ∈ P, y v = x v := mem_filter

noncomputable def volume (A : Finset (Word V)) (x : W → Word V) (P : Finset V) : ℚ :=
  ∏ i, ((slice A P (x i)).card : ℚ)

omit [Fintype W] in
theorem positive (A : Finset (Word V)) (x : W → Word V) (ok : ∀ i, x i ∈ A)
    (P : Finset V) (i : W) : 0 < ((slice A P (x i)).card : ℚ) := by
  exact_mod_cast card_pos.mpr ⟨x i,mem.mpr ⟨ok i,fun _ _ => rfl⟩⟩

/-- For each rectangle, the active sample count times its fiber contribution
is bounded by the prior volume times the maximum projection multiplicity. -/
theorem charge (u : W → I → ℕ) (d : W → ℕ) (pos : ∀ i, 0 < d i) (H : ℕ)
    (bound : ∀ j i, (univ.filter (fun k => 0 < u k j)).card * u i j * H ≤
        d i * Fintype.card W) :
    ∑ i, ((∑ j, u i j : ℕ) : ℚ) / d i * H ≤
      (Fintype.card W : ℚ) * Fintype.card I := by
  simp only [Nat.cast_sum,sum_div,sum_mul]
  rw [sum_comm]
  have each (j : I) : ∑ i, (u i j : ℚ) / d i * H ≤ Fintype.card W := by
    let T := univ.filter (fun k => 0 < u k j)
    let f := fun i => (u i j : ℚ) / d i * H
    have eq : ∑ i, f i = ∑ i ∈ T, f i := by
      symm
      apply sum_subset (subset_univ T)
      intro i hi out
      have e : u i j = 0 := by
        by_contra! ne
        exact out (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero ne⟩)
      simp [f,e]
    change ∑ i, f i ≤ _
    rw [eq]
    by_cases h : T.Nonempty
    · have cp : 0 < (T.card : ℚ) := by exact_mod_cast card_pos.mpr h
      apply le_of_mul_le_mul_left _ cp
      rw [mul_sum]
      calc
        _ ≤ ∑ _i ∈ T, (Fintype.card W : ℚ) := by
          apply sum_le_sum
          intro i _
          have dp : 0 < (d i : ℚ) := by exact_mod_cast pos i
          dsimp [f]
          rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ dp,← mul_assoc,mul_comm _ (d i : ℚ)]
          exact_mod_cast bound j i
        _ = _ := by simp
    · simp [not_nonempty_iff_eq_empty.mp h]
  exact (sum_le_sum (s := univ) (fun j _ => each j)).trans (by simp [mul_comm])

theorem step [DecidableEq V] (A : Finset (Word V)) (x : W → Word V) (ok : ∀ i, x i ∈ A)
    (P S : Finset V) (H : ℕ) (u : W → I → ℕ)
    (cover : ∀ i, (slice A (P ∪ S) (x i)).card ≤ ∑ j, u i j)
    (bound : ∀ j i, (univ.filter (fun k => 0 < u k j)).card * u i j * H ≤
        (slice A P (x i)).card * Fintype.card W) :
    (H : ℚ)^Fintype.card W * volume A x (P ∪ S) ≤
      (Fintype.card I : ℚ)^Fintype.card W * volume A x P := by
  let d := fun i => (slice A P (x i)).card
  let g := fun i => (slice A (P ∪ S) (x i)).card
  let f := fun i => (g i : ℚ) / d i * H
  have dp (i) : 0 < (d i : ℚ) := positive A x ok P i
  have hf : ∑ i, f i ≤ (univ : Finset W).card * (Fintype.card I : ℚ) := by
    rw [card_univ]
    refine le_trans ?_ (charge u d (fun i => by exact_mod_cast dp i) H bound)
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast cover i) (dp i).le) (Nat.cast_nonneg _))
  have a := DensityMean.mean _ f _ (Nat.cast_nonneg _) (fun i _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (dp i).le) (Nat.cast_nonneg _)) hf
  rw [card_univ] at a
  have prod : 0 ≤ volume A x P := prod_nonneg fun i _ => (dp i).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a prod)
  unfold volume
  rw [← prod_mul_distrib,← card_univ, pow_card_mul_prod]
  apply prod_congr rfl
  intro i _
  dsimp [f,g,d]
  have h := (positive A x ok P i).ne'
  field_simp

end Research.DensityStep

#print axioms Research.DensityStep.charge
#print axioms Research.DensityStep.step
