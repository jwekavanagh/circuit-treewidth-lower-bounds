import Research.Circuits.HashLoad

namespace Research.PrefixLoad
open Research.LookupBank Research.HashLoad Finset
open scoped Classical
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem second (B : Finset X) (f : X → Y) (Q : ℕ) :
    2*Q*B.card^2 ≤ (B.image f).card*B.card^2 +
      Q^2*(B.card + ∑ x ∈ B, ∑ y ∈ B, hit f x y) := by
  let d := fun z => (B.filter (fun x => f x = z)).card
  have pair (x : X) (hx : x ∈ B) : d (f x) = 1 + ∑ y ∈ B, hit f x y := by
    have e : B.filter (fun y => f y = f x) =
        insert x (B.filter (fun y => x ≠ y ∧ f x = f y)) := by
      ext y
      by_cases h : x = y
      · subst y; simp [hx]
      simp [h,Ne.symm h,eq_comm]
    unfold d
    rw [e,card_insert_of_notMem (by simp)]
    simp only [hit,sum_boole,Nat.cast_id,add_comm]
  have count : ∑ z ∈ B.image f, d z ^ 2 = B.card + ∑ x ∈ B, ∑ y ∈ B, hit f x y := by
    calc
      _ = ∑ z ∈ B.image f, ∑ x ∈ B.filter (fun x => f x = z), d (f x) := by
        apply sum_congr rfl
        intro z _
        rw [sum_congr (g := fun _ => d z) rfl (fun x hx => congrArg d (mem_filter.mp hx).2)]
        simp [sq,d]
      _ = ∑ x ∈ B, d (f x) := sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f) _
      _ = _ := by rw [sum_congr rfl pair,sum_add_distrib]; simp
  have bound := sum_le_sum (s := B.image f) (fun z _ =>
    show 2*Q*B.card*d z ≤ B.card^2+Q^2*d z^2 by
      have non := sq_nonneg ((B.card : ℤ) - (Q:ℤ)*d z)
      have e : (2:ℤ)*Q*B.card*d z ≤ (B.card:ℤ)^2+(Q:ℤ)^2*d z^2 := by nlinarith only [non]
      exact_mod_cast e)
  rw [← mul_sum,show ∑ z ∈ B.image f, d z = B.card from (card_eq_sum_card_image f B).symm,
    sum_add_distrib,← mul_sum,count] at bound
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc,sq] using bound

theorem many {n a c : ℕ} (B : Finset (Bits n)) (pos : 0 < B.card) :
    let Q := 2^a * 2^c
    let C := Fintype.card (Seed n a c)
    C*Q*B.card ≤ (∑ u : Seed n a c, (B.image (hash u)).card)*B.card + C*Q^2 := by
  intro Q C
  have pair (x y : Bits n) : (∑ u : Seed n a c, hit (hash u) x y) * Q ≤ C := by
    by_cases ne : x = y
    · simp [hit,ne]
    · simp only [hit,show (x ≠ y) = True from eq_true ne,true_and,sum_boole,Nat.cast_id]
      exact collision a c ne
  have loss : (∑ u : Seed n a c, ∑ x ∈ B, ∑ y ∈ B, hit (hash u) x y) * Q ≤ C * B.card^2 := by
    rw [sum_comm,sum_mul]
    calc
      _ ≤ ∑ _x ∈ B, ∑ _y ∈ B, C := by
        apply sum_le_sum
        intro x _
        rw [sum_comm,sum_mul]
        exact sum_le_sum fun y _ => pair x y
      _ = C * B.card^2 := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; ring
  have all := sum_le_sum (s := (univ : Finset (Seed n a c))) fun u _ => second B (hash u) Q
  rw [sum_const,sum_add_distrib,← sum_mul,← mul_sum,sum_add_distrib] at all
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at all
  apply Nat.le_of_mul_le_mul_right _ pos
  unfold C at *
  nlinarith only [all,Nat.mul_le_mul_left Q loss]

end Research.PrefixLoad
#print axioms Research.PrefixLoad.second
#print axioms Research.PrefixLoad.many
