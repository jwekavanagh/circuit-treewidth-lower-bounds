import Research.Circuits.ParitySplit

namespace Research.HashLoad
open Research.LookupBank Research.ParitySplit Finset

abbrev Seed (n a c : ℕ) := (Fin a → Bits n) × (Fin c → Bits n)

def hash {n a c : ℕ} (u : Seed n a c) (x : Bits n) : Bits a × Bits c :=
  ((fun i => dot (u.1 i) x), fun j => dot (u.2 j) x)

variable {n a c : ℕ}

/-- Orthogonality counts the row masks agreeing on two distinct addresses. -/
theorem half {x y : Bits n} (ne : x ≠ y) :
    (univ.filter (fun r : Bits n => dot r x = dot r y)).card * 2 =
      Fintype.card (Bits n) := by
  have bit (r : Bits n) :
      (if dot r x = dot r y then (1 : ℤ) else 0) * 2 = 1 + sign r x * sign r y := by
    unfold sign
    cases dot r x <;> cases dot r y <;> decide
  have h := sum_congr (s₁ := (univ : Finset (Bits n))) rfl (fun r _ => bit r)
  rw [← sum_mul,sum_boole,sum_add_distrib,orthogonal,ite_eq_right ne,add_zero] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

/-- Every collision forces all a+c rows into the same half of the row space. -/
theorem collision (a c : ℕ) {x y : Bits n} (ne : x ≠ y) :
    (univ.filter (fun u : Seed n a c => hash u x = hash u y)).card * (2^a*2^c) ≤
      Fintype.card (Seed n a c) := by
  let R := univ.filter (fun r : Bits n => dot r x = dot r y)
  let S := univ.filter (fun u : Seed n a c => hash u x = hash u y)
  have eq (u : ↥S) : hash u.val x = hash u.val y := (mem_filter.mp u.property).2
  let pack : ↥S → (Fin a → ↥R) × (Fin c → ↥R) := fun u =>
    (fun i => ⟨u.val.1 i,mem_filter.mpr
      ⟨mem_univ _,congrFun (congrArg Prod.fst (eq u)) i⟩⟩,
     fun j => ⟨u.val.2 j,mem_filter.mpr
      ⟨mem_univ _,congrFun (congrArg Prod.snd (eq u)) j⟩⟩)
  have inj : Function.Injective pack := by
    intro u v e
    apply Subtype.ext
    exact Prod.ext (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
      (funext fun j => congrArg Subtype.val (congrFun (congrArg Prod.snd e) j))
  have h := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  have row : R.card * 2 = Fintype.card (Bits n) := half ne
  calc
    _ ≤ (R.card^a * R.card^c) * (2^a * 2^c) := Nat.mul_le_mul_right _ h
    _ = (R.card * 2)^a * (R.card * 2)^c := by rw [mul_pow,mul_pow]; ring
    _ = Fintype.card (Seed n a c) := by simp [row,Seed]

def hit {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y) (x y : X) : ℕ :=
  if x ≠ y ∧ f x = f y then 1 else 0

/-- Inserting a point costs an occupied slot or a collision with an earlier point. -/
theorem occupy {X Y : Type} [DecidableEq X] [DecidableEq Y] (B : Finset X) (f : X → Y) :
    B.card ≤ (B.image f).card + ∑ x ∈ B, ∑ y ∈ B, hit f x y := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    have more : (∑ z ∈ B, ∑ y ∈ B, hit f z y) ≤
        ∑ z ∈ B, ∑ y ∈ insert x B, hit f z y := by
      apply sum_le_sum
      intro z _
      rw [sum_insert hx]
      omega
    rw [card_insert_of_notMem hx,image_insert,sum_insert hx]
    by_cases mem : f x ∈ B.image f
    · rw [card_insert_of_mem mem]
      obtain ⟨y,hy,eq⟩ := mem_image.mp mem
      have ne : x ≠ y := by intro e; exact hx (e.symm ▸ hy)
      have one := single_le_sum (f := hit f x) (fun _ _ => Nat.zero_le _)
        (mem_insert_of_mem (b := x) hy)
      rw [show hit f x y = 1 by simp [hit,ne,eq]] at one
      omega
    · rw [card_insert_of_notMem mem]
      omega

theorem load (B : Finset (Bits n)) :
    Fintype.card (Seed n a c) * B.card * (2^a*2^c) ≤
      (∑ u : Seed n a c, (B.image (hash u)).card) * (2^a*2^c) +
        Fintype.card (Seed n a c) * B.card ^ 2 := by
  let Q := 2^a * 2^c
  let C := Fintype.card (Seed n a c)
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
  have h := sum_le_sum (s := (univ : Finset (Seed n a c))) fun u _ => occupy B (hash u)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  have bound := Nat.mul_le_mul_right Q h
  rw [add_mul] at bound
  exact bound.trans (Nat.add_le_add_left loss _)

end Research.HashLoad

#print axioms Research.HashLoad.half
#print axioms Research.HashLoad.collision
#print axioms Research.HashLoad.occupy
#print axioms Research.HashLoad.load
