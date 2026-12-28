import Research.Circuits.PackedWidth
import Research.Circuits.SquareCap

namespace Research.SquareWidth
open Research.B2 Research.LookupBank Research.ParitySplit Research.WidthTransfer
open Research.SeparatorRank Research.PackedWidth Research.SquareCap

theorem largeCut {n t b : ℕ} (ht : 64 ≤ t) (small : t^2 ≤ n) (hb : 2*b ≤ t) :
    3*(2^(t-b+b+b)*(2^(n/2+1)+1)) ≤ 2^n := by
  have hn : 4*t+8 ≤ n := by nlinarith
  have step : t-b+b+b+(n/2+1)+3 ≤ n := by omega
  have pos : 0 < (2:ℕ)^(n/2+1) := Nat.pow_pos (by decide)
  calc
    _ ≤ 2^(t-b+b+b+(n/2+1)+3) := by
      conv => rhs; rw [pow_add,pow_add]
      nlinarith only [Nat.mul_le_mul_left (2^(t-b+b+b)) (show 1 ≤ 2^(n/2+1) from pos),
        Nat.zero_le (2^(t-b+b+b))]
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) step

/-- Explicit asymptotic lower bound for exact square-cap MCSP.
The network size and fan-out are unrestricted. -/
theorem treeLower {n : ℕ} (hn : 2^32 ≤ n)
    {V J : Type} [DecidableEq V] [Fintype V] [PartialOrder J] [Fintype J]
    (C : Net V) (label : Address n ≃ ↥C.inputs)
    (correct : ∀ x, C.eval (feed C label x) C.out = true ↔ MCSP x (n^2))
    (T : C.Decomposition J) (w : ℕ) (width : ∀ j, (T.bag j).card ≤ w+1) :
    let t := Nat.clog 2 (n^2)
    t*n^2 ≤ 2*(w+1)+(61+4*Nat.clog 2 t)*n^2 := by
  intro t
  let b := Nat.clog 2 t
  obtain ⟨ht,small,hb⟩ := scales n hn
  change 64 ≤ t at ht
  change t^2 ≤ n at small
  change 2*b ≤ t at hb
  have lo : n^2 ≤ 2^t := Nat.le_pow_clog (by decide) _
  have low : t ≤ 2^b := Nat.le_pow_clog (by decide) _
  have room : n+2 ≤ n^2 := by nlinarith
  obtain ⟨q,hq,qa,cap,data⟩ := parameters ht small hb lo
    (rounded _ (by omega)) low (rounded _ (by omega))
  have bound : (2:ℤ)^n ≤ ((2^(n/2+1) : ℕ):ℤ)^2 := by
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have budget : Budget n q (2^b) (t-2*b) (t-b) b b (n^2) (2^(n/2+1)) t :=
    ⟨room,lo,bound,hq,Nat.pow_pos (by decide),qa,le_rfl,(Nat.sub_le _ _).trans low,cap⟩
  have two : 2 ≤ 2^n := by
    exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have le := tree budget ((largeCut ht small hb).trans (Nat.le_add_right _ _))
    two C label correct T w width
  change t*n^2 ≤ 2*(w+1)+(61+4*b)*n^2
  nlinarith only [data,le]

end Research.SquareWidth

#print axioms Research.SquareWidth.largeCut
#print axioms Research.SquareWidth.treeLower
