import Research.Circuits.ParitySplit
import Research.Circuits.SquareCap

namespace Research.FullLookup
open Research.B2 Research.LookupBank Research.ParitySplit

/-- Every position in a product of two binary label spaces carries a free bit.
There is no constraint on the rank of the address map. -/
theorem realize {n a c : ℕ} (h : Fin a → Bits n) (g : Fin c → Bits n)
    (data : Bits a × Bits c → Bool) :
    MCSP (fun x => data ((fun i => dot (h i) x), fun j => dot (g j) x))
      ((a+c)*n + cost a 0 c (2^a) 1 (2^c)) := by
  classical
  let H : Fin a → Table n := fun i => dot (h i)
  let L : Fin c → Table n := fun j => dot (g j)
  let M : Fin 0 → Table n := Fin.elim0
  have high := (start n).bulk H n (by
    intro i B k sub store
    exact parity store (h i) (fun j x => x j) (fun j => sub ⟨j,rfl⟩))
  have both := high.bulk L n (by
    intro i B k sub store
    exact parity store (g i) (fun j x => x j) (fun j => sub (Or.inr ⟨j,rfl⟩)))
  let hi : Fin (2^a) ≃ Bits a := Fintype.equivOfCardEq (by simp [Bits])
  let lo : Fin (2^c) ≃ Bits c := Fintype.equivOfCardEq (by simp [Bits])
  let mi : Fin 1 ≃ Bits 0 := Fintype.equivOfCardEq (by simp [Bits])
  let d : Data (2^a) 1 (2^c) := fun j _ z => data (hi j, lo z)
  have eq : packed H M L hi mi lo d =
      (fun x => data ((fun i => dot (h i) x), fun j => dot (g j) x)) := by
    funext x
    obtain ⟨j,hj⟩ := hi.surjective (fun i => H i x)
    obtain ⟨i,hi'⟩ := mi.surjective (fun t => M t x)
    obtain ⟨z,hz⟩ := lo.surjective (fun t => L t x)
    rw [readBit H M L hi mi lo hi.injective mi.injective lo.injective
      d x j i z hj.symm hi'.symm hz.symm]
    change data (hi j, lo z) = _
    rw [hj,hz]
  have result := physical H M L hi mi lo both (fun i => Or.inr (Or.inl ⟨i,rfl⟩))
    (fun i => Fin.elim0 i) (fun i => Or.inl ⟨i,rfl⟩) (Nat.pow_pos (by decide))
    (by decide) d
  rw [eq] at result
  simpa only [Fintype.card_fin,zero_add,add_mul] using result

/-- A fully populated label space of size at least s times its bit length
divided by 64, with the entire address and lookup cost paid inside s. -/
theorem scale {n s : ℕ} (hn : 2^32 ≤ n) (hs : n^2 ≤ s) :
    ∃ a c : ℕ, (a+c)*n + cost a 0 c (2^a) 1 (2^c) ≤ s ∧
      s * Nat.clog 2 s ≤ 64 * (2^a * 2^c) := by
  let t := Nat.clog 2 s
  let b := Nat.clog 2 t
  let a := t-4
  let c := b-2
  have ht : 64 ≤ t := (SquareCap.scales n hn).1.trans (Nat.clog_mono_right 2 hs)
  have st : s ≤ 2^t := Nat.le_pow_clog (by decide) _
  have ts : 2^t ≤ 2*s := SquareCap.rounded _ (by nlinarith only [hn,hs])
  have tb : t ≤ 2^b := Nat.le_pow_clog (by decide) _
  have bt : 2^b ≤ 2*t := SquareCap.rounded _ (by omega)
  have hb : 2 ≤ b := by
    have h := Nat.clog_mono_right 2 (show 2^2 ≤ t by omega)
    rw [Nat.clog_pow _ _ (by decide)] at h
    exact h
  have bl : b ≤ t := Nat.clog_le_of_le_pow (show t < 2^t from Nat.lt_two_pow_self).le
  have qa : 2^a * 16 = 2^t := by
    rw [show (16 : ℕ) = 2^4 by decide, ← pow_add, show a+4=t by omega]
  have lc : 2^c * 4 = 2^b := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_add, show c+2=b by omega]
  have big : 256*t^2 ≤ s := by
    have h : 256 ≤ t^2 := by nlinarith only [ht]
    nlinarith only [Nat.mul_le_mul_right (t^2) h, SquareCap.growth t ht,ts]
  have tn : 16*t*n ≤ s := by
    by_cases h : n ≤ 16*t
    · nlinarith only [Nat.mul_le_mul_left (16*t) h,big]
    · nlinarith only [Nat.mul_le_mul_right n (le_of_not_ge h),hs]
  have addr : 8*((a+c)*n) ≤ s := by
    have e : a+c ≤ 2*t := by omega
    nlinarith only [Nat.mul_le_mul_right n e,tn]
  have small : 16*t ≤ s := by
    nlinarith only [Nat.mul_le_mul_left t ht,big]
  have word : 2^(2^c) * 16 ≤ 2^t := by
    rw [show (16 : ℕ) = 2^4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨a,c,?_,?_⟩
  · unfold cost
    simp only [pow_zero,mul_one]
    omega
  · change s*t ≤ _
    have e := Nat.mul_le_mul (st.trans_eq qa.symm) (tb.trans_eq lc.symm)
    nlinarith only [e]

end Research.FullLookup

#print axioms Research.FullLookup.realize
#print axioms Research.FullLookup.scale
