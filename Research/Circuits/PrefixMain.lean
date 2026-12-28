import Research.Circuits.PrefixBank
import Research.Circuits.PrefixOrder
import Research.Circuits.FullLookup
import Research.Circuits.WidthTransfer

namespace Research.PrefixMain
open Research.B2 Research.LookupBank Research.PrefixCharge Research.PrefixBank
open Research.HashLoad Research.SquareCap Research.DensityCut Finset
open scoped Classical

variable {n s L M m r : ℕ} (A : Finset (Table n)) (P : ℕ → Finset (Bits n))
  (inc : Monotone P) (lengths : ∀ i ≤ 2^n, (P i).card = i)
  (cap : A.card ≤ 2^M) (contains : ∀ x, MCSP x s → x ∈ A)
  (T : Finset ℕ) (pm : 0 < m) (room : ∀ t ∈ T, t+m ≤ 2^n)
  (weak : ∀ t ∈ T, Small A (P t) L)

include inc lengths room in
theorem block (i : ℕ) (hi : i ∈ T) : (P (i+m) \ P i).card = m := by
  have h := room i hi
  rw [card_sdiff_of_subset (inc (Nat.le_add_right _ _)),lengths _ h,lengths i (by omega)]
  omega

include inc lengths cap contains pm room weak in
theorem sharp (hn : 2^32 ≤ n) (nr : n ≤ r) (rs : r^2 ≤ s) :
    let t := Nat.clog 2 (r^2)
    let b := Nat.clog 2 t
    T.card*(t*r^2*m) ≤ (T.card*L+m*M)*m +
      T.card*((4*r^2*t)^2 + (26+2*b)*r^2*m) := by
  intro t b
  obtain ⟨ht,small,hb⟩ := scales r (hn.trans nr)
  change 64 ≤ t at ht
  change t^2 ≤ r at small
  change 2*b ≤ t at hb
  have lo : r^2 ≤ 2^t := Nat.le_pow_clog (by decide) _
  have hi : 2^t ≤ 2*r^2 := rounded _ (by nlinarith)
  have low : t ≤ 2^b := Nat.le_pow_clog (by decide) _
  have high : 2^b ≤ 2*t := rounded _ (by omega)
  obtain ⟨q,hq,qa,price,size⟩ := parameters ht small hb lo hi low high
  have bd := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (t-b+b+b) nr)
    (cost (t-b) b b q (2^b) (t-2*b))) (price.trans rs)
  obtain ⟨Z,x,zc,cheap,look⟩ := bank hq (Nat.pow_pos (by decide)) qa le_rfl
    ((Nat.sub_le t (2*b)).trans low) bd
  let B := fun i => P (i+m) \ P i
  let R := fun (u : Seed n (t-b+b) b) i => Z ∩ (B i).image (HashLoad.hash u)
  have cnt (i) (a : i ∈ T) : (B i).card = m := block P inc lengths T room i a
  have exc := PrefixOrder.exceptional A P inc x (fun u i => contains _ (cheap u i)) R T cap pm weak
    (by
      intro u i _ d e eq j hj
      obtain ⟨hz,hy⟩ := mem_inter.mp hj
      obtain ⟨y,mem,rfl⟩ := mem_image.mp hy
      rw [← look u d y hz,← look u e y hz]
      exact eq y mem)
    (Z.card*m) ((2^(t-b+b)*2^b)^2) m (by
      intro i a
      have h := active (a := t-b+b) (c := b) (B i) (by rw [cnt i a]; exact pm) Z
      rw [cnt i a] at h
      exact h)
  have slots : 2^(t-b+b)*2^b ≤ 4*r^2*t := by
    rw [Nat.sub_add_cancel (by omega : b ≤ t)]
    nlinarith only [Nat.mul_le_mul hi high]
  rw [zc] at exc
  nlinarith only [exc,Nat.mul_le_mul_left T.card (Nat.mul_le_mul_right m size),
    Nat.mul_le_mul_left T.card (Nat.pow_le_pow_left slots 2)]

include inc lengths cap contains pm room weak in
theorem fraction (hn : 2^32 ≤ n) (hs : n^2 ≤ s) :
    ∃ Q : ℕ, s*Nat.clog 2 s ≤ 64*Q ∧
      T.card*(m*Q) ≤ (T.card*L+m*M)*Q + T.card*m^2 := by
  obtain ⟨a,c,bd,scale⟩ := FullLookup.scale hn hs
  let x := fun (u : Seed n a c) (d : Bits a × Bits c → Bool) => d ∘ HashLoad.hash u
  have ok (u i) : x u i ∈ A := by
    apply contains
    obtain ⟨g,e,b⟩ := FullLookup.realize u.1 u.2 i
    exact ⟨g,e,b.trans bd⟩
  let B := fun i => P (i+m) \ P i
  let R := fun (u : Seed n a c) i => (B i).image (HashLoad.hash u)
  refine ⟨_,scale,PrefixOrder.exceptional A P inc x ok R T cap pm weak ?_ _ _ _ ?_⟩
  · intro u i _ d e eq j hj
    obtain ⟨y,mem,rfl⟩ := mem_image.mp hj
    exact eq y mem
  intro i a'
  have h := HashLoad.load (a := a) (c := c) (B i)
  have cnt : (B i).card = m := block P inc lengths T room i a'
  rw [cnt,mul_assoc] at h
  exact h

theorem rank {X Y K : Type} [Field K] [Fintype X] [Fintype Y]
    (i : ℕ) (left : Table n → X) (right : Table n → Y) (mat : Matrix X Y K)
    (supp : ∀ u v, mat (left u) (right v) ≠ 0 ↔ mix (P i) u v ∈ A)
    (le : mat.rank ≤ 2^L) : Small A (P i) L := by
  intro k f mem tri
  let B := mat.submatrix (left ∘ f) (right ∘ f)
  have lt : B.IsLowerTriangular := by
    intro a b h
    exact by_contra fun nz => tri a b h ((supp _ _).mp nz)
  have det : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ lt]
    apply prod_ne_zero_iff.mpr
    intro j _
    apply (supp (f j) (f j)).mpr
    have e : mix (P i) (f j) (f j) = f j := by funext v; simp [mix]
    rw [e]
    exact mem j
  have h : B.rank ≤ 2^L := (Matrix.rank_submatrix_le ..).trans le
  rwa [Matrix.rank_of_det_ne_zero det,Fintype.card_fin] at h

theorem cover {I : Type} [Fintype I] (i : ℕ) (choose : Table n → I)
    (rect : ∀ u ∈ A, ∀ v ∈ A, choose u = choose v → mix (P i) u v ∈ A)
    (le : Fintype.card I ≤ 2^L) : Small A (P i) L := by
  intro k f mem tri
  have inj : Function.Injective (choose ∘ f) := by
    intro a b e
    rcases lt_trichotomy a b with h|h|h
    · exact (tri a b h (rect _ (mem a) _ (mem b) e)).elim
    · exact h
    · exact (tri b a h (rect _ (mem b) _ (mem a) e.symm)).elim
  simpa using (Fintype.card_le_of_injective _ inj).trans le

end Research.PrefixMain

#print axioms Research.PrefixMain.block
#print axioms Research.PrefixMain.sharp
#print axioms Research.PrefixMain.fraction
#print axioms Research.PrefixMain.rank
#print axioms Research.PrefixMain.cover
