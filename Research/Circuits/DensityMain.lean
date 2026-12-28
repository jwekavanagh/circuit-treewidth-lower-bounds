import Research.Circuits.DensityBound
import Research.Circuits.DensityCut
import Research.Circuits.FullLookup
import Research.Circuits.HashLoad
import Research.Circuits.WidthTransfer

namespace Research.DensityMain
open Research.B2 Research.SeparatorRank Research.WidthTransfer Research.LookupBank
open Research.DensityBound Research.DensityCut Research.DensityStep Research.HashLoad Finset
open scoped Classical

variable {n s M k a c : ℕ} {V J : Type} [DecidableEq V] [Fintype V]
  [PartialOrder J] [Fintype J] (C : Net V) (label : Bits n ≃ ↥C.inputs)
  (A : Finset (Table n))
  (correct : ∀ x, C.eval (feed C label x) C.out = true ↔ x ∈ A)

include correct in
theorem join {S Z : Finset V} (cl : C.Closed Z S) :
    ∀ y ∈ A.image (feed C label), ∀ z ∈ A.image (feed C label),
      C.record Z y = C.record Z z → mix S y z ∈ A.image (feed C label) := by
  intro y hy z hz eq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  let f := fun i => if (label i).val ∈ S then u i else v i
  let side := fun i => decide (i ∈ S)
  have e : feed C label f = Net.splice side (feed C label u) (feed C label v) := by
    funext i
    by_cases h : i ∈ C.inputs <;> simp [Net.splice,side,feed,h,f]
  refine mem_image.mpr ⟨f,(correct f).mp ?_,?_⟩
  · rw [e,C.spliceEval Z side (C.closedSeparator cl) _ _ eq]
    simp [Net.splice,(correct _).mpr hu,(correct _).mpr hv]
  · rw [e]
    funext i
    simp [mix,Net.splice,side]

theorem blockSize (S : Finset V) :
    (univ.filter (fun i : Bits n => (label i).val ∈ S)).card = (C.inputs ∩ S).card := by
  apply card_bij (fun i _ => (label i).val)
  · exact fun i hi => mem_inter.mpr ⟨(label i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ e
    exact label.injective (Subtype.ext e)
  · intro y hy
    obtain ⟨m,h⟩ := mem_inter.mp hy
    exact ⟨label.symm ⟨y,m⟩,by simp [h],by simp⟩

include correct in
theorem tradeoff (D : C.Decomposition J) (w : ℕ) (width : ∀ b, (D.bag b).card ≤ w+1)
    (contains : ∀ x, MCSP x s → x ∈ A) (cap : A.card ≤ 2^M)
    (budget : (a+c)*n + cost a 0 c (2^a) 1 (2^c) ≤ s)
    (p : ℕ) (pp : 1 ≤ p) :
    ∃ l : ℕ, l*p ≤ 2^n ∧
      2^n * (2^a*2^c) ≤ (4*(w+1)*l+M)*(2^a*2^c) + 2^n*(3*p) := by
  let X := A.image (feed C label)
  let x := fun (u : Seed n a c) (i : Word (Bits a × Bits c)) => feed C label (i ∘ hash u)
  have ok (u i) : x u i ∈ X := by
    apply mem_image_of_mem
    apply contains
    obtain ⟨g,e,b⟩ := FullLookup.realize u.1 u.2 i
    exact ⟨g,e,b.trans budget⟩
  have count : C.inputs.card = 2^n := by simpa [Bits] using (Fintype.card_congr label).symm
  rw [← count]
  apply globalBound D w width p _ M pp X (card_image_le.trans cap) x ok
  intro S Z P cl dis small
  let B := univ.filter (fun i : Bits n => (label i).val ∈ S)
  have bcard : B.card = (C.inputs ∩ S).card := blockSize C label S
  refine ⟨fun u => (B.image (hash u)).card,?_,?_⟩
  · rw [← bcard]
    refine (HashLoad.load B).trans (Nat.add_le_add_left ?_ _)
    rw [mul_assoc,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bcard.le.trans small))
  intro u
  have read (i j : Word (Bits a × Bits c)) (e : ∀ v ∈ S, x u i v = x u j v) :
      ∀ t ∈ B.image (hash u), i t = j t := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    simpa [x,feed,(label b).property] using e _ (mem_filter.mp hb).2
  have h := rectangle X P S dis (x u) (ok u) _ read (C.record Z) (join C label A correct cl)
  have card : Fintype.card (↥Z → Bool × Bool) = 2^(2*Z.card) := by
    rw [pow_mul]
    simp
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

include correct in
/-- Every circuit containing the entire small-circuit class and leaving
at least one bit of log-cardinality deficit per k input bits must be wide. -/
theorem density (D : C.Decomposition J) (w : ℕ) (width : ∀ b, (D.bag b).card ≤ w+1)
    (hn : 2^32 ≤ n) (hs : n^2 ≤ s)
    (contains : ∀ x, MCSP x s → x ∈ A) (cap : A.card ≤ 2^M)
    (hk : 1 ≤ k) (gap : 2^n + k*M ≤ k*2^n) :
    s * Nat.clog 2 s ≤ 6144*k^2*(w+1) := by
  obtain ⟨a,c,budget,scale⟩ := FullLookup.scale hn hs
  have h := deficit (Nat.pow_pos (by decide)) hk gap
    (tradeoff C label A correct D w width contains cap budget)
  nlinarith only [scale,h]

end Research.DensityMain

#print axioms Research.DensityMain.join
#print axioms Research.DensityMain.blockSize
#print axioms Research.DensityMain.tradeoff
#print axioms Research.DensityMain.density
