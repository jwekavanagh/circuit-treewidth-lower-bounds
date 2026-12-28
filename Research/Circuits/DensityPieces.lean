import Mathlib.Tactic.Positivity
import Research.Circuits.DensityNet
import Research.Circuits.DensityStep

namespace Research.DensityPieces
open Research.SeparatorRank Finset
variable {V J U : Type} [DecidableEq V] [Fintype V] [PartialOrder J] [Fintype J]
  [Fintype U] {C : Net V}

omit [Fintype V] in
/-- A new cut divides the old boundary, with one copy of the new bag at each end. -/
theorem divide {Z S T B : Finset V} (old : C.Closed Z S) (cut : C.Closed B T) :
    C.Closed ((Z ∩ T) ∪ B) (S ∩ T) ∧ C.Closed ((Z \ T) ∪ B) (S \ T) := by
  constructor
  · intro v g hv u adj hu
    simp only [mem_union,mem_inter,not_or] at hv hu
    have same := cut v g hv.2 u adj hu.2
    by_cases ht : v ∈ T
    · have tu := same.mpr ht
      have e := old v g (fun a => hv.1 ⟨a,ht⟩) u adj (fun a => hu.1 ⟨a,tu⟩)
      simp [e,ht,tu]
    · simp [same,ht]
  · intro v g hv u adj hu
    simp only [mem_union,mem_sdiff,not_or] at hv hu
    have same := cut v g hv.2 u adj hu.2
    by_cases ht : v ∈ T
    · simp [same,ht]
    · have tu := mt same.mp ht
      have e := old v g (fun a => hv.1 ⟨a,ht⟩) u adj (fun a => hu.1 ⟨a,tu⟩)
      simp [e,ht,tu]

def gain (K : ℕ) (h : ℕ) := ((2:ℚ)^h)^K

theorem combine {K a b i j k : ℕ} {x y z : ℚ} (pos : 0 ≤ x)
    (one : gain K a * y ≤ gain K i * x)
    (two : gain K b * z ≤ gain K j * y)
    (le : i+j ≤ k) : gain K (a+b) * z ≤ gain K k * x := by
  have e (u v) : gain K (u+v) = gain K u * gain K v := by
    simp only [gain,pow_add,mul_pow]
  have nn (u) : 0 ≤ gain K u := by unfold gain; positivity
  calc
    _ = gain K a * (gain K b * z) := by rw [e,mul_assoc]
    _ ≤ gain K a * (gain K j * y) := mul_le_mul_of_nonneg_left two (nn _)
    _ = gain K j * (gain K a * y) := mul_left_comm _ _ _
    _ ≤ gain K j * (gain K i * x) := mul_le_mul_of_nonneg_left one (nn _)
    _ = gain K (i+j) * x := by rw [e,← mul_assoc,mul_comm (gain K j)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ pos
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) le) _

/-- Aggregate the gains, keeping the same seed throughout. -/
theorem pieces (D : C.Decomposition J) (w : ℕ) (width : ∀ b, (D.bag b).card ≤ w+1)
    (p Q K : ℕ) (pp : 1 ≤ p) (F : U → Finset V → ℚ) (pos : ∀ u P, 0 ≤ F u P)
    (leaf : ∀ (S Z P : Finset V), C.Closed Z S → Disjoint P S →
      (C.inputs ∩ S).card ≤ 3*p →
      ∃ h : U → ℕ, Fintype.card U * (C.inputs ∩ S).card * Q ≤
        (∑ u, h u)*Q + Fintype.card U * (C.inputs ∩ S).card * (3*p) ∧
        ∀ u, gain K (h u) * F u (P ∪ S) ≤ gain K (2*Z.card) * F u P)
    (S Z P : Finset V) (cl : C.Closed Z S) (dis : Disjoint P S)
    (large : p ≤ (C.inputs ∩ S).card) :
    ∃ (h : U → ℕ) (l : ℕ), (l+1)*p ≤ (C.inputs ∩ S).card ∧
      Fintype.card U * (C.inputs ∩ S).card * Q ≤
        (∑ u, h u)*Q + Fintype.card U * (C.inputs ∩ S).card * (3*p) ∧
      ∀ u, gain K (h u) * F u (P ∪ S) ≤ gain K (2*Z.card+4*(w+1)*l) * F u P := by
  generalize cnt : (C.inputs ∩ S).card = m at *
  induction m using Nat.strong_induction_on generalizing S Z P with
  | ind m ih =>
    by_cases small : m ≤ 3*p
    · obtain ⟨h,load,step⟩ := leaf S Z P cl dis (by omega)
      exact ⟨h,0,by simpa using large,by simpa [cnt] using load,by simpa using step⟩
    obtain ⟨b,T,cut,a,e⟩ := C.balancedBag D (C.inputs ∩ S) (by omega)
    have left : C.inputs ∩ (S ∩ T) = (C.inputs ∩ S) ∩ T := (inter_assoc ..).symm
    have right : C.inputs ∩ (S \ T) = (C.inputs ∩ S) \ T := by ext; simp [and_assoc]
    have split := card_sdiff_add_card_inter (C.inputs ∩ S) T
    rw [← left,← right,cnt] at split
    rw [← left,cnt] at a
    rw [← right,cnt] at e
    obtain ⟨c,d⟩ := divide cl cut
    have dl : Disjoint P (S ∩ T) := dis.mono_right inter_subset_left
    have dr : Disjoint (P ∪ (S ∩ T)) (S \ T) := by
      rw [disjoint_union_left]
      exact ⟨dis.mono_right sdiff_subset,disjoint_left.mpr fun _ ht hu =>
        (mem_sdiff.mp hu).2 (mem_inter.mp ht).2⟩
    obtain ⟨f,i,li,ai,bi⟩ := ih (C.inputs ∩ (S ∩ T)).card (by omega)
      _ _ _ c dl rfl (by omega)
    obtain ⟨g,j,lj,aj,bj⟩ := ih (C.inputs ∩ (S \ T)).card (by omega)
      _ _ _ d dr rfl (by omega)
    refine ⟨fun u => f u + g u,i+j+1,?_,?_,?_⟩
    · nlinarith only [li,lj,split]
    · rw [sum_add_distrib,← split]
      exact by nlinarith only [ai,aj]
    intro u
    have union : P ∪ S = P ∪ (S ∩ T) ∪ (S \ T) := by
      ext v
      simp only [mem_union,mem_inter,mem_sdiff]
      by_cases ht : v ∈ T <;> simp [ht]
    rw [union]
    apply combine (pos u P) (bi u) (bj u)
    have zs := card_sdiff_add_card_inter Z T
    have r := card_union_le (Z ∩ T) (D.bag b)
    have t := card_union_le (Z \ T) (D.bag b)
    nlinarith only [r,t,zs,width b]

end Research.DensityPieces
#print axioms Research.DensityPieces.divide
#print axioms Research.DensityPieces.combine
#print axioms Research.DensityPieces.pieces
