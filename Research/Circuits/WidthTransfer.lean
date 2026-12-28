import Research.Circuits.DiagramCount
import Research.Circuits.SeparatorRank
import Research.Circuits.OrderedWidth
import Research.Foundations.B2

namespace Research.WidthTransfer
open Research.OrderedWidth Research.SeparatorRank Research.B2 Finset

section
variable {I T : Type} [Fintype I]

theorem matchingRank {K : Type} [Field K] (A : Finset T) (mix : I → I → T)
    (inj : ∀ i j u v, mix i j = mix u v → i = u ∧ j = v)
    (diag : ∀ i, mix i i ∈ A) (M : Matrix I I K)
    (support : ∀ i j, M i j ≠ 0 ↔ mix i j ∈ A) :
    (Fintype.card I)^2 ≤ M.rank*A.card := by
  obtain ⟨k,f,tri,lb⟩ := matchingTriangle A mix inj diag
  have lower : (M.submatrix f f).IsLowerTriangular := by
    intro i j lt
    exact by_contra fun nz => tri i j lt ((support _ _).mp nz)
  have det : (M.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ lower]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (support _ _).mpr (diag _))
  have le := Matrix.rank_submatrix_le M f f
  rw [Matrix.rank_of_det_ne_zero det,Fintype.card_fin] at le
  exact lb.trans (Nat.mul_le_mul_right _ le)


end

noncomputable def yes (n s : ℕ) : Finset (Table n) := by
  classical
  exact univ.filter (fun x => MCSP x s)

theorem yes_iff {n s : ℕ} (x : Table n) : x ∈ yes n s ↔ MCSP x s := by
  classical
  simp [yes]

section
variable {n s : ℕ} {I Q : Type} [Fintype I]
abbrev Address (n : ℕ) := Fin n → Bool

theorem exactNondet (side : Address n → Bool)
    (words : I → Table n) (recover : Recovers side words) (cheap : ∀ i, MCSP (words i) s)
    (first last : List (Read (Address n) (Q → Q → Prop))) (start stop : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, path (readValues first x) start u → u ∈ cut)
    (correct : ∀ x, MCSP x s ↔ path (readValues (first ++ last) x) start stop) :
    (Fintype.card I)^2 ≤ cut.card * (yes n s).card :=
  nondetWidth _ side words recover (fun i => (yes_iff _).mpr (cheap i))
    first last start stop cut pre post reach (fun x => (yes_iff _).trans (correct x))

theorem exactWeighted {K : Type} [Field K] [Fintype Q] [DecidableEq Q]
    (side : Address n → Bool)
    (words : I → Table n) (recover : Recovers side words) (cheap : ∀ i, MCSP (words i) s)
    (first last : List (Read (Address n) (Matrix Q Q K))) (start stop : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, u ∉ cut → (readValues first x).prod start u = 0)
    (correct : ∀ x, MCSP x s ↔ (readValues (first ++ last) x).prod start stop ≠ 0) :
    (Fintype.card I)^2 ≤ cut.card * (yes n s).card :=
  weightedWidth _ side words recover (fun i => (yes_iff _).mpr (cheap i))
    first last start stop cut pre post reach (fun x => (yes_iff _).trans (correct x))

variable {V B : Type} [DecidableEq V] [Fintype V] [PartialOrder B] [Fintype B]

/-- The table addresses bijectively label all raw vertices. Other
positions in the assignment are irrelevant to the wire semantics. -/
def feed (C : Net V) (label : Address n ≃ ↥C.inputs) (word : Table n) (v : V) : Bool :=
  if h : v ∈ C.inputs then word (label.symm ⟨v,h⟩) else false

theorem exactTree (C : Net V) (label : Address n ≃ ↥C.inputs)
    (correct : ∀ x, C.eval (feed C label x) C.out = true ↔ MCSP x s)
    (T : C.Decomposition B) (w : ℕ) (width : ∀ b, (T.bag b).card ≤ w+1)
    (large : 2 ≤ C.inputs.card)
    (pack : ∀ S : Finset V, C.inputs.card ≤ 3*(C.inputs ∩ S).card →
      C.inputs.card ≤ 3*(C.inputs \ S).card →
      ∃ words : I → Table n, Recovers (fun p => decide ((label p).val ∈ S)) words ∧
        ∀ i, MCSP (words i) s) :
    (Fintype.card I)^2 ≤ 2^(2*(w+1)) * (yes n s).card := by
  obtain ⟨S,lo,hi,rank⟩ := C.balancedRank T w width large
  obtain ⟨words,recover,cheap⟩ := pack S lo hi
  let side := fun p => decide ((label p).val ∈ S)
  let split := fun v => decide (v ∈ S)
  let x := fun i => feed C label (words i)
  let M := Matrix.of (fun i j => if C.eval (Net.splice split (x i) (x j)) C.out
    then (1 : ℚ) else 0)
  have support (i j : I) : M i j ≠ 0 ↔ joinBits side words i j ∈ yes n s := by
    have eq : Net.splice split (x i) (x j) = feed C label (joinBits side words i j) := by
      funext v
      by_cases h : v ∈ C.inputs <;> simp [Net.splice,x,feed,h,joinBits,side,split]
    simp [M,eq,correct,yes_iff]
  have lb := matchingRank (yes n s) _ (joinInj recover)
    (fun i => by rw [joinSelf]; exact (yes_iff _).mpr (cheap i)) M support
  exact lb.trans (Nat.mul_le_mul_right _ (rank ℚ I I x x))

end


/-- Direct bit accounting for any of the three width inequalities.
For treewidth w take costBits = 2*(w+1). -/
theorem information {n s W payload b costBits : ℕ}
    (room : n+2 ≤ s) (bits : s ≤ 2^b)
    (matching : (2^payload)^2 ≤ W*(yes n s).card) (space : W ≤ 2^costBits) :
    2*payload ≤ costBits+(b+9)*s := by
  have count := DiagramCount.bitCount (yes n s)
    (fun x hx => (yes_iff x).mp hx) room b bits
  have le := matching.trans (Nat.mul_le_mul space count)
  rw [← pow_mul,← pow_add,mul_comm payload] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

end Research.WidthTransfer

#print axioms Research.WidthTransfer.matchingRank
#print axioms Research.WidthTransfer.yes_iff
#print axioms Research.WidthTransfer.exactNondet
#print axioms Research.WidthTransfer.exactWeighted
#print axioms Research.WidthTransfer.exactTree
#print axioms Research.WidthTransfer.information
