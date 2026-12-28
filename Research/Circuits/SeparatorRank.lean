import Research.Circuits.DensityNet
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Pi
namespace Research.SeparatorRank

def MixedFork {V : Type} (color : V → V → Bool) : Prop :=
  (∃ u v w, u ≠ v ∧ u ≠ w ∧ color u v ≠ color u w) ∨
  (∃ u v w, u ≠ v ∧ u ≠ w ∧ color v u ≠ color w u)

theorem mixed_fork {V : Type} (color : V → V → Bool)
    (third : ∀ u v : V, ∃ z, z ≠ u ∧ z ≠ v)
    (u v x y : V) (huv : u ≠ v) (hxy : x ≠ y)
    (different : color u v ≠ color x y) : MixedFork color := by
  classical
  apply Classical.byContradiction
  intro none
  have tail (a b c : V) (hab : a ≠ b) (hac : a ≠ c) :
      color a b = color a c := by
    apply Classical.byContradiction
    intro h
    exact none (Or.inl ⟨a, b, c, hab, hac, h⟩)
  have head (a b c : V) (hba : b ≠ a) (hca : c ≠ a) :
      color b a = color c a := by
    apply Classical.byContradiction
    intro h
    exact none (Or.inr ⟨a, b, c, Ne.symm hba, Ne.symm hca, h⟩)
  apply different
  by_cases huy : u = y
  · by_cases hxv : x = v
    · subst y
      subst x
      obtain ⟨z, hzu, hzv⟩ := third u v
      exact (tail u v z huv hzu.symm).trans
        ((head z u v hzu.symm hzv.symm).trans (tail v z u hzv.symm huv.symm))
    · exact (head v u x huv hxv).trans (tail x v y hxv hxy)
  · exact (tail u v y huv huy).trans (head y u x huy hxy)

/-- A cross of two minimal positive witnesses is negative if the first
    has a smaller left part, or if equal sizes force incompatible signatures. -/
theorem upper_triangle_zero {σ : Type} (accept : Prop)
    (m a b : Nat) (left right : σ)
    (needed : accept → m ≤ a + (m - b))
    (exactSize : accept → a + (m - b) = m → left = right)
    (hb : b ≤ m) (ordered : a ≤ b) (different : left ≠ right) :
    ¬ accept := by
  intro h
  have size := needed h
  have exactCard : a + (m - b) = m := by omega
  exact different (exactSize h exactCard)

/-- The two local checks give exactly one accepting rectangle record
    when their glued wire assignment is unique. -/
theorem accepting_record {X Y D : Type}
    (accept : X → Y → Prop) (left : D → X → Prop) (right : D → Y → Prop)
    (covers : ∀ x y, accept x y ↔ ∃ d, left d x ∧ right d y)
    (unique : ∀ x y d e, left d x → right d y → left e x → right e y → d = e)
    (x : X) (y : Y) :
    accept x y ↔ ∃ d, (left d x ∧ right d y) ∧
      ∀ e, left e x ∧ right e y → d = e := by
  constructor
  · intro h
    obtain ⟨d, hd, rd⟩ := (covers x y).mp h
    exact ⟨d, ⟨hd, rd⟩, fun e he => unique x y d e hd rd he.1 he.2⟩
  · rintro ⟨d, h, _⟩
    exact (covers x y).mpr ⟨d, h⟩

theorem surplus_charge (blocks payload crossing extra : Nat)
    (charged : blocks * payload ≤ 12 * crossing)
    (counted : crossing ≤ 2 * (blocks + extra))
    (large : 48 ≤ payload) :
    blocks * payload ≤ 48 * extra := by
  have base : 48 * blocks ≤ blocks * payload := by
    rw [Nat.mul_comm 48 blocks]
    exact Nat.mul_le_mul_left blocks large
  omega

inductive TerminalTree where
  | empty
  | node (raw : Bool) (first second third : TerminalTree)

def TerminalTree.weight : TerminalTree → Nat
  | .empty => 0
  | .node raw first second third =>
      raw.toNat + first.weight + second.weight + third.weight

def TerminalTree.pack (k : Nat) : TerminalTree → Nat × List Nat
  | .empty => (0, [])
  | .node raw first second third =>
      let (a, blocksA) := first.pack k
      let (b, blocksB) := second.pack k
      let (c, blocksC) := third.pack k
      let weight := raw.toNat + a + b + c
      let blocks := blocksA ++ blocksB ++ blocksC
      if weight < k then (weight, blocks) else (0, weight :: blocks)

/-- Full terminal blocks have bounded mass and preserve total weight together
    with the final remainder. The graph proof supplies the connecting edges. -/
theorem TerminalTree.pack_spec (k : Nat) (positive : 0 < k) (tree : TerminalTree) :
    let (remainder, blocks) := tree.pack k
    remainder < k ∧
      (∀ b ∈ blocks, k ≤ b ∧ b ≤ 3 * k) ∧
      remainder + blocks.sum = tree.weight := by
  induction tree with
  | empty => simp [pack, weight, positive]
  | node raw first second third ihA ihB ihC =>
    obtain ⟨a, blocksA, ha⟩ : ∃ a bs, first.pack k = (a, bs) :=
      ⟨(first.pack k).1, (first.pack k).2, rfl⟩
    obtain ⟨b, blocksB, hb⟩ : ∃ b bs, second.pack k = (b, bs) :=
      ⟨(second.pack k).1, (second.pack k).2, rfl⟩
    obtain ⟨c, blocksC, hc⟩ : ∃ c bs, third.pack k = (c, bs) :=
      ⟨(third.pack k).1, (third.pack k).2, rfl⟩
    simp only [ha, hb, hc] at ihA ihB ihC
    obtain ⟨aSmall, aBounds, aSum⟩ := ihA
    obtain ⟨bSmall, bBounds, bSum⟩ := ihB
    obtain ⟨cSmall, cBounds, cSum⟩ := ihC
    have rawBound : raw.toNat ≤ 1 := by cases raw <;> decide
    have oldBounds : ∀ v ∈ blocksA ++ blocksB ++ blocksC, k ≤ v ∧ v ≤ 3 * k := by
      intro v hv
      simp only [List.mem_append] at hv
      rcases hv with (inA | inB) | inC
      · exact aBounds v inA
      · exact bBounds v inB
      · exact cBounds v inC
    simp only [pack, weight, ha, hb, hc]
    split
    · rename_i small
      refine ⟨small, oldBounds, ?_⟩
      simp only [List.sum_append]
      omega
    · rename_i full
      refine ⟨positive, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with equal | old
        · subst v
          omega
        · exact oldBounds v old
      · simp only [List.sum_cons, List.sum_append]
        omega




/-- A monochromatic rectangle for every accepting record gives a
factorization over every field, including characteristic two. -/
theorem recordRank {X Y D : Type} [Finite Y] [Fintype D]
    (K : Type) [Field K] (test : X → Y → Bool) (tag : X → Y → D)
    (cross : ∀ x y u v, test x y = true → test u v = true → tag x y = tag u v →
      test x v = true ∧ tag x v = tag x y) :
    (Matrix.of (fun x y => if test x y then (1 : K) else 0)).rank ≤ Fintype.card D := by
  classical
  let L := Matrix.of (fun x d => if ∃ y, test x y = true ∧ tag x y = d then (1 : K) else 0)
  let R := Matrix.of (fun d y => if ∃ x, test x y = true ∧ tag x y = d then (1 : K) else 0)
  have factor : Matrix.of (fun x y => if test x y then (1 : K) else 0) = L * R := by
    ext x y
    rw [Matrix.mul_apply,Finset.sum_eq_single (tag x y)]
    · by_cases h : test x y = true
      · have l : ∃ v, test x v = true ∧ tag x v = tag x y := ⟨y,h,rfl⟩
        have r : ∃ u, test u y = true ∧ tag u y = tag x y := ⟨x,h,rfl⟩
        simp [L,R,l,r,h]
      · by_cases l : ∃ v, test x v = true ∧ tag x v = tag x y
        · have r : ¬ ∃ u, test u y = true ∧ tag u y = tag x y := by
            obtain ⟨v,hv,tv⟩ := l
            rintro ⟨u,hu,tu⟩
            exact h (cross x v u y hv hu (tv.trans tu.symm)).1
          simp [L,R,h,r]
        · simp [L,R,h,l]
    · intro d _ ne
      by_cases l : ∃ v, test x v = true ∧ tag x v = d
      · have r : ¬ ∃ u, test u y = true ∧ tag u y = d := by
          obtain ⟨v,hv,tv⟩ := l
          rintro ⟨u,hu,tu⟩
          exact ne ((cross x v u y hv hu (tv.trans tu.symm)).2.trans tv).symm
        simp [L,R,r]
      · simp [L,R,l]
    · simp
  rw [factor]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

namespace Net
variable {V X Y : Type} (C : Net V)

theorem separatorRank [Finite Y] (K : Type) [Field K]
    (Z : Finset V) (side : V → Bool) (sep : C.Separates Z side)
    (leftInput : X → V → Bool) (rightInput : Y → V → Bool) :
    (Matrix.of (fun x y => if C.eval (splice side (leftInput x) (rightInput y)) C.out
      then (1 : K) else 0)).rank ≤ 2^(2*Z.card) := by
  classical
  let word := fun x y => splice side (leftInput x) (rightInput y)
  have cross (x : X) (y : Y) (u : X) (v : Y)
      (hx : C.eval (word x y) C.out = true) (hu : C.eval (word u v) C.out = true)
      (same : C.record Z (word x y) = C.record Z (word u v)) :
      C.eval (word x v) C.out = true ∧ C.record Z (word x v) = C.record Z (word x y) := by
    have eq : word x v = splice side (word x y) (word u v) := by
      funext i
      cases h : side i <;> simp [word,splice,h]
    rw [eq,C.spliceEval Z side sep _ _ same,C.spliceRecord Z side sep _ _ same]
    simp [splice,hx,hu]
  apply le_trans (recordRank K (fun x y => C.eval (word x y) C.out)
    (fun x y => C.record Z (word x y)) cross)
  simp [Fintype.card_prod,pow_mul]

end Net


namespace Net
open Finset
variable {V B : Type} [DecidableEq V] [Fintype V] [PartialOrder B] [Fintype B]
  (C : Net V)


/-- The split is chosen before the field and before the indexing of
the rows and columns. The full truth matrix and all its restrictions
are covered, even if rows and columns repeat. -/
theorem balancedRank (T : C.Decomposition B) (w : ℕ)
    (width : ∀ b, (T.bag b).card ≤ w+1) (large : 2 ≤ C.inputs.card) :
    ∃ S : Finset V, C.inputs.card ≤ 3*(C.inputs ∩ S).card ∧
      C.inputs.card ≤ 3*(C.inputs \ S).card ∧
      ∀ (K X Y : Type) [Field K] [Finite Y] (x : X → V → Bool) (y : Y → V → Bool),
        (Matrix.of (fun i j => if C.eval (splice (fun v => decide (v ∈ S)) (x i) (y j))
          C.out then (1 : K) else 0)).rank ≤ 2^(2*(w+1)) := by
  obtain ⟨b,S,cl,l,r⟩ := C.balancedBag T C.inputs large
  refine ⟨S,l,r,?_⟩
  intro K X Y _ _ x y
  apply le_trans (C.separatorRank K _ _ (C.closedSeparator cl) x y)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (width b))

end Net

end Research.SeparatorRank

#print axioms Research.SeparatorRank.mixed_fork
#print axioms Research.SeparatorRank.upper_triangle_zero
#print axioms Research.SeparatorRank.accepting_record
#print axioms Research.SeparatorRank.surplus_charge
#print axioms Research.SeparatorRank.TerminalTree.pack_spec
#print axioms Research.SeparatorRank.recordRank
#print axioms Research.SeparatorRank.Net.separatorRank
#print axioms Research.SeparatorRank.Net.balancedRank
