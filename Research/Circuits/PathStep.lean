import Research.Circuits.SeparatorRank
import Mathlib.Data.Fintype.WithTopBot

namespace Research.PathStep
open Research.SeparatorRank Finset

variable {V B : Type} (C : Net V)

structure Op (V : Type) where
  gate : Bool
  fixed : Option Bool
  u : V
  v : V
  mask : Bool → Bool → Bool

def push (o : Op V) : Net (Option V) where
  gate := fun z => z.elim o.gate C.gate
  fixed := fun z => z.elim o.fixed C.fixed
  left := fun z => some (z.elim o.u C.left)
  right := fun z => some (z.elim o.v C.right)
  mask := fun z => z.elim o.mask C.mask
  depth := fun z => z.elim (max (C.depth o.u) (C.depth o.v) + 1) C.depth
  prior := by
    rintro (_|v) h
    · exact ⟨Nat.lt_succ_of_le (le_max_left _ _),Nat.lt_succ_of_le (le_max_right _ _)⟩
    exact C.prior v h
  out := none

theorem previous (o : Op V) (x : Option V → Bool) (v : V) :
    (push C o).eval x (some v) = C.eval (x ∘ some) v := by
  conv => lhs; rw [Net.eval]
  conv => rhs; rw [Net.eval]
  change (if _h : C.gate v then C.mask v ((push C o).eval x (some (C.left v)))
    ((push C o).eval x (some (C.right v))) else (C.fixed v).getD (x (some v))) = _
  split
  next h =>
    rw [previous o x (C.left v),previous o x (C.right v)]
  rfl
termination_by C.depth v
decreasing_by
  · exact (C.prior v (by assumption)).1
  · exact (C.prior v (by assumption)).2

theorem latest (o : Op V) (x : Option V → Bool) :
    (push C o).eval x none = if o.gate then o.mask (C.eval (x ∘ some) o.u)
      (C.eval (x ∘ some) o.v) else o.fixed.getD (x none) := by
  rw [Net.eval]
  change (if _h : o.gate then o.mask ((push C o).eval x (some o.u))
    ((push C o).eval x (some o.v)) else o.fixed.getD (x none)) = _
  rw [previous,previous]
  cases o.gate <;> rfl

variable [DecidableEq V] [LinearOrder B] (T : C.Decomposition B) (R : Finset V)

def bags (b : WithTop B) : Finset (Option V) :=
  b.recTopCoe (insert none (R.image some)) (fun i => (T.bag i).image some)

def lastBag : Option V → WithTop B
  | none => ⊤
  | some v => if v ∈ R then ⊤ else ↑(T.top v)

omit [DecidableEq V] in
theorem through (sub : R ⊆ T.bag T.root) {v : V} (hv : v ∈ R) : T.top v = T.root :=
  le_antisymm (T.below _) (T.highest _ _ (sub hv))

def extend (o : Op V) (sub : R ⊆ T.bag T.root)
    (live : o.gate = true → o.u ∈ R ∧ o.v ∈ R) :
    (push C o).Decomposition (WithTop B) where
  root := ⊤
  below := fun _ => le_top
  chain := fun _ _ => le_total _ _
  bag := bags C T R
  top := lastBag C T R
  occurs := by
    rintro (_|v)
    · exact mem_insert_self _ _
    by_cases hv : v ∈ R
    · simp [lastBag,hv,bags]
    simp [lastBag,hv,bags,T.occurs v]
  highest := by
    intro b v h
    cases v with
    | none => exact le_top
    | some v =>
      by_cases hv : v ∈ R
      · simp [lastBag,hv]
      induction b using WithTop.recTopCoe with
      | top => simp [bags,hv] at h
      | coe b =>
        simp [bags] at h
        simpa [lastBag,hv] using T.highest b v h
  connected := by
    intro b t v hv bt tt
    induction b using WithTop.recTopCoe with
    | top =>
      have e : t = ⊤ := top_unique bt
      exact e.symm ▸ hv
    | coe b =>
      cases v with
      | none => simp [bags] at hv
      | some v =>
        simp [bags] at hv
        induction t using WithTop.recTopCoe with
        | top =>
          by_cases h : v ∈ R
          · simp [bags,h]
          simp [lastBag,h] at tt
        | coe t =>
          have le : t ≤ T.top v := by
            by_cases h : v ∈ R
            · rw [through C T R sub h]; exact T.below _
            simpa [lastBag,h] using tt
          simp [bags,T.connected b t v hv (WithTop.coe_le_coe.mp bt) le]
  edge := by
    rintro (_|v) hg u (rfl|rfl)
    · exact ⟨⊤,by simpa [bags,push] using (live hg).1,mem_insert_self _ _⟩
    · exact ⟨⊤,by simpa [bags,push] using (live hg).2,mem_insert_self _ _⟩
    · obtain ⟨b,h1,h2⟩ := T.edge v hg _ (Or.inl rfl)
      exact ⟨↑b,mem_image_of_mem _ h1,mem_image_of_mem _ h2⟩
    · obtain ⟨b,h1,h2⟩ := T.edge v hg _ (Or.inr rfl)
      exact ⟨↑b,mem_image_of_mem _ h1,mem_image_of_mem _ h2⟩

theorem capacity {w : ℕ} (width : ∀ b, (T.bag b).card ≤ w+1)
    (room : R.card ≤ w) (b : WithTop B) : (bags C T R b).card ≤ w+1 := by
  induction b using WithTop.recTopCoe with
  | top =>
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans room) _)
  | coe b => exact card_image_le.trans (width b)

end Research.PathStep

#print axioms Research.PathStep.previous
#print axioms Research.PathStep.latest
#print axioms Research.PathStep.through
#print axioms Research.PathStep.extend
#print axioms Research.PathStep.capacity
