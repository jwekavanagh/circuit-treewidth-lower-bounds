import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
namespace Research.SeparatorRank
/-- Full binary basis. Each vertex represents one wire. A nongate
is a raw input unless it has a fixed constant value. -/
structure Net (V : Type) where
  gate : V → Bool
  fixed : V → Option Bool
  left : V → V
  right : V → V
  mask : V → Bool → Bool → Bool
  depth : V → ℕ
  prior : ∀ v, gate v = true →
    depth (left v) < depth v ∧ depth (right v) < depth v
  out : V

namespace Net
variable {V : Type} (C : Net V)

def eval (x : V → Bool) (v : V) : Bool :=
  if _h : C.gate v then
    C.mask v (eval x (C.left v)) (eval x (C.right v))
  else (C.fixed v).getD (x v)
termination_by C.depth v
decreasing_by
  · exact (C.prior v _h).1
  · exact (C.prior v _h).2

def splice (side : V → Bool) (x y : V → Bool) : V → Bool :=
  fun v => if side v then x v else y v

def Separates (Z : Finset V) (side : V → Bool) : Prop :=
  ∀ v, C.gate v = true → v ∉ Z →
    (C.left v ∈ Z ∨ side (C.left v) = side v) ∧
    (C.right v ∈ Z ∨ side (C.right v) = side v)

def record (Z : Finset V) (x : V → Bool) : ↥Z → Bool × Bool :=
  fun v => (C.eval x v,if C.gate v then C.eval x (C.left v) else false)

/-- Only the first pin and the output need be recorded. On a separator
gate, use the computation on the side supplying the second pin. -/
theorem spliceEval (Z : Finset V) (side : V → Bool) (sep : C.Separates Z side)
    (x y : V → Bool) (same : C.record Z x = C.record Z y) :
    C.eval (splice side x y) = splice side (C.eval x) (C.eval y) := by
  have agree (v : V) (hv : v ∈ Z) : C.eval x v = C.eval y v :=
    congrArg Prod.fst (congrFun same ⟨v,hv⟩)
  have step (n : ℕ) (v : V) (lt : C.depth v < n) :
      C.eval (splice side x y) v = splice side (C.eval x) (C.eval y) v := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      by_cases gate : C.gate v = true
      · obtain ⟨hl,hr⟩ := C.prior v gate
        rw [eval, dite_eq_left gate, ih _ (by omega), ih _ (by omega)]
        have gx : C.eval x v = C.mask v (C.eval x (C.left v)) (C.eval x (C.right v)) := by
          rw [eval,dite_eq_left gate]
        have gy : C.eval y v = C.mask v (C.eval y (C.left v)) (C.eval y (C.right v)) := by
          rw [eval,dite_eq_left gate]
        by_cases hv : v ∈ Z
        · have first : C.eval x (C.left v) = C.eval y (C.left v) := by
            simpa [record,gate] using congrArg Prod.snd (congrFun same ⟨v,hv⟩)
          have e := agree v hv
          unfold splice
          rw [e,ite_self,first,ite_self]
          split
          · rw [← first,← gx,e]
          · exact gy.symm
        · obtain ⟨l,r⟩ := sep v gate hv
          have pin (u : V) (hu : u ∈ Z ∨ side u = side v) :
              splice side (C.eval x) (C.eval y) u =
              if side v then C.eval x u else C.eval y u := by
            rcases hu with h | h
            · simp [splice,agree u h]
            · simp [splice,h]
          rw [pin _ l,pin _ r]
          cases e : side v <;> simp [splice,e,gx,gy]
      · unfold splice
        rw [eval,dite_eq_right gate,eval,dite_eq_right gate,eval,dite_eq_right gate]
        cases side v <;> simp
  funext v
  exact step (C.depth v+1) v (by omega)

theorem spliceRecord (Z : Finset V) (side : V → Bool) (sep : C.Separates Z side)
    (x y : V → Bool) (same : C.record Z x = C.record Z y) :
    C.record Z (splice side x y) = C.record Z x := by
  funext v
  have a := congrArg Prod.fst (congrFun same v)
  have b := congrArg Prod.snd (congrFun same v)
  unfold record at a b ⊢
  rw [C.spliceEval Z side sep x y same]
  cases g : C.gate v <;> simp [g] at a b ⊢ <;> simp [splice,a,b]

end Net
namespace Net
open Finset
variable {V B : Type} [DecidableEq V] [PartialOrder B] (C : Net V)

/-- A rooted tree given by the descendant order. Every upper cone is
a chain. The top occurrence of a wire is specified, and all intervening
bags contain it. Repetitions of the same bag are allowed. -/
structure Decomposition (B : Type) [PartialOrder B] where
  root : B
  below : ∀ b, b ≤ root
  chain : ∀ {u v b : B}, b ≤ u → b ≤ v → u ≤ v ∨ v ≤ u
  bag : B → Finset V
  top : V → B
  occurs : ∀ v, v ∈ bag (top v)
  highest : ∀ b v, v ∈ bag b → b ≤ top v
  connected : ∀ b t v, v ∈ bag b → b ≤ t → t ≤ top v → v ∈ bag t
  edge : ∀ v, C.gate v = true → ∀ u, u = C.left v ∨ u = C.right v →
    ∃ b, u ∈ bag b ∧ v ∈ bag b

def Closed (Z S : Finset V) : Prop :=
  ∀ v, C.gate v = true → v ∉ Z → ∀ u, u = C.left v ∨ u = C.right v →
    u ∉ Z → (u ∈ S ↔ v ∈ S)

theorem closedUnion {Z S T : Finset V} (s : C.Closed Z S) (t : C.Closed Z T) :
    C.Closed Z (S ∪ T) := by
  intro v g hv u hu h
  simp only [mem_union,s v g hv u hu h,t v g hv u hu h]

/-- If one endpoint is assigned to a proper subtree and the other is
not, the latter must occur at the cut whenever the subtree reaches the
cut's child. We use the whole branch below the cut, along the common
chain of ancestors of a chosen vertex. -/
def branch (T : C.Decomposition B) (b a : B) (v : V) : Prop :=
  ∃ c, c < b ∧ a ≤ c ∧ T.top v ≤ c

omit [DecidableEq V] in
theorem branchEdge (T : C.Decomposition B) (b a : B) (u v : V)
    (adj : ∃ t, u ∈ T.bag t ∧ v ∈ T.bag t)
    (outside : v ∉ T.bag b) (h : C.branch T b a u) :
    C.branch T b a v := by
  obtain ⟨c,hc,ac,uc⟩ := h
  obtain ⟨t,ut,vt⟩ := adj
  have tc := (T.highest t u ut).trans uc
  rcases T.chain tc (T.highest t v vt) with cv | vc
  · rcases T.chain hc.le cv with bv | vb
    · exact (outside (T.connected t b v vt (tc.trans hc.le) bv)).elim
    · exact ⟨T.top v,lt_of_le_of_ne vb (fun e => outside (e ▸ T.occurs v)),
        ac.trans cv,le_rfl⟩
  · exact ⟨c,hc,ac,vc⟩

theorem balancedUnion [Fintype V] (Z R H : Finset V)
    (large : 2 ≤ R.card) (many : R.card < 2 * H.card) (sub : H ⊆ R)
    (cover : ∀ v ∈ H, ∃ S, C.Closed Z S ∧ v ∈ S ∧ 3*(R ∩ S).card ≤ 2*R.card) :
    ∃ S, C.Closed Z S ∧ R.card ≤ 3*(R ∩ S).card ∧ 3*(R ∩ S).card ≤ 2*R.card := by
  classical
  let small := (univ : Finset (Finset V)).filter
    (fun S => C.Closed Z S ∧ 3*(R ∩ S).card < R.card)
  have empty : C.Closed Z ∅ := by intro v g hv u hu h; simp
  have ne : small.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty,by rw [inter_empty,card_empty]; omega⟩⟩
  obtain ⟨S,hs,maximal⟩ := exists_max_image small (fun s => (R ∩ s).card) ne
  obtain ⟨cls,low⟩ := (mem_filter.mp hs).2
  obtain ⟨v,hv,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (R ∩ S).card < H.card by omega)
  obtain ⟨A,clA,hit,upper⟩ := cover v hv
  by_cases big : R.card ≤ 3*(R ∩ A).card
  · exact ⟨A,clA,big,upper⟩
  have more : (R ∩ S).card < (R ∩ (S ∪ A)).card := by
    apply card_lt_card
    refine ⟨fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_union_left _ (mem_inter.mp hx).2⟩,?_⟩
    intro rev
    exact miss (rev (mem_inter.mpr ⟨sub hv,mem_union_right _ hit⟩))
  have join := C.closedUnion cls clA
  refine ⟨S ∪ A,join,?_,?_⟩
  · by_contra! few
    exact (not_lt_of_ge (maximal _ (mem_filter.mpr ⟨mem_univ _,join,few⟩))) more
  · rw [inter_union_distrib_left]
    have := card_union_le (R ∩ S) (R ∩ A)
    omega

end Net


namespace Net
open Finset
variable {V B : Type} [DecidableEq V] [Fintype V] [PartialOrder B] [Fintype B]
  (C : Net V)

/-- Every set of at least two marked vertices admits a one-third
balanced split. Marks in the separator can be placed independently. -/
theorem balancedBag (T : C.Decomposition B) (R : Finset V) (large : 2 ≤ R.card) :
    ∃ b S, C.Closed (T.bag b) S ∧ R.card ≤ 3*(R ∩ S).card ∧
      R.card ≤ 3*(R \ S).card := by
  classical
  let level := fun b : B => (univ.filter (fun t => t ≤ b)).card
  have strict : StrictMono level := by
    intro a b hab
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans hab.le⟩,?_⟩
    intro rev
    exact hab.not_ge (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ b,le_rfl⟩))).2
  let marks := fun b => R.filter (fun v => T.top v ≤ b)
  let heavy := univ.filter (fun b => R.card < 2*(marks b).card)
  have root : marks T.root = R := by ext v; simp [marks,T.below]
  have ne : heavy.Nonempty := by
    refine ⟨T.root,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [root]
    omega
  obtain ⟨b,hb,least⟩ := exists_min_image heavy level ne
  have light (c : B) (hc : c < b) : 2*(marks c).card ≤ R.card := by
    by_contra! more
    exact (strict hc).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,more⟩))
  have cover (v : V) (hv : v ∈ marks b) :
      ∃ S, C.Closed (T.bag b) S ∧ v ∈ S ∧ 3*(R ∩ S).card ≤ 2*R.card := by
    by_cases atBag : v ∈ T.bag b
    · refine ⟨{v},?_,by simp,?_⟩
      · intro t _ ht u _ hu
        have tu : t ≠ v := fun e => ht (e.symm ▸ atBag)
        have uu : u ≠ v := fun e => hu (e.symm ▸ atBag)
        simp [tu,uu]
      · have le := card_le_card (inter_subset_right (s₁ := R) (s₂ := ({v} : Finset V)))
        rw [card_singleton] at le
        omega
    have vb : T.top v < b :=
      lt_of_le_of_ne (mem_filter.mp hv).2 (fun e => atBag (e ▸ T.occurs v))
    let chain := univ.filter (fun c => c < b ∧ T.top v ≤ c)
    have available : chain.Nonempty :=
      ⟨T.top v,mem_filter.mpr ⟨mem_univ _,vb,le_rfl⟩⟩
    obtain ⟨c,hc,high⟩ := exists_max_image chain level available
    obtain ⟨cb,vc⟩ := (mem_filter.mp hc).2
    let S := univ.filter (C.branch T b (T.top v))
    refine ⟨S,?_,mem_filter.mpr ⟨mem_univ _,c,cb,vc,vc⟩,?_⟩
    · intro t gate ht u adj hu
      obtain ⟨p,up,tp⟩ := T.edge t gate u adj
      simp only [S,mem_filter,mem_univ,true_and]
      exact ⟨C.branchEdge T b _ u t ⟨p,up,tp⟩ ht,C.branchEdge T b _ t u ⟨p,tp,up⟩ hu⟩
    · have sub : R ∩ S ⊆ marks c := by
        intro u hu
        obtain ⟨raw,site⟩ := mem_inter.mp hu
        obtain ⟨z,zb,vz,uz⟩ := (mem_filter.mp site).2
        refine mem_filter.mpr ⟨raw,uz.trans ?_⟩
        rcases T.chain vz vc with zc | cz
        · exact zc
        · by_contra bad
          have h := lt_of_le_of_ne cz (fun eq => bad eq.ge)
          exact (strict h).not_ge (high z (mem_filter.mpr ⟨mem_univ _,zb,vz⟩))
      have := card_le_card sub
      have := light c cb
      omega
  obtain ⟨S,closed,lo,hi⟩ := C.balancedUnion (T.bag b) R (marks b) large
    (mem_filter.mp hb).2 (filter_subset _ _) cover
  refine ⟨b,S,closed,lo,?_⟩
  have := card_sdiff_add_card_inter R S
  omega

end Net


namespace Net
open Finset
variable {V B : Type} [DecidableEq V] [Fintype V] [PartialOrder B] [Fintype B]
  (C : Net V)

def inputs : Finset V :=
  univ.filter fun v => C.gate v = false ∧ C.fixed v = none

omit [Fintype V] in
theorem closedSeparator {Z S : Finset V} (cl : C.Closed Z S) :
    C.Separates Z (fun v => decide (v ∈ S)) := by
  intro v g hv
  have side (u : V) (adj : u = C.left v ∨ u = C.right v) :
      u ∈ Z ∨ decide (u ∈ S) = decide (v ∈ S) := by
    by_cases h : u ∈ Z
    · exact Or.inl h
    · exact Or.inr (by simp [cl v g hv u adj h])
  exact ⟨side _ (.inl rfl),side _ (.inr rfl)⟩
end Net

end Research.SeparatorRank
#print axioms Research.SeparatorRank.Net.spliceEval
#print axioms Research.SeparatorRank.Net.spliceRecord
#print axioms Research.SeparatorRank.Net.closedUnion
#print axioms Research.SeparatorRank.Net.branchEdge
#print axioms Research.SeparatorRank.Net.balancedUnion
#print axioms Research.SeparatorRank.Net.balancedBag
#print axioms Research.SeparatorRank.Net.closedSeparator
