import Research.Circuits.LiveWires

namespace Research.TrieStep
open Research.LiveWires Finset
open scoped Classical
variable {P : Type} {S : Finset P} {A D : Finset (Signal P)} {w : ℕ}

def same (A : Finset (Signal P)) (x : P → Bool) : Signal P :=
  fun y => decide (∀ f ∈ A, f x = f y)

theorem term (h : Live S A w) (p : P) (room : A.card+1 ≤ w) (x : P → Bool)
    (D : Finset (Signal P)) (sub : D ⊆ A) :
    Live S (insert (same D x) A) w := by
  induction D using Finset.induction_on with
  | empty =>
    have e : same (∅ : Finset (Signal P)) x = fun _ => true := by funext y; simp [same]
    rw [e]
    exact constant h (by omega) p true
  | @insert f D _ ih =>
    have prev := ih (fun _ hu => sub (mem_insert_of_mem hu))
    let op := fun a b : Bool => a && decide (f x = b)
    have e : same (insert f D) x = fun y => op (same D x y) (f y) := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp [same,op,and_comm]
    rw [e]
    refine keep (A := insert (fun y => op (same D x y) (f y)) (insert (same D x) A))
      ⟨_,compute prev ((card_insert_le _ _).trans room) p op (mem_insert_self _ _)
        (mem_insert_of_mem (sub (mem_insert_self _ _)))⟩ ?_
    exact insert_subset (mem_insert_self _ _) (fun _ hu =>
      mem_insert_of_mem (mem_insert_of_mem hu))

def matchesAny (A : Finset (Signal P)) (X : Finset (P → Bool)) : Signal P :=
  fun y => decide (∃ x ∈ X, same A x y = true)

theorem accumulate (h : Live S A w) (p : P) (room : A.card+2 ≤ w)
    (X : Finset (P → Bool)) : Live S (insert (matchesAny A X) A) w := by
  induction X using Finset.induction_on with
  | empty =>
    have e : matchesAny A ∅ = fun _ => false := by funext y; simp [matchesAny]
    rw [e]
    exact constant h (by omega) p false
  | @insert x X _ ih =>
    have le := card_insert_le (matchesAny A X) A
    have tmp := term ih p (by omega) x A (subset_insert _ _)
    have e : matchesAny A (insert x X) =
        fun y => same A x y || matchesAny A X y := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp [matchesAny]
    rw [e]
    have add := compute (f := same A x) (g := matchesAny A X) tmp
      ((card_insert_le _ _).trans (by omega)) p (· || ·) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _))
    exact keep ⟨_,add⟩ (insert_subset (mem_insert_self _ _) (fun _ hu =>
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu))))

def Determines (A : Finset (Signal P)) (f : Signal P) :=
  ∀ x y, (∀ g ∈ A, g x = g y) → f x = f y

noncomputable section
local instance (priority := high) : DecidableEq (Signal P) := Classical.decEq _

variable [Fintype P]
theorem lookup (h : Live S A w) (p : P) (room : A.card+2 ≤ w)
    (f : Signal P) (hf : Determines A f) : Live S (insert f A) w := by
  let X := univ.filter fun x => f x = true
  have e : matchesAny A X = f := by
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [matchesAny,same,decide_eq_true_eq,X,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,eq⟩
      exact (hf x y eq).symm.trans hx
    exact fun hy => ⟨y,hy,fun _ _ => rfl⟩
  apply keep (accumulate h p room X)
  rw [e]


theorem transition (h : Live S A w) (p : P) (room : A.card+D.card+2 ≤ w)
    (hd : ∀ f ∈ D, Determines A f) : Live S D w := by
  suffices Live S (D ∪ A) w from keep this subset_union_left
  induction D using Finset.induction_on with
  | empty => simpa using h
  | @insert f D fresh ih =>
    rw [card_insert_of_notMem fresh] at room
    have prev := ih (by omega) (fun g hg => hd g (mem_insert_of_mem hg))
    rw [insert_union]
    apply lookup prev p
    · have := card_union_le D A
      omega
    exact fun x y eq => hd f (mem_insert_self _ _) x y (fun g hg => eq g (mem_union_right _ hg))

variable [DecidableEq P] (Y : Finset (P → Bool)) {k : ℕ}

def agrees (S : Finset P) (x : P → Bool) (u : ↥Y) : Prop :=
  ∀ i ∈ S, x i = u.val i

noncomputable def pick (F : ↥Y → Prop) : Option ↥Y :=
  if h : ∃ u, F u then some h.choose else none

omit [Fintype P] [DecidableEq P] in
theorem transfer {S : Finset P} {x y : P → Bool}
    (eq : pick Y (agrees Y S x) = pick Y (agrees Y S y)) {u : ↥Y} (hu : agrees Y S x u) :
    agrees Y S y u := by
  unfold pick at eq
  rw [dite_eq_left (show ∃ v, agrees Y S x v from ⟨u,hu⟩)] at eq
  split at eq
  next h =>
    have hx : ∃ v, agrees Y S x v := ⟨u,hu⟩
    have e : hx.choose = h.choose := Option.some.inj eq
    intro i hi
    rw [h.choose_spec i hi,← e,← hx.choose_spec i hi,hu i hi]
  contradiction

variable (enc : Option ↥Y ↪ (Fin k → Bool))

noncomputable def registers (S : Finset P) : Finset (Signal P) :=
  univ.image (fun i x => enc (pick Y (agrees Y S x)) i)

omit [Fintype P] [DecidableEq P] in
theorem count (S : Finset P) : (registers Y enc S).card ≤ k :=
  card_image_le.trans (by simp)

omit [Fintype P] [DecidableEq P] in
theorem decode {x y : P → Bool}
    (eq : ∀ g ∈ registers Y enc S, g x = g y) :
    agrees Y S x = agrees Y S y := by
  have e : pick Y (agrees Y S x) = pick Y (agrees Y S y) := by
    apply enc.injective
    exact funext fun i => eq _ (mem_image_of_mem _ (mem_univ i))
  exact funext fun _ => propext ⟨transfer Y e,transfer Y e.symm⟩

theorem run (p : P) (S : Finset P) :
    Live S (registers Y enc S) (2*k+3) := by
  induction S using Finset.induction_on with
  | empty =>
    apply transition (initial p _) p
    · have := count Y enc ∅
      simp only [card_empty]
      omega
    intro f hf x y _
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    have e : agrees Y ∅ x = agrees Y ∅ y := by funext u; simp [agrees]
    simp only [e]
  | @insert i S fresh ih =>
    have size := count Y enc S
    have step := LiveWires.read ih (by omega) i fresh
    apply transition step p
    · have := card_insert_le ((fun x => x i) : Signal P) (registers Y enc S)
      have := count Y enc (insert i S)
      omega
    intro f hf x y eq
    have prev := decode Y enc (S := S) (x := x) (y := y)
      (fun g hg => eq g (mem_insert_of_mem hg))
    have bit : x i = y i := eq _ (mem_insert_self _ _)
    have e : agrees Y (insert i S) x = agrees Y (insert i S) y := by
      funext u
      have e0 := congrFun prev u
      simp only [agrees,forall_mem_insert,bit] at e0 ⊢
      rw [e0]
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    simp only [e]

include enc in
theorem decideList (p : P) :
    ∃ A, Built univ A (2*k+3) (fun x => decide (x ∈ Y)) := by
  have size := count Y enc univ
  let f : Signal P := fun x => decide (x ∈ Y)
  have determine : Determines (registers Y enc univ) f := by
    intro x y eq
    have e := decode Y enc eq
    have key (z : P → Bool) : z ∈ Y ↔ ∃ u, agrees Y univ z u := by
      constructor
      · exact fun h => ⟨⟨z,h⟩,fun _ _ => rfl⟩
      rintro ⟨u,hu⟩
      have ez : z = u.val := funext fun i => hu i (mem_univ _)
      exact ez.symm ▸ u.property
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq,key x,key y,e]
  have last := lookup (run Y enc p univ) p (by omega) f determine
  have small := keep (D := {f}) last (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact ⟨_,compute (f := f) (g := f) small (by simp) p (fun a _ => a)
    (mem_singleton_self _) (mem_singleton_self _)⟩

end

end Research.TrieStep

#print axioms Research.TrieStep.term
#print axioms Research.TrieStep.accumulate
#print axioms Research.TrieStep.lookup
#print axioms Research.TrieStep.transition
#print axioms Research.TrieStep.transfer
#print axioms Research.TrieStep.count
#print axioms Research.TrieStep.decode
#print axioms Research.TrieStep.run
#print axioms Research.TrieStep.decideList
