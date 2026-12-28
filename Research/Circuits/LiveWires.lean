import Research.Circuits.PathStep

namespace Research.LiveWires
open Research.SeparatorRank Research.PathStep Finset
open scoped Classical

abbrev Signal (P : Type) := (P → Bool) → Bool
variable {P V : Type} [DecidableEq V] [Fintype V]

def Labels (C : Net V) (lab : V → P) (S : Finset P) : Prop :=
  Set.InjOn lab ↑C.inputs ∧ ∀ i, i ∈ S ↔ ∃ v ∈ C.inputs, lab v = i

def Shows (C : Net V) (lab : V → P) (v : V) (f : Signal P) : Prop :=
  ∀ x y, (∀ i ∈ C.inputs, y i = x (lab i)) → C.eval y v = f x

/-- The current output is tracked separately, so the last step can be
used as the output of a complete network without modifying its graph. -/
def Built (S : Finset P) (A : Finset (Signal P)) (w : ℕ) (f : Signal P) : Prop :=
  ∃ (V J : Type) (_ : DecidableEq V) (_ : Fintype V) (_ : LinearOrder J) (_ : Fintype J)
    (C : Net V) (T : C.Decomposition J) (lab : V → P),
    (∀ b, (T.bag b).card ≤ w+1) ∧ Labels C lab S ∧ Shows C lab C.out f ∧
    ∀ g ∈ A, ∃ v ∈ T.bag T.root, Shows C lab v g

def Live (S : Finset P) (A : Finset (Signal P)) (w : ℕ) := ∃ f, Built S A w f

variable {S U : Finset P} {A D : Finset (Signal P)} {w : ℕ} {f g : Signal P}

theorem keep (h : Live S A w) (sub : D ⊆ A) : Live S D w := by
  obtain ⟨f,V,J,dv,fv,oj,fj,C,T,l,b,lab,out,hs⟩ := h
  exact ⟨f,V,J,dv,fv,oj,fj,C,T,l,b,lab,out,fun g hg => hs g (sub hg)⟩

theorem initial (p : P) (w : ℕ) : Live (∅ : Finset P) ∅ w := by
  let C : Net Unit := ⟨fun _ => false,fun _ => some false,id,id,fun _ => (· && ·),
    fun _ => 0,by simp,()⟩
  let T : C.Decomposition Unit := {
    root := ()
    below := by simp
    chain := fun _ _ => le_total _ _
    bag := fun _ => {()}
    top := fun _ => ()
    occurs := by simp
    highest := by simp
    connected := by simp
    edge := by simp [C] }
  refine ⟨fun _ => false,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    C,T,fun _ => p,?_,?_,?_,by simp⟩
  · simp [T]
  · simp [Labels,Net.inputs,C]
  · intro x y _
    rw [Net.eval]
    rfl

omit [DecidableEq V] in
theorem oldInput (C : Net V) (o : Op V) (v : V) :
    some v ∈ (push C o).inputs ↔ v ∈ C.inputs := by
  simp only [Net.inputs,mem_filter,mem_univ,true_and]
  rfl

omit [DecidableEq V] in
theorem labelStep (C : Net V) (l : V → P) (lab : Labels C l S)
    (o : Op V) (p : P) (fresh : none ∈ (push C o).inputs → p ∉ S)
    (next : ∀ i, i ∈ U ↔ i ∈ S ∨ none ∈ (push C o).inputs ∧ p = i) :
    Labels (push C o) (fun z => z.elim p l) U := by
  constructor
  · rintro (_|u) hu (_|v) hv eq
    · rfl
    · exact False.elim (fresh hu ((lab.2 _).mpr ⟨v,(oldInput C o v).mp hv,eq.symm⟩))
    · exact False.elim (fresh hv ((lab.2 _).mpr ⟨u,(oldInput C o u).mp hu,eq⟩))
    · exact congrArg some (lab.1 ((oldInput C o u).mp hu) ((oldInput C o v).mp hv) eq)
  · intro i
    rw [next,lab.2]
    constructor
    · rintro (⟨v,hv,e⟩|⟨h,e⟩)
      · exact ⟨some v,(oldInput C o v).mpr hv,e⟩
      exact ⟨none,h,e⟩
    rintro ⟨_|v,h,e⟩
    · exact Or.inr ⟨h,e⟩
    exact Or.inl ⟨v,(oldInput C o v).mp h,e⟩

theorem attach (h : Live S A w) (room : A.card ≤ w) (p : P)
    (make : ∀ {V : Type} [DecidableEq V] [Fintype V] (C : Net V) (l : V → P)
      (R : Finset V), (∀ g ∈ A, ∃ v ∈ R, Shows C l v g) →
      ∃ o : Op V, (o.gate = true → o.u ∈ R ∧ o.v ∈ R) ∧
        (none ∈ (push C o).inputs → p ∉ S) ∧
        (∀ i, i ∈ U ↔ i ∈ S ∨ none ∈ (push C o).inputs ∧ p = i) ∧
        Shows (push C o) (fun z => z.elim p l) none f) :
    Built U (insert f A) w f := by
  obtain ⟨_,V,J,dv,fv,oj,fj,C,T,l,b,lab,_,hs⟩ := h
  choose v hv using fun g : ↥A => hs g g.property
  let R := univ.image v
  have sub : R ⊆ T.bag T.root := by
    intro u hu
    obtain ⟨g,_,rfl⟩ := mem_image.mp hu
    exact (hv g).1
  have size : R.card ≤ w := card_image_le.trans (by simpa using room)
  have av : ∀ g ∈ A, ∃ u ∈ R, Shows C l u g :=
    fun g hg => ⟨v ⟨g,hg⟩,mem_image_of_mem v (mem_univ _),(hv ⟨g,hg⟩).2⟩
  obtain ⟨o,live,fresh,next,out⟩ := make C l R av
  refine ⟨Option V,WithTop J,inferInstance,inferInstance,inferInstance,inferInstance,push C o,
    extend C T R o sub live,fun z => z.elim p l,capacity C T R b size,
    labelStep C l lab o p fresh next,out,?_⟩
  intro g hg
  rcases mem_insert.mp hg with rfl|hg
  · exact ⟨none,mem_insert_self _ _,out⟩
  obtain ⟨u,hu,eval⟩ := av g hg
  refine ⟨some u,mem_insert_of_mem (mem_image_of_mem _ hu),?_⟩
  intro x y agree
  rw [previous]
  exact eval x (y ∘ some) (fun i hi => agree (some i) ((oldInput C o i).mpr hi))

omit [DecidableEq V] in
theorem newInput (C : Net V) (o : Op V) :
    none ∈ (push C o).inputs ↔ o.gate = false ∧ o.fixed = none := by
  simp only [Net.inputs,mem_filter,mem_univ,true_and]
  rfl

theorem read [DecidableEq P] (h : Live S A w) (room : A.card ≤ w) (p : P) (fresh : p ∉ S) :
    Live (insert p S) (insert (fun x => x p) A) w := by
  refine ⟨fun x => x p,attach h room p ?_⟩
  intro V dv fv C l R _
  let o : Op V := ⟨false,none,C.out,C.out,fun _ _ => false⟩
  refine ⟨o,by simp [o],fun _ => fresh,?_,?_⟩
  · intro i
    rw [mem_insert,newInput]
    simp [o,or_comm,eq_comm]
  · intro x y agree
    rw [latest]
    exact agree none ((newInput C o).mpr ⟨rfl,rfl⟩)

theorem constant (h : Live S A w) (room : A.card ≤ w) (p : P) (b : Bool) :
    Live S (insert (fun _ => b) A) w := by
  refine ⟨fun _ => b,attach h room p ?_⟩
  intro V dv fv C l R _
  let o : Op V := ⟨false,some b,C.out,C.out,fun _ _ => false⟩
  refine ⟨o,by simp [o],by rw [newInput]; simp [o],?_,?_⟩
  · intro i; rw [newInput]; simp [o]
  · intro x y _
    rw [latest]
    rfl

theorem compute (h : Live S A w) (room : A.card ≤ w) (p : P)
    (op : Bool → Bool → Bool) (hf : f ∈ A) (hg : g ∈ A) :
    Built S (insert (fun x => op (f x) (g x)) A) w (fun x => op (f x) (g x)) := by
  apply attach h room p
  intro V dv fv C l R av
  obtain ⟨u,hu,eu⟩ := av f hf
  obtain ⟨v,hv,ev⟩ := av g hg
  let o : Op V := ⟨true,none,u,v,op⟩
  refine ⟨o,fun _ => ⟨hu,hv⟩,by rw [newInput]; simp [o],?_,?_⟩
  · intro i; rw [newInput]; simp [o]
  · intro x y agree
    have old : ∀ i ∈ C.inputs, (y ∘ some) i = x (l i) :=
      fun i hi => agree (some i) ((oldInput C o i).mpr hi)
    rw [latest]
    exact congrArg₂ op (eu x _ old) (ev x _ old)

end Research.LiveWires

#print axioms Research.LiveWires.keep
#print axioms Research.LiveWires.initial
#print axioms Research.LiveWires.oldInput
#print axioms Research.LiveWires.labelStep
#print axioms Research.LiveWires.attach
#print axioms Research.LiveWires.newInput
#print axioms Research.LiveWires.read
#print axioms Research.LiveWires.constant
#print axioms Research.LiveWires.compute
