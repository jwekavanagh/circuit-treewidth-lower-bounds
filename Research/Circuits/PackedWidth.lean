import Research.Circuits.WidthTransfer
import Research.Circuits.ParitySplit

namespace Research.PackedWidth
open Research.B2 Research.LookupBank Research.ParitySplit Research.WidthTransfer
open Research.SeparatorRank Research.OrderedWidth Finset
variable {n q p l a b c s B t : ℕ}

structure Budget (n q p l a b c s B t : ℕ) : Prop where
  room : n+2 ≤ s
  bits : s ≤ 2^t
  bound : (2:ℤ)^n ≤ (B:ℤ)^2
  high : 0 < q
  mid : 0 < p
  qa : q ≤ 2^a
  pb : p ≤ 2^b
  lc : l ≤ 2^c
  cap : (a+b+c)*n+cost a b c q p l ≤ s

theorem tree {V J : Type} [DecidableEq V] [Fintype V] [PartialOrder J] [Fintype J]
    (h : Budget n q p l a b c s B t)
    (size : 3*(2^(a+b+c)*(B+1)) ≤ 2^n+3*B)
    (hn : 2 ≤ 2^n)
    (C : Net V) (label : Address n ≃ ↥C.inputs)
    (correct : ∀ x, C.eval (feed C label x) C.out = true ↔ MCSP x s)
    (T : C.Decomposition J) (w : ℕ) (width : ∀ j, (T.bag j).card ≤ w+1) :
    2*(q*p*l) ≤ 2*(w+1)+(t+9)*s := by
  have count : C.inputs.card = 2^n := by
    simpa [Address] using (Fintype.card_congr label).symm
  apply information (W := 2^(2*(w+1))) h.room h.bits _ le_rfl
  rw [← payload q p l]
  apply exactTree C label correct T w width (hn.trans count.ge)
  intro S left right
  let side := fun x => decide ((label x).val ∈ S)
  apply family side h.bound _ h.high h.mid h.qa h.pb h.lc h.cap
  intro v
  let g := fun x => (label x).val
  have sub : (if v then C.inputs ∩ S else C.inputs \ S) ⊆ (bucket side v).image g := by
    intro y hy
    have mem : y ∈ C.inputs := by
      cases v
      · exact (mem_sdiff.mp hy).1
      · exact (mem_inter.mp hy).1
    refine mem_image.mpr ⟨label.symm ⟨y,mem⟩,?_,by simp [g]⟩
    cases v
    · simpa [bucket,side] using (mem_sdiff.mp hy).2
    · simpa [bucket,side] using (mem_inter.mp hy).2
  have le := (card_le_card sub).trans card_image_le
  cases v <;> simp at le <;> omega

variable {Q : Type}
theorem nondet (h : Budget n q p l a b c s B t) (side : Address n → Bool)
    (size : ∀ i, 2^(a+b+c)*(B+1) ≤ (bucket side i).card+B)
    (first last : List (Read (Address n) (Q → Q → Prop))) (start stop : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, path (readValues first x) start u → u ∈ cut)
    (correct : ∀ x, MCSP x s ↔ path (readValues (first ++ last) x) start stop)
    (d : ℕ) (space : cut.card ≤ 2^d) :
    2*(q*p*l) ≤ d+(t+9)*s := by
  obtain ⟨words,recov,cheap⟩ := family side h.bound size h.high h.mid h.qa h.pb h.lc h.cap
  have le := exactNondet side words recov cheap first last start stop cut pre post reach correct
  rw [payload] at le
  exact information h.room h.bits le space

theorem weighted {K : Type} [Field K] [Fintype Q] [DecidableEq Q]
    (h : Budget n q p l a b c s B t) (side : Address n → Bool)
    (size : ∀ i, 2^(a+b+c)*(B+1) ≤ (bucket side i).card+B)
    (first last : List (Read (Address n) (Matrix Q Q K))) (start stop : Q) (cut : Finset Q)
    (pre : ∀ r ∈ first, side r.1 = true) (post : ∀ r ∈ last, side r.1 = false)
    (reach : ∀ x u, u ∉ cut → (readValues first x).prod start u = 0)
    (correct : ∀ x, MCSP x s ↔ (readValues (first ++ last) x).prod start stop ≠ 0)
    (d : ℕ) (space : cut.card ≤ 2^d) :
    2*(q*p*l) ≤ d+(t+9)*s := by
  obtain ⟨words,recov,cheap⟩ := family side h.bound size h.high h.mid h.qa h.pb h.lc h.cap
  have le := exactWeighted side words recov cheap first last start stop cut pre post reach correct
  rw [payload] at le
  exact information h.room h.bits le space

end Research.PackedWidth

#print axioms Research.PackedWidth.tree
#print axioms Research.PackedWidth.nondet
#print axioms Research.PackedWidth.weighted
