import Research.Circuits.TrieStep
import Research.Circuits.SquareWidth

namespace Research.MinimumWidth
open Research.SeparatorRank Research.WidthTransfer Research.B2 Research.LiveWires
open Research.TrieStep Finset

def Realizable (n s w : ℕ) : Prop :=
  ∃ (V J : Type) (_ : DecidableEq V) (_ : Fintype V) (_ : PartialOrder J) (_ : Fintype J)
    (C : Net V) (label : Address n ≃ ↥C.inputs) (T : C.Decomposition J),
    (∀ x, C.eval (feed C label x) C.out = true ↔ MCSP x s) ∧
    ∀ j, (T.bag j).card ≤ w+1

theorem fromTrie {n s k : ℕ} (count : (yes n s).card+1 ≤ 2^k) :
    Realizable n s (2*k+3) := by
  classical
  obtain ⟨enc⟩ : Nonempty (Option ↥(yes n s) ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using count)
  obtain ⟨_,V,J,dv,fv,oj,fj,C,T,l,width,lab,out,_⟩ :=
    decideList (yes n s) enc (fun _ => false)
  let e : ↥C.inputs ≃ Address n := Equiv.ofBijective (fun i => l i.val) (by
    constructor
    · intro i j eq
      exact Subtype.ext (lab.1 i.property j.property eq)
    · intro a
      obtain ⟨v,hv,eq⟩ := (lab.2 a).mp (mem_univ a)
      exact ⟨⟨v,hv⟩,eq⟩)
  refine ⟨V,J,dv,fv,inferInstance,fj,C,e.symm,T,?_,width⟩
  intro x
  have agree : ∀ v ∈ C.inputs, feed C e.symm x v = x (l v) := by
    intro v hv
    unfold feed
    rw [dite_eq_left hv]
    rfl
  rw [out x _ agree,decide_eq_true_eq,yes_iff]

theorem upper {n s t : ℕ} (room : n+2 ≤ s) (bits : s ≤ 2^t) :
    Realizable n s (2*((t+9)*s+1)+3) := by
  apply fromTrie
  have le := DiagramCount.bitCount (yes n s)
    (fun x hx => (yes_iff x).mp hx) room t bits
  rw [pow_succ]
  have pos : 0 < 2^((t+9)*s) := Nat.pow_pos (by decide)
  omega

/-- An attained minimum over all network sizes and all finite tree decompositions. -/
theorem sharp (n : ℕ) (hn : 2^32 ≤ n) :
    let t := Nat.clog 2 (n^2)
    ∃ w, Realizable n (n^2) w ∧ (∀ d, Realizable n (n^2) d → w ≤ d) ∧
      t*n^2 ≤ 2*(w+1)+(61+4*Nat.clog 2 t)*n^2 ∧ w ≤ 2*(t+9)*n^2+5 := by
  classical
  intro t
  have up := upper (show n+2 ≤ n^2 by nlinarith)
    (show n^2 ≤ 2^t from Nat.le_pow_clog (by decide) _)
  have ex : ∃ d, Realizable n (n^2) d := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,fun d hd => Nat.find_min' ex hd,?_,?_⟩
  · obtain ⟨V,J,dv,fv,oj,fj,C,label,T,correct,width⟩ := Nat.find_spec ex
    exact SquareWidth.treeLower hn C label correct T _ width
  exact (Nat.find_min' ex up).trans (by ring_nf; exact le_rfl)

theorem logSmall (t : ℕ) (ht : 1024 ≤ t) : 16*Nat.clog 2 t ≤ t := by
  have g (r : ℕ) (hr : 64 ≤ r) : 16*(r+1) ≤ 2^r := by
    induction r,hr using Nat.le_induction with
    | base => decide
    | succ r hr ih => rw [pow_succ]; omega
  have le : t ≤ 2^(t/16) :=
    le_trans (by omega : t ≤ 16*(t/16+1)) (g _ (by omega))
  have := Nat.clog_le_of_le_pow le
  omega

theorem theta (n : ℕ) (hn : 2^512 ≤ n) :
    let t := Nat.clog 2 (n^2)
    ∃ w, Realizable n (n^2) w ∧ (∀ d, Realizable n (n^2) d → w ≤ d) ∧
      t*n^2 ≤ 4*w ∧ w ≤ 3*t*n^2 := by
  intro t
  obtain ⟨w,ok,minw,lo,hi⟩ := sharp n (by omega)
  have ht : 1024 ≤ t := by
    have le := Nat.clog_mono_right 2 (Nat.pow_le_pow_left hn 2)
    rw [← pow_mul,Nat.clog_pow _ _ (by decide)] at le
    exact le
  have pos : 1 ≤ n^2 := Nat.pow_pos (by omega)
  have gain : 1024*n^2 ≤ t*n^2 := Nat.mul_le_mul_right _ ht
  have loss := Nat.mul_le_mul_right (n^2) (logSmall t ht)
  change t*n^2 ≤ 2*(w+1)+(61+4*Nat.clog 2 t)*n^2 at lo
  change w ≤ 2*(t+9)*n^2+5 at hi
  exact ⟨w,ok,minw,by nlinarith only [lo,gain,loss,pos],by nlinarith only [hi,gain,pos]⟩

end Research.MinimumWidth

#print axioms Research.MinimumWidth.fromTrie
#print axioms Research.MinimumWidth.upper
#print axioms Research.MinimumWidth.sharp
#print axioms Research.MinimumWidth.logSmall
#print axioms Research.MinimumWidth.theta
