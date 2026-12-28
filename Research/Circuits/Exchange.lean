import Research.Circuits.SeparatorRank
import Mathlib.Tactic.DeriveFintype

namespace Research.Exchange
open Research.SeparatorRank
inductive V (k : ℕ)
  | raw (s b : Bool) (i : Fin k)
  | bridge (i : Fin k)
  | test (s : Bool) (i : Fin k)
  | acc (s : Bool) (i : Fin (k+1))
  | out
  deriving DecidableEq, Fintype

open V
variable {k : ℕ}

def side : V k → Bool
  | raw s .. | test s _ | acc s _ => s
  | _ => false

def pin (b : Bool) : V k → V k
  | raw s a i => raw s a i
  | bridge i => raw b false i
  | test s i => if b then bridge i else raw s true i
  | acc s i => Fin.cases out (fun j => if b then test s j else acc s j.castSucc) i
  | out => acc b (Fin.last k)

def gate : V k → Bool
  | raw .. => false
  | acc _ i => decide (i.val ≠ 0)
  | _ => true

def depth : V k → ℕ
  | raw .. => 0
  | bridge _ => 1
  | test .. => 2
  | acc _ i => 3+i.val
  | out => 4+k

def net (k : ℕ) : Net (V k) where
  left := pin true
  right := pin false
  gate := gate
  fixed := fun v => match v with | acc .. => some true | _ => none
  depth := depth
  mask := fun v => match v with
    | bridge _ => fun a b => a ^^ b
    | test .. => fun a b => a == b
    | _ => Bool.and
  out := out
  prior := by
    intro v h
    cases v with
    | acc s i =>
      cases i using Fin.cases <;> simp [gate,pin,depth] at *; omega
    | _ => simp [gate,pin,depth] at *

def cut (k : ℕ) : Finset (V k) := insert out (Finset.univ.image bridge)

theorem separated (k : ℕ) : (cut k).card = k+1 ∧ (net k).Separates (cut k) side := by
  constructor
  · have inj : Function.Injective (@bridge k) := by intro i j h; cases h; rfl
    simp [cut,Finset.card_image_of_injective _ inj]
  intro v h hz
  cases v with
  | acc s i =>
    cases i using Fin.cases <;> simp [net,pin,side,gate] at *
  | _ => simp [net,gate,pin,side,cut] at *

abbrev Word (k : ℕ) := Fin k → Bool × Bool

def feed (u : Word k) : V k → Bool
  | raw s b i => if b then (u i).2 else if s then (u i).1 else (u i).1 ^^ (u i).2
  | _ => false

def run (x y : Word k) := (net k).eval (Net.splice side (feed x) (feed y))

theorem checkBit (x y : Word k) (i : Fin k) :
    (run x y (test true i) = true ∧ run x y (test false i) = true) ↔ x i = y i := by
  have rawVal (s b : Bool) : run x y (raw s b i) =
      feed (if s then x else y) (raw s b i) := by
    unfold run
    rw [Net.eval]
    cases s <;> simp [net,gate,Net.splice,side]
  have link : run x y (bridge i) = ((x i).1 ^^ ((y i).1 ^^ (y i).2)) := by
    change (net k).eval _ _ = _
    rw [Net.eval]
    change (run x y (raw true false i) ^^ run x y (raw false false i)) = _
    rw [rawVal,rawVal]
    rfl
  have cmp (s : Bool) : run x y (test s i) =
      (run x y (bridge i) == run x y (raw s true i)) := by
    unfold run
    rw [Net.eval]
    rfl
  rw [cmp,cmp,link,rawVal,rawVal]
  simp only [feed, ↓reduceIte, Bool.false_eq_true]
  generalize x i = a
  generalize y i = b
  revert a b
  decide

theorem prefixOK (x y : Word k) (j : Fin (k+1)) :
    (run x y (acc true j) = true ∧ run x y (acc false j) = true) ↔
      ∀ i : Fin k, i.val < j.val → x i = y i := by
  induction j using Fin.induction with
  | zero =>
    have base (s : Bool) : run x y (acc s 0) = true := by
      unfold run
      rw [Net.eval]
      rfl
    simp [base]
  | succ j ih =>
    have step (s : Bool) : run x y (acc s j.succ) =
        (run x y (test s j) && run x y (acc s j.castSucc)) := by
      unfold run
      rw [Net.eval]
      simp [net,gate,pin]
    rw [step,step,Bool.and_eq_true,Bool.and_eq_true,and_and_and_comm,checkBit,ih]
    simp only [Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨eq,h⟩ i hi
      by_cases e : i = j
      · exact e.symm ▸ eq
      exact h i (by omega)
    · intro h
      exact ⟨h j (by omega), fun i hi => h i (by omega)⟩

theorem sharp (k : ℕ) (K : Type) [Field K] :
    (cut k).card = k+1 ∧ (net k).Separates (cut k) side ∧
    (Matrix.of (fun x y : Word k => if run x y (net k).out then (1 : K) else 0)).rank =
      4^k := by
  classical
  refine ⟨(separated k).1,(separated k).2,?_⟩
  have ok (x y : Word k) : run x y (net k).out = true ↔ x = y := by
    unfold run
    rw [Net.eval]
    change (run x y (acc true (Fin.last k)) && run x y (acc false (Fin.last k))) = true ↔ _
    rw [Bool.and_eq_true,prefixOK]
    exact ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩
  have e : Matrix.of (fun x y : Word k => if run x y (net k).out then (1 : K) else 0) = 1 := by
    ext x y
    simp [Matrix.one_apply,ok]
  rw [e,Matrix.rank_one]
  simp [Word]

end Research.Exchange

#print axioms Research.Exchange.separated
#print axioms Research.Exchange.checkBit
#print axioms Research.Exchange.prefixOK
#print axioms Research.Exchange.sharp