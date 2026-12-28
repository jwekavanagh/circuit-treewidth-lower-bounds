import Research.Circuits.LookupBank
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace Research.SquareCap
open Research.LookupBank

theorem growth (t : ℕ) (h : 64 ≤ t) : 2*t^4 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    have e : (t+1)^4 ≤ 2*t^4 := by
      have le := Nat.pow_le_pow_left (show 8*(t+1) ≤ 9*t by omega) 4
      nlinarith only [le,Nat.zero_le (t^4)]
    omega

theorem rounded (x : ℕ) (hx : 1 < x) : 2^(Nat.clog 2 x) ≤ 2*x := by
  have pos := Nat.clog_pos (by decide : 1 < 2) hx
  have lo := Nat.pow_pred_clog_lt_self 2 hx
  rw [Nat.pred_eq_sub_one] at lo
  calc
    _ = 2*2^(Nat.clog 2 x - 1) := by rw [← pow_succ',Nat.sub_add_cancel pos]
    _ ≤ _ := by omega

theorem scales (n : ℕ) (hn : 2^32 ≤ n) :
    let t := Nat.clog 2 (n^2)
    let b := Nat.clog 2 t
    64 ≤ t ∧ t^2 ≤ n ∧ 2*b ≤ t := by
  intro t b
  have ht : 64 ≤ t := by
    have le := Nat.clog_mono_right 2 (Nat.pow_le_pow_left hn 2)
    rw [← pow_mul,Nat.clog_pow _ _ (by decide)] at le
    exact le
  have sn : 1 < n^2 := by nlinarith
  have g := growth t ht
  have h : 2^t ≤ 2*n^2 := rounded _ sn
  have rb : 2^b ≤ 2*t := rounded _ (by omega)
  refine ⟨ht,?_,?_⟩
  · by_contra! e
    have := Nat.pow_le_pow_left (show n+1 ≤ t^2 by omega) 2
    nlinarith only [g,h,this,Nat.zero_le n]
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 2 b,pow_mul]
    have le := Nat.pow_le_pow_left rb 2
    have l : 2 ≤ t^2 := by nlinarith
    nlinarith only [g,le,Nat.mul_le_mul_right (t^2) l]

theorem parameters {n t b : ℕ} (ht : 64 ≤ t) (small : t^2 ≤ n) (hb : 2*b ≤ t)
    (lo : n^2 ≤ 2^t) (hi : 2^t ≤ 2*n^2) (low : t ≤ 2^b) (high : 2^b ≤ 2*t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2^(t-b) ∧
      (t-b+b+b)*n+cost (t-b) b b q (2^b) (t-2*b) ≤ n^2 ∧
      t*n^2 ≤ q*2^b*(t-2*b)+(26+2*b)*n^2 := by
  let p := 2^b
  let s := n^2
  let q := (s*(t-24))/(p*t)
  have tp : 0 < t := by omega
  have pp : 0 < p := by unfold p; exact Nat.pow_pos (by decide)
  have sp : 0 < s := Nat.pow_pos (by nlinarith)
  have tn : t ≤ n := by nlinarith
  have ts : t^2 ≤ s := Nat.pow_le_pow_left tn 2
  have pt : p*t ≤ 2*s := by
    have e : p ≤ 2*t := high
    nlinarith only [Nat.mul_le_mul_right t e,ts]
  have et : t-24+24 = t := by omega
  have eq : s*(t-24)+24*s = t*s := by
    rw [mul_comm 24,← mul_add,et,mul_comm]
  have qlo : q*p*t+24*s ≤ t*s := by
    rw [mul_assoc,← eq]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have qhi : t*s ≤ q*p*t+26*s := by
    have md := Nat.mod_add_div (s*(t-24)) (p*t)
    have rem := Nat.mod_lt (s*(t-24)) (Nat.mul_pos pp tp)
    change _ % _ + p*t*q = _ at md
    nlinarith only [eq,pt,md,rem]
  have qs : q*p ≤ s := Nat.le_of_mul_le_mul_right (by rw [mul_comm s]; omega) tp
  have qt : q*t ≤ s := (Nat.mul_le_mul_left q low).trans qs
  have back : t-b+b = t := by omega
  have highCost : 2^(t-b)*t ≤ 2*s := by
    apply (Nat.mul_le_mul_left (2^(t-b)) low).trans
    rw [← pow_add,back]
    exact hi
  have wordCost : (p+1)*2^(t-2*b)*t ≤ 4*s := by
    have base : 2^(t-2*b)*p*p = 2^t := by
      unfold p
      rw [← pow_add,← pow_add,show t-2*b+b+b = t by omega]
    calc
      _ ≤ (2*p)*2^(t-2*b)*p := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by omega)) low
      _ = 2*(2^(t-2*b)*p*p) := by ring
      _ ≤ _ := by rw [base]; unfold s; omega
  have mapCost : (t-b+b+b)*n*t ≤ 2*s := by
    have e : t-b+b+b ≤ 2*t := by omega
    unfold s
    nlinarith only [Nat.mul_le_mul_right t (Nat.mul_le_mul_right n e),
      Nat.mul_le_mul_right n small]
  refine ⟨q,?_,?_,?_,?_⟩
  · by_contra! e
    have z : q = 0 := Nat.eq_zero_of_le_zero e
    rw [z,zero_mul,zero_mul] at qhi
    nlinarith only [qhi,Nat.mul_le_mul_right s ht,sp]
  · apply Nat.le_of_mul_le_mul_right _ pp
    unfold p
    rw [← pow_add,back]
    exact qs.trans lo
  · apply Nat.le_of_mul_le_mul_right _ tp
    change ((t-b+b+b)*n+cost (t-b) b b q p (t-2*b))*t ≤ s*t
    unfold cost
    have pt' : 2^b*t ≤ 2*s := pt
    nlinarith only [qlo,qt,mapCost,highCost,pt',wordCost,sp]
  · change t*s ≤ q*p*(t-2*b)+(26+2*b)*s
    have e : q*p*(t-2*b)+q*p*(2*b) = q*p*t := by
      rw [← mul_add,Nat.sub_add_cancel hb]
    nlinarith only [e,qhi,Nat.mul_le_mul_right (2*b) qs]

end Research.SquareCap

#print axioms Research.SquareCap.growth
#print axioms Research.SquareCap.rounded
#print axioms Research.SquareCap.scales
#print axioms Research.SquareCap.parameters
