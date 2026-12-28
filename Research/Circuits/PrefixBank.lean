import Research.Circuits.PrefixLoad
import Research.Circuits.SquareCap
import Mathlib.Data.Fin.Tuple.Basic

namespace Research.PrefixBank
open Research.LookupBank Research.HashLoad Research.B2 Research.ParitySplit Finset
open scoped Classical
variable {n a b c q p l s : ℕ}

abbrev Slots (a b c : ℕ) := Bits (a+b) × Bits c

theorem bank (hq : 0 < q) (hp : 0 < p) (qa : q ≤ 2^a) (pb : p ≤ 2^b) (lc : l ≤ 2^c)
    (cap : (a+b+c)*n + cost a b c q p l ≤ s) :
    ∃ (Z : Finset (Slots a b c)) (x : Seed n (a+b) c → (Slots a b c → Bool) → Table n),
      Z.card = q*p*l ∧ (∀ u d, MCSP (x u d) s) ∧
      ∀ u d y, hash u y ∈ Z → x u d y = d (hash u y) := by
  obtain ⟨hi⟩ := encode qa
  obtain ⟨mi⟩ := encode pb
  obtain ⟨lo⟩ := encode lc
  let lab := fun v : Fin q × Fin p × Fin l => (Fin.append (hi v.1) (mi v.2.1),lo v.2.2)
  have inj : Function.Injective lab := by
    rintro ⟨j,i,z⟩ ⟨k,h,t⟩ eq
    have e := congrArg Prod.fst eq
    have left : j = k := hi.injective (funext fun r => by
      simpa [lab] using congrFun e (Fin.castAdd b r))
    have right : i = h := mi.injective (funext fun r => by
      simpa [lab] using congrFun e (Fin.natAdd a r))
    have last : z = t := lo.injective (congrArg Prod.snd eq)
    simp [left,right,last]
  let H := fun (u : Seed n (a+b) c) (i : Fin a) => dot (u.1 (Fin.castAdd b i))
  let M := fun (u : Seed n (a+b) c) (i : Fin b) => dot (u.1 (Fin.natAdd a i))
  let L := fun (u : Seed n (a+b) c) (i : Fin c) => dot (u.2 i)
  let data := fun (d : Slots a b c → Bool) (j : Fin q) (i : Fin p) (z : Fin l) => d (lab (j,i,z))
  refine ⟨univ.image lab, fun u d => packed (H u) (M u) (L u) hi mi lo (data d),?_,?_,?_⟩
  · simp [card_image_of_injective _ inj,mul_assoc]
  · intro u d
    have high := (start n).bulk (H u) n (by
      intro i B k sub h
      exact parity h _ (fun j x => x j) (fun j => sub ⟨j,rfl⟩))
    have mid := high.bulk (M u) n (by
      intro i B k sub h
      exact parity h _ (fun j x => x j) (fun j => sub (Or.inr ⟨j,rfl⟩)))
    have all := mid.bulk (L u) n (by
      intro i B k sub h
      exact parity h _ (fun j x => x j) (fun j => sub (Or.inr (Or.inr ⟨j,rfl⟩))))
    obtain ⟨g,e,le⟩ := physical (H u) (M u) (L u) hi mi lo all
      (fun i => Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))) (fun i => Or.inr (Or.inl ⟨i,rfl⟩))
      (fun i => Or.inl ⟨i,rfl⟩) hq hp (data d)
    simp only [Fintype.card_fin,add_mul,zero_add] at le cap
    exact ⟨g,e,le.trans cap⟩
  · intro u d y mem
    obtain ⟨⟨j,i,z⟩,_,e⟩ := mem_image.mp mem
    have eq := congrArg Prod.fst e.symm
    have eh : (fun r => H u r y) = hi j := by
      funext r
      simpa [H,HashLoad.hash,lab] using congrFun eq (Fin.castAdd b r)
    have em : (fun r => M u r y) = mi i := by
      funext r
      simpa [M,HashLoad.hash,lab] using congrFun eq (Fin.natAdd a r)
    have el : (fun r => L u r y) = lo z := congrArg Prod.snd e.symm
    exact (readBit (H u) (M u) (L u) hi mi lo hi.injective mi.injective lo.injective
      (data d) y j i z eh em el).trans (congrArg d e)

theorem active (B : Finset (Bits n)) (pos : 0 < B.card) (Z : Finset (Bits a × Bits c)) :
    Fintype.card (Seed n a c) * (Z.card*B.card) ≤
      (∑ u : Seed n a c, (Z ∩ B.image (hash u)).card)*B.card +
      Fintype.card (Seed n a c)*(2^a*2^c)^2 := by
  have each (u : Seed n a c) :
      Z.card + (B.image (hash u)).card ≤ (Z ∩ B.image (hash u)).card + 2^a*2^c := by
    have h := card_union_add_card_inter Z (B.image (hash u))
    have l := card_le_univ (Z ∪ B.image (hash u))
    simp [Bits] at l
    omega
  have h := sum_le_sum (s := univ) fun u _ => each u
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at h
  have m := PrefixLoad.many (a := a) (c := c) B pos
  dsimp only at m
  nlinarith only [Nat.mul_le_mul_right B.card h,m]

end Research.PrefixBank
#print axioms Research.PrefixBank.bank
#print axioms Research.PrefixBank.active
