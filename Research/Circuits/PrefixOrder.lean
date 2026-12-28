import Research.Circuits.PrefixCharge

namespace Research.PrefixOrder
open Research.DensityStep Research.DensityPieces Research.PrefixCharge Finset
open scoped Classical
variable {V Q U : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q]
  [Fintype U] [Nonempty U] {L M m : ℕ}

theorem chain (A : Finset (Word V)) (P : ℕ → Finset V) (inc : Monotone P)
    (x : Word Q → Word V) (ok : ∀ i, x i ∈ A) (R : ℕ → Finset Q)
    (T : Finset ℕ) (space : ∀ i ∈ T, ∀ j ∈ T, i < j → i+m ≤ j)
    (weak : ∀ i ∈ T, Small A (P i) L)
    (read : ∀ t ∈ T, ∀ i j, (∀ v ∈ P (t+m) \ P t, x i v = x j v) →
      ∀ a ∈ R t, i a = j a)
    (D : Finset V) (prior : ∀ i ∈ T, D ⊆ P i) :
    gain (Fintype.card (Word Q)) (∑ t ∈ T, (R t).card) * 1 ≤
      gain (Fintype.card (Word Q)) (T.card*L) * volume A x D := by
  have pos (B) : 1 ≤ volume A x B := by
    rw [show (1:ℚ) = ∏ _ : Word Q, (1:ℚ) by simp]
    apply prod_le_prod₀ (by simp)
    intro i _
    exact_mod_cast (show 1 ≤ (slice A B (x i)).card from
      card_pos.mpr ⟨x i,mem.mpr ⟨ok i,fun _ _ => rfl⟩⟩)
  induction T using Finset.strongInductionOn generalizing D with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · let t := T.min' ne
      have ht : t ∈ T := min'_mem _ _
      have early (j) (hj : j ∈ T.erase t) : P (t+m) ⊆ P j :=
        inc (space t ht j (mem_erase.mp hj).2
          (lt_of_le_of_ne (min'_le T j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm))
      have tail := ih _ (erase_ssubset ht)
        (fun i hi j hj => space i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
        (fun i hi => weak i (mem_of_mem_erase hi))
        (fun i hi => read i (mem_of_mem_erase hi)) _ early
      have first := window A (P t) (P (t+m) \ P t) (disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h)) x ok (R t) (read t ht) L (weak t ht)
      rw [union_sdiff_of_subset (inc (Nat.le_add_right _ _))] at first
      have mono : volume A x (P t) ≤ volume A x D := by
        apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro i _
        exact Nat.cast_le.mpr (card_le_card (fun y hy => mem.mpr
          ⟨(mem.mp hy).1,fun v hv => (mem.mp hy).2 v (prior t ht hv)⟩))
      have start := first.trans (mul_le_mul_of_nonneg_left mono (by unfold gain; positivity))
      rw [← add_sum_erase _ _ ht]
      apply combine (le_trans zero_le_one (pos D)) start tail
      rw [← card_erase_add_one ht]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simpa [gain] using pos D

theorem total (A : Finset (Word V)) (P : ℕ → Finset V) (inc : Monotone P)
    (x : Word Q → Word V) (ok : ∀ i, x i ∈ A) (R : ℕ → Finset Q)
    (T : Finset ℕ) (cap : A.card ≤ 2^M)
    (space : ∀ i ∈ T, ∀ j ∈ T, i < j → i+m ≤ j)
    (weak : ∀ i ∈ T, Small A (P i) L)
    (read : ∀ t ∈ T, ∀ i j, (∀ v ∈ P (t+m) \ P t, x i v = x j v) →
      ∀ a ∈ R t, i a = j a) :
    ∑ t ∈ T, (R t).card ≤ T.card*L+M := by
  have h := chain A P inc x ok R T space weak read ∅ (by simp)
  have start : volume A x ∅ = (A.card : ℚ)^Fintype.card (Word Q) := by simp [volume,slice]
  rw [start,mul_one] at h
  have ub : (A.card : ℚ) ≤ 2^M := by exact_mod_cast cap
  have b := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ub _) (by unfold gain; positivity))
  unfold gain at b
  rw [← mul_pow,← pow_add,← pow_mul,← pow_mul] at b
  exact Nat.le_of_mul_le_mul_right ((pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp b)
    Fintype.card_pos

theorem exceptional (A : Finset (Word V)) (P : ℕ → Finset V) (inc : Monotone P)
    (x : U → Word Q → Word V) (ok : ∀ u i, x u i ∈ A) (R : U → ℕ → Finset Q)
    (T : Finset ℕ) (cap : A.card ≤ 2^M) (pm : 0 < m)
    (weak : ∀ i ∈ T, Small A (P i) L)
    (read : ∀ u, ∀ t ∈ T, ∀ i j, (∀ v ∈ P (t+m) \ P t, x u i v = x u j v) →
      ∀ a ∈ R u t, i a = j a)
    (b e factor : ℕ)
    (load : ∀ t ∈ T, Fintype.card U * b ≤
      (∑ u, (R u t).card)*factor + Fintype.card U * e) :
    T.card*b ≤ (T.card*L+m*M)*factor + T.card*e := by
  have agg (u : U) : ∑ t ∈ T, (R u t).card ≤ T.card*L + m*M := by
    have map : (T : Set ℕ).MapsTo (fun i => i%m) (range m) :=
      fun i _ => mem_range.mpr (Nat.mod_lt i pm)
    have part (r : ℕ) :
        ∑ t ∈ T.filter (fun i => i%m = r), (R u t).card ≤
          (T.filter (fun i => i%m = r)).card*L + M := by
      apply total A P inc (x u) (ok u) _ _ cap (m := m) _
        (fun i hi => weak i (mem_filter.mp hi).1) (fun i hi => read u i (mem_filter.mp hi).1)
      intro i hi j hj lt
      have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have a := Nat.mod_add_div i m
      have b := Nat.mod_add_div j m
      have g : i/m < j/m := by
        by_contra! no
        have := Nat.mul_le_mul_left m no
        omega
      have := Nat.mul_le_mul_left m g
      rw [Nat.mul_succ] at this
      omega
    have h := sum_le_sum (s := range m) (fun r _ => part r)
    rw [sum_fiberwise_of_maps_to map,sum_add_distrib,← sum_mul,← card_eq_sum_card_fiberwise map] at h
    simpa using h
  have g := sum_le_sum (s := univ) (fun u _ => agg u)
  have h := sum_le_sum load
  rw [sum_const,sum_add_distrib,← sum_mul,sum_comm] at h
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at h g
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := U))
  nlinarith only [h,Nat.mul_le_mul_right factor g]

end Research.PrefixOrder
#print axioms Research.PrefixOrder.chain
#print axioms Research.PrefixOrder.total
#print axioms Research.PrefixOrder.exceptional
