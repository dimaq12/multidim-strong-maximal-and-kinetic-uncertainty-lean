import Mathlib

/-!
# Lattice points in a hyperbolic region

For `m ≥ 1` and `L ≥ 1` put `D = L^m` and `M = D^m`.  The number of `r ∈ {1, …, D}^(m+1)` with
`∏ rᵢ ≤ M` is at least `(M/2) (log L)^m`.
-/

open Finset

namespace StrongMaximalAndKinetic

/-- The points `r ∈ {1, …, D}^n` with `∏ rᵢ ≤ M`. -/
def hyperbolic (n D M : ℕ) : Finset (Fin n → ℕ) :=
  {r ∈ Fintype.piFinset fun _ : Fin n => Icc 1 D | ∏ i, r i ≤ M}

theorem mem_hyperbolic {n D M : ℕ} {r : Fin n → ℕ} :
    r ∈ hyperbolic n D M ↔ (∀ i, 1 ≤ r i ∧ r i ≤ D) ∧ ∏ i, r i ≤ M := by
  simp [hyperbolic, Fintype.mem_piFinset]

theorem log_le_sum_inv {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    Real.log ((K + j : ℕ) / K : ℝ) ≤ ∑ s ∈ Ico K (K + j), (1 / s : ℝ) := by
  induction j with
  | zero => simp [show (K : ℝ) ≠ 0 by positivity]
  | succ j ih =>
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [← add_assoc, sum_Ico_succ_top (by omega)]
    have hpos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
    have h1 : ((K + j + 1 : ℕ) / K : ℝ) = ((K + j : ℕ) / K : ℝ) * (1 + 1 / ((K + j : ℕ) : ℝ)) := by
      push_cast at hpos ⊢; field_simp
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((K + j : ℕ) : ℝ) by positivity)
    linarith

/-- **The lattice point count.** -/
theorem card_hyperbolic {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ((L ^ m) ^ m : ℝ) / 2 * Real.log L ^ m ≤ (hyperbolic (m + 1) (L ^ m) ((L ^ m) ^ m)).card := by
  set D := L ^ m with hD
  set M := D ^ m with hM
  set K := L ^ (m - 1) with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ hL
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ hL
  have hKL : K * L = D := by rw [hK, hD, ← pow_succ]; congr 1; omega
  have hKD : K ^ m * D = M := by rw [hM, ← hKL, mul_pow, ← hD, hKL]
  set B : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => Icc K D with hB
  have hBm : ∀ s ∈ B, ∀ i, K ≤ s i ∧ s i ≤ D := fun s hs i => by
    simpa using Fintype.mem_piFinset.1 hs i
  have hlow : ∀ s ∈ B, K ^ m ≤ ∏ i, s i := fun s hs => by
    calc K ^ m = ∏ _i : Fin m, K := by simp
      _ ≤ _ := prod_le_prod fun i _ => (hBm s hs i).1
  have hup : ∀ s ∈ B, ∏ i, s i ≤ M := fun s hs => by
    calc ∏ i, s i ≤ ∏ _i : Fin m, D := prod_le_prod fun i _ => (hBm s hs i).2
      _ = M := by simp [hM]
  have hpos : ∀ s ∈ B, 0 < ∏ i, s i := fun s hs =>
    prod_pos fun i _ => hK1.trans (hBm s hs i).1
  have hcard : ∑ s ∈ B, M / ∏ i, s i ≤ (hyperbolic (m + 1) D M).card := by
    have h1 : ∑ s ∈ B, M / ∏ i, s i = (B.sigma fun s => Icc 1 (M / ∏ i, s i)).card := by
      rw [card_sigma]; simp
    rw [h1]
    refine card_le_card_of_injOn (fun q => Fin.cons q.2 q.1) ?_ ?_
    · rintro ⟨s, t⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc] at hq
      obtain ⟨hs, ht1, ht2⟩ := hq
      have htD : t ≤ D := by
        refine ht2.trans (Nat.div_le_of_le_mul ?_)
        rw [← hKD]
        exact Nat.mul_le_mul_right _ (hlow s hs)
      refine mem_coe.2 (mem_hyperbolic.2 ⟨fun i => ?_, ?_⟩)
      · refine Fin.cases ⟨ht1, htD⟩ (fun j => ?_) i
        exact ⟨hK1.trans (hBm s hs j).1, (hBm s hs j).2⟩
      · rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (Nat.mul_le_mul_right _ ht2).trans (Nat.div_mul_le_self _ _)
    · rintro ⟨s, t⟩ _ ⟨s', t'⟩ _ h
      have h' := Fin.cons_injective2 h
      obtain ⟨h1, h2⟩ := h'
      cases h1; cases h2; rfl
  have hhalf : ∀ s ∈ B, (M : ℝ) / 2 * ∏ i, (1 / s i : ℝ) ≤ ((M / ∏ i, s i : ℕ) : ℝ) := fun s hs => by
    have hP := hpos s hs
    have h1 : 1 ≤ M / ∏ i, s i := (Nat.one_le_div_iff hP).2 (hup s hs)
    have h2 : M < (M / ∏ i, s i + 1) * ∏ i, s i := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ M hP
    have h3 : M ≤ 2 * (M / ∏ i, s i) * ∏ i, s i :=
      h2.le.trans (Nat.mul_le_mul_right _ (by omega))
    have h4 : (M : ℝ) ≤ 2 * ((M / ∏ i, s i : ℕ) : ℝ) * ((∏ i, s i : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : ∏ i, (1 / s i : ℝ) = 1 / ((∏ i, s i : ℕ) : ℝ) := by
      push_cast; rw [prod_div_distrib]; simp
    have hP' : (0 : ℝ) < ((∏ i, s i : ℕ) : ℝ) := by exact_mod_cast hP
    rw [h5, mul_one_div, div_le_iff₀ hP']
    linarith
  have hlog : Real.log L ≤ ∑ s ∈ Icc K D, (1 / s : ℝ) := by
    have h1 := log_le_sum_inv hK1 (D - K)
    have hKD' : K ≤ D := by rw [← hKL]; exact Nat.le_mul_of_pos_right _ hL
    rw [Nat.add_sub_cancel' hKD'] at h1
    have h2 : ((D : ℕ) / K : ℝ) = L := by
      have : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      rw [← hKL]; push_cast; field_simp
    rw [h2] at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun _ _ _ => by positivity)
  calc ((L ^ m) ^ m : ℝ) / 2 * Real.log L ^ m = (M : ℝ) / 2 * Real.log L ^ m := by
        rw [hM, hD]; push_cast; rfl
    _ ≤ (M : ℝ) / 2 * (∑ s ∈ Icc K D, (1 / s : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hL)) hlog m)
          (by positivity)
    _ = ∑ s ∈ B, (M : ℝ) / 2 * ∏ i, (1 / s i : ℝ) := by
        rw [← mul_sum, hB, ← prod_univ_sum (fun _ : Fin m => Icc K D) (fun _ j => (1 / j : ℝ))]
        simp
    _ ≤ ∑ s ∈ B, ((M / ∏ i, s i : ℕ) : ℝ) := sum_le_sum hhalf
    _ ≤ _ := by exact_mod_cast hcard

end StrongMaximalAndKinetic
