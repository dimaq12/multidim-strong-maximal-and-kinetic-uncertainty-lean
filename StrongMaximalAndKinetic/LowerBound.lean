import StrongMaximalAndKinetic.ExtremalWeight

/-!
# The lower bound for the strong maximal operator

For `n ≥ 2` and `1 < p < ∞` there are weights with arbitrarily large rectangular `A_p` characteristic for
which the norm of the strong maximal operator on `L^p(w)` is at least
`c [w]^{1/(p-1)} (log [w])^{(n-1)/p}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace StrongMaximalAndKinetic

/-- The estimates for one weight, in terms of an integer `L ≥ 1` and `θ ≤ 2^{-(n+1)} L^{-(n-1)^2}`, where
`n = m + 1`. -/
theorem weight_estimates {m L : ℕ} {p θ : ℝ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hp : 1 < p) (h0 : 0 < θ)
    (hθ : θ * 2 ^ (m + 2) * ((L ^ m) ^ m : ℕ) ≤ 1) :
    ENNReal.ofReal ((4 : ℝ) ^ (-p) * θ ^ (-(p - 1)))
        ≤ strongAp p (extremalWeight (n := m + 1) p θ (L ^ m)) ∧
      strongAp p (extremalWeight (n := m + 1) p θ (L ^ m))
        ≤ ENNReal.ofReal (((8 : ℝ) ^ (m + 1)) ^ p * 2 ^ (m + 1) * θ ^ (-(p - 1))) ∧
      ENNReal.ofReal ((((L ^ m) ^ m : ℝ) / 2 * Real.log L ^ m *
          (((2 : ℝ) ^ (m + 1)) ^ (-p) * (2 * θ) ^ (-(p - 1)))) ^ (1 / p))
        ≤ strongMaximalNorm p (extremalWeight (n := m + 1) p θ (L ^ m)) := by
  have hD1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ hL
  have hM1 : (1 : ℝ) ≤ ((L ^ m) ^ m : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ hD1
  have h4 : (4 : ℝ) ≤ 2 ^ (m + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : θ < 1 := by
    have h5 : θ * 4 ≤ θ * 2 ^ (m + 2) := by gcongr
    have h6 : θ * 2 ^ (m + 2) * 1 ≤ θ * 2 ^ (m + 2) * ((L ^ m) ^ m : ℕ) := by gcongr
    linarith
  have hD : θ * (1 + (L ^ m : ℕ) : ℝ) ^ (m + 1 - 1) ≤ 1 / 3 := by
    have h5 : (1 + (L ^ m : ℕ) : ℝ) ^ m ≤ 2 ^ m * ((L ^ m) ^ m : ℕ) := by
      have : (1 : ℝ) ≤ (L ^ m : ℕ) := by exact_mod_cast hD1
      calc (1 + (L ^ m : ℕ) : ℝ) ^ m ≤ (2 * (L ^ m : ℕ)) ^ m := by gcongr; linarith
        _ = _ := by rw [mul_pow]; push_cast; ring
    rw [Nat.add_sub_cancel]
    calc _ ≤ θ * (2 ^ m * ((L ^ m) ^ m : ℕ)) := by gcongr
      _ = θ * 2 ^ (m + 2) * ((L ^ m) ^ m : ℕ) / 4 := by rw [pow_add]; ring
      _ ≤ 1 / 4 := by gcongr
      _ ≤ 1 / 3 := by norm_num
  have hM : θ * 2 ^ (m + 1) * ((L ^ m) ^ m : ℕ) ≤ 1 / 2 := by
    rw [pow_succ] at hθ
    linarith
  refine ⟨le_strongAp_extremalWeight hp h0 h1 (by omega) hD1 hD,
    strongAp_extremalWeight_le hp h0 h1 hD, le_trans ?_ (le_strongMaximalNorm (by omega) hp h0 h1 hM)⟩
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ?_ ?_ (by positivity))
  · have := Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL)
    positivity
  · have := card_hyperbolic hm hL
    gcongr

/-- **The lower bound in terms of the size of the characteristic.** -/
theorem exists_weight {m : ℕ} {p : ℝ} (hm : 1 ≤ m) (hp : 1 < p) :
    ∃ c C A₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ w : (Fin (m + 1) → ℝ) → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧
        ENNReal.ofReal A ≤ strongAp p w ∧ strongAp p w ≤ ENNReal.ofReal (C * A) ∧
        ENNReal.ofReal (c * (A ^ (1 / (p - 1)) * Real.log A ^ ((m : ℝ) / p))) ≤ strongMaximalNorm p w := by
  have hq : 0 < p - 1 := sub_pos.2 hp
  have hp0 : 0 < p := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₁ : ℝ := 1 / (4 * (m * m) * (p - 1)) with hc₁
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc₁0 : 0 < c₁ := by positivity
  set c₂ : ℝ := (1 / 2) ^ (m * m) * (1 / 2) ^ (m + 2) / 2 * c₁ ^ m *
    (((2 : ℝ) ^ (m + 1)) ^ (-p) * 2 ^ (-(p - 1))) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set K : ℝ := (p - 1) * (2 * (m + 2) + 4 * (m * m)) * Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := ((8 : ℝ) ^ (m + 1)) ^ p * 2 ^ (m + 1) * 4 ^ p with hC
  have hC1 : 1 ≤ C := by
    have a1 : (1 : ℝ) ≤ ((8 : ℝ) ^ (m + 1)) ^ p :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) hp0.le
    have a2 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) hp0.le
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
  refine ⟨c₂ ^ (1 / p), C, Real.exp K, by positivity, hC1, Real.one_lt_exp_iff.2 hK0, fun A hA => ?_⟩
  have hA1 : 1 < A := (Real.one_lt_exp_iff.2 hK0).trans_le hA
  have hA0 : 0 < A := by linarith
  have hlA : K ≤ Real.log A := (Real.le_log_iff_exp_le hA0).2 hA
  have hlA0 : 0 < Real.log A := hK0.trans_le hlA
  -- the parameter `θ`
  set B : ℝ := 4 ^ p * A with hB
  have hB0 : 0 < B := by positivity
  have hBA : A ≤ B := le_mul_of_one_le_left hA0.le (Real.one_le_rpow (by norm_num) hp0.le)
  set θ : ℝ := B ^ (-(1 / (p - 1))) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθq : θ ^ (-(p - 1)) = B := by
    rw [hθ, ← Real.rpow_mul hB0.le, show -(1 / (p - 1)) * -(p - 1) = 1 by field_simp, Real.rpow_one]
  -- the parameter `L`
  set T : ℝ := (1 / 2) ^ (m + 2) * θ⁻¹ with hT
  have hT0 : 0 < T := by positivity
  have hlT : Real.log A / (2 * (p - 1)) ≤ Real.log T := by
    have e : Real.log T = 1 / (p - 1) * Real.log B - (m + 2) * Real.log 2 := by
      rw [hT, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, hθ,
        Real.log_rpow hB0, one_div, Real.log_inv]
      push_cast; ring
    have h1 : Real.log A ≤ Real.log B := Real.log_le_log hA0 hBA
    have h2 : 1 / (p - 1) * Real.log A ≤ 1 / (p - 1) * Real.log B := by gcongr
    have h3 : (m + 2) * Real.log 2 ≤ Real.log A / (2 * (p - 1)) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ hlA
      rw [hK]
      have : 0 ≤ (p - 1) * (4 * ((m : ℝ) * m)) * Real.log 2 := by positivity
      nlinarith
    have h4 : 1 / (p - 1) * Real.log A = 2 * (Real.log A / (2 * (p - 1))) := by field_simp
    rw [e]; linarith
  have hlT0 : 0 < Real.log T := lt_of_lt_of_le (by positivity) hlT
  have hT1 : 1 ≤ T := ((Real.log_pos_iff hT0.le).1 hlT0).le
  set y : ℝ := T ^ (1 / ((m : ℝ) * m)) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hT1 (by positivity)
  have hyT : y ^ (m * m) = T := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  set L : ℕ := ⌊y⌋₊ with hL
  have hL1 : 1 ≤ L := (Nat.one_le_floor_iff _).2 hy1
  have hLy : (L : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyL : y / 2 ≤ L := by
    have h1 := Nat.lt_floor_add_one y
    rw [← hL] at h1
    have h2 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hLT : (((L ^ m) ^ m : ℕ) : ℝ) ≤ T := by
    rw [← hyT, ← pow_mul]; push_cast
    gcongr
  have hTL : (1 / 2) ^ (m * m) * T ≤ (((L : ℝ) ^ m) ^ m) := by
    rw [← hyT, ← pow_mul, ← mul_pow]
    gcongr
    linarith
  have hlL : c₁ * Real.log A ≤ Real.log L := by
    have h1 : Real.log (y / 2) ≤ Real.log L := Real.log_le_log (by positivity) hyL
    rw [Real.log_div (by positivity) (by norm_num), hy, Real.log_rpow hT0] at h1
    have h2 : 1 / ((m : ℝ) * m) * (Real.log A / (2 * (p - 1))) ≤ 1 / ((m : ℝ) * m) * Real.log T := by
      gcongr
    have h3 : 1 / ((m : ℝ) * m) * (Real.log A / (2 * (p - 1))) = 2 * (c₁ * Real.log A) := by
      rw [hc₁]; field_simp; norm_num
    have h4 : Real.log 2 ≤ c₁ * Real.log A := by
      rw [hc₁, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hlA
      rw [hK]
      have : 0 ≤ (p - 1) * (2 * ((m : ℝ) + 2)) * Real.log 2 := by positivity
      nlinarith
    linarith
  have hcond : θ * 2 ^ (m + 2) * ((L ^ m) ^ m : ℕ) ≤ 1 := by
    calc _ ≤ θ * 2 ^ (m + 2) * T := by gcongr
      _ = 1 := by
          rw [hT, one_div, inv_pow]; field_simp
  obtain ⟨h1, h2, h3⟩ := weight_estimates hm hL1 hp hθ0 hcond
  have hθ1 : θ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (hA1.trans_le hBA) ?_
    have : 0 < 1 / (p - 1) := by positivity
    linarith
  refine ⟨extremalWeight p θ (L ^ m), measurable_extremalWeight p θ _,
    fun x => extremalWeight_pos hθ0 hθ1 _ x, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h1
    rw [hθq, hB, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    simp
  · refine h2.trans (le_of_eq ?_)
    rw [hθq, hB, hC]; congr 1; ring
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    have e : c₂ ^ (1 / p) * (A ^ (1 / (p - 1)) * Real.log A ^ ((m : ℝ) / p))
        = (c₂ * (A ^ (p / (p - 1)) * Real.log A ^ m)) ^ (1 / p) := by
      have hq' := hq.ne'
      have a1 : (A ^ (p / (p - 1))) ^ (1 / p) = A ^ (1 / (p - 1)) := by
        rw [← Real.rpow_mul hA0.le]; congr 1; field_simp
      have a2 : (Real.log A ^ m) ^ (1 / p) = Real.log A ^ ((m : ℝ) / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlA0.le, mul_one_div]
      rw [← a1, ← a2, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow hc₂0.le (by positivity)]
    rw [e]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have e2 : A ^ (p / (p - 1)) ≤ θ⁻¹ * B := by
      have : θ⁻¹ * B = B ^ (p / (p - 1)) := by
        rw [hθ, ← Real.rpow_neg hB0.le, neg_neg]
        nth_rewrite 2 [← Real.rpow_one B]
        rw [← Real.rpow_add hB0]
        congr 1; field_simp; ring
      rw [this]
      exact Real.rpow_le_rpow hA0.le hBA (by positivity)
    have e3 : (2 * θ) ^ (-(p - 1)) = 2 ^ (-(p - 1)) * B := by
      rw [Real.mul_rpow (by norm_num) hθ0.le, hθq]
    rw [e3]
    calc c₂ * (A ^ (p / (p - 1)) * Real.log A ^ m)
        ≤ c₂ * ((θ⁻¹ * B) * Real.log A ^ m) := by gcongr
      _ = ((1 / 2) ^ (m * m) * T) / 2 * (c₁ * Real.log A) ^ m *
            (((2 : ℝ) ^ (m + 1)) ^ (-p) * (2 ^ (-(p - 1)) * B)) := by
          rw [hc₂, hT, mul_pow]; ring
      _ ≤ _ := by gcongr

/-- **Theorem.**  Let `n ≥ 2` and `1 < p < ∞`.  There are constants `c, C > 0` and `A₀ > 1` such that for
every `A ≥ A₀` there is a weight `w` on `ℝⁿ` with `A ≤ [w] ≤ C A` for the rectangular `A_p` characteristic
and `‖M_s‖_{L^p(w) → L^p(w)} ≥ c [w]^{1/(p-1)} (log [w])^{(n-1)/p}`. -/
theorem strong_maximal_lower_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) :
    ∃ c C A₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ w : (Fin n → ℝ) → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧
        ENNReal.ofReal A ≤ strongAp p w ∧ strongAp p w ≤ ENNReal.ofReal (C * A) ∧
        ENNReal.ofReal (c * ((strongAp p w).toReal ^ (1 / (p - 1)) *
          Real.log (strongAp p w).toReal ^ (((n : ℝ) - 1) / p))) ≤ strongMaximalNorm p w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : 0 < p - 1 := sub_pos.2 hp
  have hp0 : 0 < p := by linarith
  obtain ⟨c, C, A₀, hc, hC, hA₀, h⟩ := exists_weight (m := m) (by omega) hp
  have hC0 : 0 < C := by linarith
  refine ⟨c / (C ^ (1 / (p - 1)) * 2 ^ ((m : ℝ) / p)), C, max A₀ C, by positivity, hC0,
    hA₀.trans_le (le_max_left _ _), fun A hA => ?_⟩
  obtain ⟨w, hw, hw0, h1, h2, h3⟩ := h A ((le_max_left _ _).trans hA)
  have hA1 : 1 < A := hA₀.trans_le ((le_max_left _ _).trans hA)
  have hA0 : 0 < A := by linarith
  refine ⟨w, hw, hw0, h1, h2, le_trans (ENNReal.ofReal_le_ofReal ?_) h3⟩
  set X := (strongAp p w).toReal with hX
  have hfin : strongAp p w ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
  have hAX : A ≤ X := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  have hXA : X ≤ C * A := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have hX1 : 1 < X := hA1.trans_le hAX
  have hlX : Real.log X ≤ 2 * Real.log A := by
    calc Real.log X ≤ Real.log (A * A) := by
          refine Real.log_le_log (by linarith) (hXA.trans ?_)
          gcongr
          exact (le_max_right _ _).trans hA
      _ = _ := by rw [Real.log_mul hA0.ne' hA0.ne']; ring
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  have hlA0 : 0 ≤ Real.log A := Real.log_nonneg hA1.le
  have hmc : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [hmc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * (X ^ (1 / (p - 1)) * Real.log X ^ ((m : ℝ) / p))
      ≤ c * ((C * A) ^ (1 / (p - 1)) * (2 * Real.log A) ^ ((m : ℝ) / p)) := by
        have a1 : X ^ (1 / (p - 1)) ≤ (C * A) ^ (1 / (p - 1)) :=
          Real.rpow_le_rpow (by linarith) hXA (by positivity)
        have a2 : Real.log X ^ ((m : ℝ) / p) ≤ (2 * Real.log A) ^ ((m : ℝ) / p) :=
          Real.rpow_le_rpow hlX0 hlX (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (Real.rpow_nonneg hlX0 _) (by positivity)) hc.le
    _ = _ := by
        rw [Real.mul_rpow hC0.le hA0.le, Real.mul_rpow (by norm_num) hlA0]; ring

/-- **Failure of smaller logarithmic powers.**  For `n ≥ 2`, `1 < p < ∞` and `s < (n-1)/p` there is no
constant `K` such that `‖M_s‖_{L^p(w)} ≤ K [w]^{1/(p-1)} (1 + log [w])^s` for all weights `w` on `ℝⁿ` with
finite characteristic. For `s = 0` this says that the bound with the power `1/(p-1)` alone fails. -/
theorem no_smaller_power {n : ℕ} {p s : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hs : s < ((n : ℝ) - 1) / p) :
    ¬ ∃ K : ℝ, ∀ w : (Fin n → ℝ) → ℝ, Measurable w → (∀ x, 0 < w x) → strongAp p w ≠ ⊤ →
      strongMaximalNorm p w ≤ ENNReal.ofReal (K * ((strongAp p w).toReal ^ (1 / (p - 1)) *
        (1 + Real.log (strongAp p w).toReal) ^ s)) := by
  rintro ⟨K, hK⟩
  have hq : 0 < p - 1 := sub_pos.2 hp
  obtain ⟨c, C, A₀, hc, hC, hA₀, h⟩ := strong_maximal_lower_bound hn hp
  set r := ((n : ℝ) - 1) / p with hr
  have hr0 : 0 < r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < p := by linarith
    rw [hr]; apply div_pos <;> linarith
  -- the consequence for one weight
  have key : ∀ A : ℝ, max A₀ (Real.exp 1) ≤ A → Real.log A ^ (r - max s 0) ≤ |K| * 2 ^ (max s 0) / c := by
    intro A hA
    obtain ⟨w, hw, hw0, h1, h2, h3⟩ := h A ((le_max_left _ _).trans hA)
    have hfin : strongAp p w ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
    have h4 := h3.trans (hK w hw hw0 hfin)
    set X := (strongAp p w).toReal
    have hAe : Real.exp 1 ≤ A := (le_max_right _ _).trans hA
    have hA0 : 0 < A := (Real.exp_pos 1).trans_le hAe
    have hAX : A ≤ X := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
    have hX0 : 0 < X := hA0.trans_le hAX
    have hlA : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hA0).2 hAe
    have hlX : Real.log A ≤ Real.log X := Real.log_le_log hA0 hAX
    have hl0 : 0 < Real.log X := by linarith
    have hXp : 0 < X ^ (1 / (p - 1)) := by positivity
    have hs1 : (1 + Real.log X) ^ s ≤ 2 ^ (max s 0) * Real.log X ^ (max s 0) := by
      calc (1 + Real.log X) ^ s ≤ (1 + Real.log X) ^ (max s 0) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
        _ ≤ (2 * Real.log X) ^ (max s 0) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)
        _ = _ := Real.mul_rpow (by norm_num) hl0.le
    have hpos : 0 < c * (X ^ (1 / (p - 1)) * Real.log X ^ r) := by positivity
    have h5 : c * (X ^ (1 / (p - 1)) * Real.log X ^ r)
        ≤ K * (X ^ (1 / (p - 1)) * (1 + Real.log X) ^ s) := by
      by_contra hcon
      push Not at hcon
      exact absurd h4 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hcon))
    have h6 : c * (X ^ (1 / (p - 1)) * Real.log X ^ r)
        ≤ |K| * (X ^ (1 / (p - 1)) * (2 ^ (max s 0) * Real.log X ^ (max s 0))) := by
      refine h5.trans ?_
      refine mul_le_mul (le_abs_self K) (by gcongr) (by positivity) (abs_nonneg K)
    have h7 : c * Real.log X ^ r ≤ |K| * 2 ^ (max s 0) * Real.log X ^ (max s 0) := by
      refine le_of_mul_le_mul_left ?_ hXp
      linarith
    have h8 : Real.log X ^ r = Real.log X ^ (r - max s 0) * Real.log X ^ (max s 0) := by
      rw [← Real.rpow_add hl0]; congr 1; ring
    rw [h8, ← mul_assoc] at h7
    have h9 := le_of_mul_le_mul_right h7 (by positivity)
    rw [le_div_iff₀ hc, mul_comm]
    refine le_trans ?_ h9
    gcongr
    exact sub_nonneg.2 (max_le hs.le hr0.le)
  have hexp : 0 < r - max s 0 := sub_pos.2 (max_lt hs hr0)
  have hlim : Tendsto (fun A : ℝ => Real.log A ^ (r - max s 0)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp Real.tendsto_log_atTop
  obtain ⟨A, h1, h2⟩ := ((hlim.eventually_gt_atTop (|K| * 2 ^ (max s 0) / c)).and
    (eventually_ge_atTop (max A₀ (Real.exp 1)))).exists
  exact absurd (key A h2) (not_le.2 h1)

end StrongMaximalAndKinetic
