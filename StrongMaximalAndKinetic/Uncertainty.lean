import StrongMaximalAndKinetic.FourierL2

/-!
# Uncertainty inequalities on the line

For `u ∈ L²(ℝ)` we bound `‖u‖` by the norms of `|t - t₀|^β u` and `|2πξ|^α û`, for all `α, β > 0`, with an
explicit constant.  For `α = β = 1` we prove the inequality of Heisenberg, Pauli and Weyl with its optimal
constant for all `u ∈ L²(ℝ)`, by translations.
-/

open MeasureTheory FourierTransform Set Filter
open scoped ENNReal Topology

namespace StrongMaximalAndKinetic

/-- `∫ |t - t₀|^{2β} |u(t)|² dt`. -/
noncomputable def posMoment (β t₀ : ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (|t - t₀| ^ β) ^ (2 : ℝ) * ‖u t‖ₑ ^ (2 : ℝ)

/-- `∫ |2πξ|^{2α} |û(ξ)|² dξ`, the square of the norm of `|D|^α u`. -/
noncomputable def freqMoment (α : ℝ) (u : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (|2 * Real.pi * ξ| ^ α) ^ (2 : ℝ) * ‖fourierL2 u ξ‖ₑ ^ (2 : ℝ)

/-- Chebyshev's inequality: the part of `g` where `|h| ≥ r` is controlled by the moment. -/
theorem lintegral_far_le {g : ℝ → ℝ≥0∞} {h : ℝ → ℝ} (hh : Measurable h) {r β : ℝ} (hr : 0 < r)
    (hβ : 0 < β) :
    (∫⁻ t in {t | r ≤ |h t|}, g t ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (r ^ (-β)) *
        (∫⁻ t, ENNReal.ofReal (|h t| ^ β) ^ (2 : ℝ) * g t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hc : 0 < r ^ (-β) := by positivity
  have hsq : ENNReal.ofReal (r ^ (-β)) = (ENNReal.ofReal (r ^ (-β)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [hsq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine (setLIntegral_mono' (measurableSet_le measurable_const hh.abs) fun t ht => ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul hc.le]
  refine le_mul_of_one_le_left zero_le (ENNReal.one_le_rpow ?_ (by norm_num))
  rw [ENNReal.one_le_ofReal, Real.rpow_neg hr.le, ← div_eq_inv_mul, one_le_div (by positivity)]
  exact Real.rpow_le_rpow hr.le ht hβ.le

/-- **Localisation.**  If `16 r σ ≤ 1`, then `‖u‖ ≤ 2 (r^{-β} ‖|t-t₀|^β u‖ + (2πσ)^{-α} ‖|D|^α u‖)`. -/
theorem localisation {u : ℝ → ℂ} (hu : MemLp u 2 volume) {α β r σ : ℝ} (t₀ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 < r) (hσ : 0 < σ) (hrσ : 16 * (r * σ) ≤ 1) :
    sqNorm volume u ^ (1 / 2 : ℝ) ≤
      2 * (ENNReal.ofReal (r ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ)
        + ENNReal.ofReal ((2 * Real.pi * σ) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ)) := by
  set a := eLpNorm u 2 volume with ha
  rw [← eLpNorm_two_eq hu.aestronglyMeasurable, ← ha]
  have hatop : a ≠ ⊤ := hu.ne
  -- the two parts of `u`
  set I : Set ℝ := {t | r ≤ |t - t₀|} with hI
  have hIm : MeasurableSet I := measurableSet_le measurable_const (measurable_id.sub_const t₀).abs
  set u₂ : ℝ → ℂ := I.indicator u with hu₂
  set u₁ : ℝ → ℂ := Iᶜ.indicator u with hu₁
  have hu₂m : MemLp u₂ 2 volume := hu.indicator hIm.nullMeasurableSet
  have hu₁m : MemLp u₁ 2 volume := hu.indicator hIm.compl.nullMeasurableSet
  have hsum : u - u₁ = u₂ := by
    rw [hu₁, hu₂, sub_eq_iff_eq_add, indicator_self_add_compl]
  have hIc : volume Iᶜ = ENNReal.ofReal (2 * r) := by
    have : Iᶜ = Ioo (t₀ - r) (t₀ + r) := by
      ext t
      simp only [hI, mem_compl_iff, mem_ofPred_eq, not_le, mem_Ioo, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Ioo]; congr 1; ring
  -- the far part in position
  have h2 : eLpNorm (fourierL2 u - fourierL2 u₁) 2 volume
      ≤ ENNReal.ofReal (r ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_fourierL2_sub hu hu₁m, hsum, eLpNorm_two_eq hu₂m.aestronglyMeasurable]
    have : sqNorm volume u₂ = ∫⁻ t in I, ‖u t‖ₑ ^ (2 : ℝ) := by
      rw [sqNorm, ← lintegral_indicator hIm]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ I <;> simp [hu₂, ht]
    rw [this]
    exact lintegral_far_le (measurable_id.sub_const t₀) hr hβ
  -- the integral of the near part
  have h1 : ∫⁻ t, ‖u₁ t‖ₑ ≤ a * ENNReal.ofReal (2 * r) ^ (1 / 2 : ℝ) := by
    have e : ∫⁻ t, ‖u₁ t‖ₑ = ∫⁻ t in Iᶜ, ‖u t‖ₑ * 1 := by
      rw [← lintegral_indicator hIm.compl]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ I <;> simp [hu₁, ht]
    rw [e]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Iᶜ)
      (Real.HolderConjugate.two_two) hu.aestronglyMeasurable.eNorm.restrict
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    refine h.trans ?_
    simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      one_mul, hIc]
    gcongr
    rw [ha, eLpNorm_two_eq hu.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
  have hu₁i : Integrable u₁ volume := by
    refine ⟨hu₁m.aestronglyMeasurable, h1.trans_lt ?_⟩
    exact ENNReal.mul_lt_top hatop.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  -- the near part in frequency
  set K : Set ℝ := {ξ | σ ≤ |ξ|} with hK
  have hKm : MeasurableSet K := measurableSet_le measurable_const measurable_id.abs
  have hKc : volume Kᶜ = ENNReal.ofReal (2 * σ) := by
    have : Kᶜ = Ioo (-σ) σ := by
      ext t
      simp only [hK, mem_compl_iff, mem_ofPred_eq, not_le, mem_Ioo, abs_lt]
    rw [this, Real.volume_Ioo]; congr 1; ring
  have hû := memLp_fourierL2 hu
  have hû₁ := memLp_fourierL2 hu₁m
  have h3 : eLpNorm (Kᶜ.indicator (fourierL2 u₁)) 2 volume ≤ a / 2 := by
    rw [eLpNorm_two_eq (hû₁.indicator hKm.compl.nullMeasurableSet).aestronglyMeasurable]
    have e : sqNorm volume (Kᶜ.indicator (fourierL2 u₁)) = ∫⁻ ξ in Kᶜ, ‖fourierL2 u₁ ξ‖ₑ ^ (2 : ℝ) := by
      rw [sqNorm, ← lintegral_indicator hKm.compl]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ K <;> simp [ht]
    have e2 : ∫⁻ ξ in Kᶜ, ‖fourierL2 u₁ ξ‖ₑ ^ (2 : ℝ)
        ≤ (a * ENNReal.ofReal (2 * r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * ENNReal.ofReal (2 * σ) := by
      calc _ ≤ ∫⁻ _ξ in Kᶜ, (a * ENNReal.ofReal (2 * r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [fourierL2_ae_eq hu₁i hu₁m] with ξ hξ
            rw [hξ]
            refine ENNReal.rpow_le_rpow (le_trans ?_ h1) (by norm_num)
            rw [Real.fourier_eq]
            refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
            rw [Circle.smul_def, eNorm_smul, Circle.eNorm_coe, one_mul]
        _ = _ := by rw [setLIntegral_const, hKc]
    rw [e]
    calc _ ≤ ((a * ENNReal.ofReal (2 * r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * ENNReal.ofReal (2 * σ))
            ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow e2 (by norm_num)
      _ = a * ENNReal.ofReal (4 * (r * σ)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, mul_assoc,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 3; ring
      _ ≤ a * ENNReal.ofReal ((1 / 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr
          norm_num
          linarith
      _ = a / 2 := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num),
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, one_div,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]
  -- the far part in frequency
  have h4 : eLpNorm (K.indicator (fourierL2 u)) 2 volume
      ≤ ENNReal.ofReal ((2 * Real.pi * σ) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq (hû.indicator hKm.nullMeasurableSet).aestronglyMeasurable]
    have e : sqNorm volume (K.indicator (fourierL2 u))
        = ∫⁻ ξ in {ξ | 2 * Real.pi * σ ≤ |2 * Real.pi * ξ|}, ‖fourierL2 u ξ‖ₑ ^ (2 : ℝ) := by
      have hKe : {ξ : ℝ | 2 * Real.pi * σ ≤ |2 * Real.pi * ξ|} = K := by
        ext ξ
        have hπ : 0 < 2 * Real.pi := by positivity
        simp only [hK, mem_ofPred_eq, abs_mul (2 * Real.pi), abs_of_pos hπ]
        exact mul_le_mul_iff_right₀ hπ
      rw [hKe, sqNorm, ← lintegral_indicator hKm]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ K <;> simp [ht]
    rw [e]
    exact lintegral_far_le (measurable_const.mul measurable_id) (by positivity) hα
  -- conclusion
  have h5 : a ≤ a / 2 + (ENNReal.ofReal (r ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ)
      + ENNReal.ofReal ((2 * Real.pi * σ) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ)) := by
    have e : fourierL2 u = K.indicator (fourierL2 u) + (Kᶜ.indicator (fourierL2 u - fourierL2 u₁)
        + Kᶜ.indicator (fourierL2 u₁)) := by
      rw [← indicator_add', sub_add_cancel, indicator_self_add_compl]
    have b1 : eLpNorm (Kᶜ.indicator (fourierL2 u - fourierL2 u₁)) 2 volume
        ≤ eLpNorm (fourierL2 u - fourierL2 u₁) 2 volume := eLpNorm_indicator_le _ hKm.compl.nullMeasurableSet
    calc a = eLpNorm (fourierL2 u) 2 volume := (eLpNorm_fourierL2 hu).symm
      _ ≤ eLpNorm (K.indicator (fourierL2 u)) 2 volume +
          (eLpNorm (Kᶜ.indicator (fourierL2 u - fourierL2 u₁)) 2 volume
            + eLpNorm (Kᶜ.indicator (fourierL2 u₁)) 2 volume) := by
          conv_lhs => rw [e]
          exact (eLpNorm_add_le (by norm_num)).trans (by gcongr; exact eLpNorm_add_le (by norm_num))
      _ ≤ ENNReal.ofReal ((2 * Real.pi * σ) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ) +
          (ENNReal.ofReal (r ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ) + a / 2) :=
          add_le_add h4 (add_le_add (b1.trans h2) h3)
      _ = _ := by ring
  have hhalf : a / 2 ≠ ⊤ := ENNReal.div_ne_top hatop two_ne_zero
  have h6 : a / 2 ≤ ENNReal.ofReal (r ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ)
      + ENNReal.ofReal ((2 * Real.pi * σ) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ) := by
    refine (ENNReal.add_le_add_iff_left hhalf).1 ?_
    rwa [ENNReal.add_halves]
  calc a = 2 * (a / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := by gcongr

/-- The constant `(8/π)^{s/2}`. -/
noncomputable def kap (s : ℝ) : ℝ := (8 / Real.pi) ^ (s / 2)

theorem kap_pos (s : ℝ) : 0 < kap s := by unfold kap; positivity

/-- **The additive inequality with a parameter**, for all exponents `α, β > 0` and all `u ∈ L²(ℝ)`:
`b^{αβ/(α+β)} ‖u‖ ≤ 2 ((8/π)^{β/2} b^β ‖|t-t₀|^β u‖ + (8/π)^{α/2} ‖|D|^α u‖)`. -/
theorem uncertainty_additive {u : ℝ → ℂ} (hu : MemLp u 2 volume) {α β b : ℝ} (t₀ : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hb : 0 ≤ b) :
    ENNReal.ofReal (b ^ (α * β / (α + β))) * sqNorm volume u ^ (1 / 2 : ℝ) ≤
      2 * (ENNReal.ofReal (kap β) * (ENNReal.ofReal (b ^ β) * posMoment β t₀ u ^ (1 / 2 : ℝ))
        + ENNReal.ofReal (kap α) * freqMoment α u ^ (1 / 2 : ℝ)) := by
  have hαβ : 0 < α + β := by positivity
  rcases hb.eq_or_lt with rfl | hb
  · rw [Real.zero_rpow (by positivity)]; simp
  have hπ := Real.pi_pos
  set s : ℝ := b ^ (β / (α + β)) with hs
  have hs0 : 0 < s := by positivity
  set κ : ℝ := (8 / Real.pi) ^ (-(1 / 2) : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : κ * κ = Real.pi / 8 := by
    rw [hκ, ← Real.rpow_add (by positivity)]
    norm_num [Real.rpow_neg_one]
  have hκk : ∀ q : ℝ, κ ^ (-q) = kap q := fun q => by
    rw [hκ, ← Real.rpow_mul (by positivity), kap]; congr 1; ring
  have h := localisation hu (r := κ / s) (σ := κ * s / (2 * Real.pi)) t₀ hα hβ (by positivity)
    (by positivity) (by
      have : 16 * (κ / s * (κ * s / (2 * Real.pi))) = 16 * (κ * κ) / (2 * Real.pi) := by field_simp
      rw [this, hκ2]
      apply le_of_eq; field_simp; norm_num)
  have e1 : 2 * Real.pi * (κ * s / (2 * Real.pi)) = κ * s := by field_simp
  rw [e1] at h
  have hsα : b ^ (α * β / (α + β)) = s ^ α := by
    rw [hs, ← Real.rpow_mul hb.le]; congr 1; ring
  have e2 : s ^ α * (κ / s) ^ (-β) = kap β * b ^ β := by
    rw [Real.div_rpow hκ0.le hs0.le, hκk, Real.rpow_neg hs0.le, div_inv_eq_mul, mul_left_comm,
      ← Real.rpow_add hs0, hs, ← Real.rpow_mul hb.le]
    congr 2; field_simp
  have e3 : s ^ α * (κ * s) ^ (-α) = kap α := by
    rw [Real.mul_rpow hκ0.le hs0.le, hκk, Real.rpow_neg hs0.le]
    field_simp
  calc _ ≤ ENNReal.ofReal (b ^ (α * β / (α + β))) * (2 * _) := by gcongr
    _ = 2 * (ENNReal.ofReal (s ^ α * (κ / s) ^ (-β)) * posMoment β t₀ u ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (s ^ α * (κ * s) ^ (-α)) * freqMoment α u ^ (1 / 2 : ℝ)) := by
        rw [hsα, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    _ = _ := by rw [e2, e3, ENNReal.ofReal_mul (kap_pos β).le]; ring

/-! ### The inequality of Heisenberg, Pauli and Weyl -/

/-- The Fourier transform of a translate. -/
theorem fourierL2_translate {u : ℝ → ℂ} (hu : MemLp u 2 volume) (h : ℝ) :
    fourierL2 (u ∘ fun t => t + h) =ᵐ[volume]
      fun ξ => (Real.fourierChar (h * ξ) : ℂ) * fourierL2 u ξ := by
  refine fourierL2_comp (S := fun t => t + h) (S' := id) (measurePreserving_add_right volume h)
    (MeasurePreserving.id _) (e := fun ξ => (Real.fourierChar (h * ξ) : ℂ))
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id)))
    (fun ξ => by simp) (fun v _ ξ => ?_) hu
  have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) v h) ξ
  have e : (innerₗ ℝ) h ξ = h * ξ := by simp [mul_comm]
  rw [e, Circle.smul_def, smul_eq_mul] at this
  exact this

/-- Translations move `u` by at most `|h|` times the norm of the derivative. -/
theorem eLpNorm_translate_sub_le {u : ℝ → ℂ} (hu : MemLp u 2 volume) (h : ℝ) :
    eLpNorm ((u ∘ fun t => t + h) - u) 2 volume ≤ ENNReal.ofReal |h| * freqMoment 1 u ^ (1 / 2 : ℝ) := by
  have huh := hu.comp_measurePreserving (measurePreserving_add_right volume h)
  rw [← eLpNorm_fourierL2_sub huh hu, eLpNorm_two_eq
    ((memLp_fourierL2 huh).sub (memLp_fourierL2 hu)).aestronglyMeasurable]
  have hsq : ENNReal.ofReal |h| = (ENNReal.ofReal |h| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [hsq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [freqMoment, ← lintegral_const_mul' _ _ (by simp), sqNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [fourierL2_translate hu h] with ξ hξ
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (abs_nonneg h)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have e : (fourierL2 (u ∘ fun t => t + h) - fourierL2 u) ξ
      = ((Real.fourierChar (h * ξ) : ℂ) - 1) * fourierL2 u ξ := by
    simp only [Pi.sub_apply, hξ]; ring
  rw [e, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_one, Real.fourierChar_apply]
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (h * ξ))
  rw [mul_comm Complex.I] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, ← abs_mul]
  congr 1; ring

/-- The commutator identity behind the inequality of Heisenberg, Pauli and Weyl, with translations in
place of derivatives. -/
theorem commutator_identity {u : ℝ → ℂ} (hu : MemLp u 2 volume) {t₀ : ℝ}
    (hm : MemLp (fun t => ((t - t₀ : ℝ) : ℂ) * u t) 2 volume) (h : ℝ) :
    (h : ℂ) * inner ℂ (hu.toLp u)
        ((hu.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _)
      = inner ℂ ((hu.comp_measurePreserving (measurePreserving_add_right volume (-h))).toLp _) (hm.toLp _)
        - inner ℂ (hm.toLp _)
          ((hu.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _) := by
  have h1 := hu.comp_measurePreserving (measurePreserving_add_right volume h)
  have h2 := hu.comp_measurePreserving (measurePreserving_add_right volume (-h))
  have i0 : inner ℂ (hu.toLp u) (h1.toLp _) = ∫ t, u (t + h) * (starRingEnd ℂ) (u t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, h1.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply]; rfl
  have i1 : inner ℂ (hm.toLp _) (h1.toLp _)
      = ∫ t, ((t - t₀ : ℝ) : ℂ) * (u (t + h) * (starRingEnd ℂ) (u t)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, h1.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [Function.comp_apply]; ring
  have i2 : inner ℂ (h2.toLp _) (hm.toLp _)
      = ∫ t, ((t + h - t₀ : ℝ) : ℂ) * (u (t + h) * (starRingEnd ℂ) (u t)) := by
    rw [L2.inner_def, ← integral_add_right_eq_self _ h]
    have q := (measurePreserving_add_right volume h).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [q.ae hm.coeFn_toLp, q.ae h2.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply]
    simp only [Function.comp_apply, add_neg_cancel_right]; ring
  have j1 : Integrable (fun t => ((t - t₀ : ℝ) : ℂ) * (u (t + h) * (starRingEnd ℂ) (u t))) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hm.toLp _) (h1.toLp _)).congr ?_
    filter_upwards [hm.coeFn_toLp, h1.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    simp only [Function.comp_apply]; ring
  have j0 : Integrable (fun t => (h : ℂ) * (u (t + h) * (starRingEnd ℂ) (u t))) volume := by
    refine ((L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (h1.toLp _)).congr ?_).const_mul _
    filter_upwards [hu.coeFn_toLp, h1.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply]; rfl
  rw [i0, i1, i2, ← integral_const_mul, eq_sub_iff_add_eq, ← integral_add j0 j1]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  push_cast; ring

/-- **The inequality of Heisenberg, Pauli and Weyl** for all `u ∈ L²(ℝ)`:
`‖u‖² ≤ 2 ‖(t - t₀) u‖ ‖D u‖`. -/
theorem heisenberg {u : ℝ → ℂ} (hu : MemLp u 2 volume) (t₀ : ℝ) :
    sqNorm volume u ≤ 2 * (posMoment 1 t₀ u ^ (1 / 2 : ℝ) * freqMoment 1 u ^ (1 / 2 : ℝ)) := by
  have hzero : ∀ {v : ℝ → ℂ} {q : ℝ → ℝ} (c : ℝ), AEStronglyMeasurable v volume → Measurable q →
      (∀ t, q t = 0 → t = c) →
      ∫⁻ t, ENNReal.ofReal (|q t| ^ (1 : ℝ)) ^ (2 : ℝ) * ‖v t‖ₑ ^ (2 : ℝ) = 0 → v =ᵐ[volume] 0 := by
    intro v q c hv hq hqc h0
    rw [lintegral_eq_zero_iff' (by
      refine AEMeasurable.mul ?_ (hv.eNorm.pow_const _)
      simp only [Real.rpow_one]
      exact (hq.abs.ennreal_ofReal.pow_const _).aemeasurable)] at h0
    have hne : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hne] with t h1 h2
    simp only [Pi.zero_apply, mul_eq_zero, Real.rpow_one] at h1
    rcases h1 with h1 | h1
    · rw [ENNReal.rpow_eq_zero_iff_of_pos (by norm_num), ENNReal.ofReal_eq_zero] at h1
      exact absurd (hqc t (abs_nonpos_iff.1 h1)) h2
    · rw [ENNReal.rpow_eq_zero_iff_of_pos (by norm_num), eNorm_eq_zero] at h1
      exact h1
  have hz : ∀ {v : ℝ → ℂ}, v =ᵐ[volume] 0 → eLpNorm v 2 volume = 0 := fun h => by
    rw [eLpNorm_congr_ae h]; exact eLpNorm_zero
  rw [sqNorm_eq hu.aestronglyMeasurable]
  by_cases hX0 : posMoment 1 t₀ u = 0
  · rw [hz (hzero (q := fun t => t - t₀) t₀ hu.aestronglyMeasurable (measurable_id.sub_const _)
      (fun t h => by linarith) hX0)]
    simp
  by_cases hY0 : freqMoment 1 u = 0
  · rw [← eLpNorm_fourierL2 hu, hz (hzero (q := fun t => 2 * Real.pi * t) 0
      (memLp_fourierL2 hu).aestronglyMeasurable (measurable_const.mul measurable_id)
      (fun t h => by simpa [Real.pi_ne_zero] using h) hY0)]
    simp
  by_cases hXt : posMoment 1 t₀ u = ⊤
  · rw [hXt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul
      (by simp [ENNReal.rpow_eq_zero_iff, hY0]), ENNReal.mul_top two_ne_zero]
    exact le_top
  by_cases hYt : freqMoment 1 u = ⊤
  · rw [hYt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top
      (by simp [ENNReal.rpow_eq_zero_iff, hX0]), ENNReal.mul_top two_ne_zero]
    exact le_top
  have hmm : AEStronglyMeasurable (fun t => ((t - t₀ : ℝ) : ℂ) * u t) volume :=
    (by fun_prop : Continuous fun t : ℝ => ((t - t₀ : ℝ) : ℂ)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  have hmX : eLpNorm (fun t => ((t - t₀ : ℝ) : ℂ) * u t) 2 volume = posMoment 1 t₀ u ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq hmm, sqNorm, posMoment]
    congr 2; funext t
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.rpow_one, ← ofReal_norm (( _ : ℝ) : ℂ),
      Complex.norm_real, Real.norm_eq_abs]
  set X := posMoment 1 t₀ u ^ (1 / 2 : ℝ) with hX
  set Y := freqMoment 1 u ^ (1 / 2 : ℝ) with hY
  have hXf : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hXt
  have hYf : Y ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hYt
  have hm : MemLp (fun t => ((t - t₀ : ℝ) : ℂ) * u t) 2 volume := by
    rw [memLp_iff, hmX]; exact hXf.lt_top
  set A := hu.toLp u with hA
  set B := hm.toLp _ with hB
  have hBn : ‖B‖ = X.toReal := by rw [hB, Lp.norm_toLp, hmX]
  have hAn : ‖A‖ = (eLpNorm u 2 volume).toReal := Lp.norm_toLp _ _
  have hT : ∀ h : ℝ, ‖(hu.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ - A‖
      ≤ |h| * Y.toReal := fun h => by
    rw [hA, ← MemLp.toLp_sub, Lp.norm_toLp]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYf)
      (eLpNorm_translate_sub_le hu h)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg h)] at this
  have key : ∀ h : ℝ, 0 < h → ‖A‖ * ‖A‖ ≤ h * (‖A‖ * Y.toReal) + 2 * (X.toReal * Y.toReal) := by
    intro h hh
    have hc := commutator_identity hu hm h
    set T := (hu.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ with hTd
    set T' := (hu.comp_measurePreserving (measurePreserving_add_right volume (-h))).toLp _ with hTd'
    have t1 := hT h
    have t2 := hT (-h)
    rw [abs_neg] at t2
    rw [abs_of_pos hh] at t1 t2
    have hAB : inner ℂ A B = inner ℂ B A := by
      rw [hA, hB, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp, hu.coeFn_toLp] with t a b
      rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    have hc' : (h : ℂ) * inner ℂ A T = inner ℂ (T' - A) B - inner ℂ B (T - A) := by
      rw [inner_sub_left, inner_sub_right, hAB]
      exact hc.trans (by ring)
    have hAA : (h : ℂ) * inner ℂ A A
        = inner ℂ (T' - A) B - inner ℂ B (T - A) - (h : ℂ) * inner ℂ A (T - A) := by
      rw [← hc', inner_sub_right]; ring
    have hn : h * (‖A‖ * ‖A‖) ≤ (h * Y.toReal) * X.toReal + X.toReal * (h * Y.toReal)
        + h * (‖A‖ * (h * Y.toReal)) := by
      have e : ‖(h : ℂ) * inner ℂ A A‖ = h * (‖A‖ * ‖A‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, inner_self_eq_norm_sq_to_K,
          norm_pow]
        simp [sq]
      rw [← e, hAA]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [hBn]; gcongr
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [hBn]; gcongr
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
        gcongr
        exact (norm_inner_le_norm _ _).trans (by gcongr)
    have : h * (‖A‖ * ‖A‖) ≤ h * (h * (‖A‖ * Y.toReal) + 2 * (X.toReal * Y.toReal)) := by linarith
    exact le_of_mul_le_mul_left this hh
  have fin : ‖A‖ * ‖A‖ ≤ 2 * (X.toReal * Y.toReal) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hAY : 0 ≤ ‖A‖ * Y.toReal := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    refine (key (ε / (‖A‖ * Y.toReal + 1)) (by positivity)).trans ?_
    rw [add_comm]
    gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [hAn, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at fin
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
  rw [h2, ← ENNReal.toReal_mul] at fin
  rw [ENNReal.rpow_two, sq]
  exact (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hu.ne hu.ne)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hXf hYf))).1 fin

/-- The additive form for `α = β = 1`, with constant one:
`b ‖u‖² ≤ b² ‖(t - t₀) u‖² + ‖D u‖²`. -/
theorem heisenberg_additive {u : ℝ → ℂ} (hu : MemLp u 2 volume) (t₀ : ℝ) {b : ℝ} (_hb : 0 ≤ b) :
    ENNReal.ofReal b * sqNorm volume u
      ≤ ENNReal.ofReal b ^ (2 : ℝ) * posMoment 1 t₀ u + freqMoment 1 u := by
  have hyoung : ∀ x y : ℝ≥0∞, 2 * (x * y) ≤ x ^ (2 : ℝ) + y ^ (2 : ℝ) := fun x y => by
    rw [ENNReal.rpow_two, ENNReal.rpow_two]
    rcases le_total x y with h | h
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      calc 2 * (x * (x + c)) ≤ 2 * (x * (x + c)) + c ^ 2 := le_self_add
        _ = _ := by ring
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      calc 2 * ((y + c) * y) ≤ 2 * ((y + c) * y) + c ^ 2 := le_self_add
        _ = _ := by ring
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ENNReal.ofReal b * (2 * (posMoment 1 t₀ u ^ (1 / 2 : ℝ) * freqMoment 1 u ^ (1 / 2 : ℝ))) := by
        gcongr; exact heisenberg hu t₀
    _ = 2 * ((ENNReal.ofReal b * posMoment 1 t₀ u ^ (1 / 2 : ℝ)) * freqMoment 1 u ^ (1 / 2 : ℝ)) := by
        ring
    _ ≤ _ := hyoung _ _
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, hsq]

/-- The Gaussian `e^{-πt²}`. -/
noncomputable def gauss (t : ℝ) : ℂ := (Real.exp (-Real.pi * t ^ 2) : ℝ)

theorem integral_sq_mul_gauss :
    Integrable (fun t : ℝ => Real.exp (-(2 * Real.pi) * t ^ 2)) volume ∧
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(2 * Real.pi) * t ^ 2)) volume ∧
    4 * Real.pi * ∫ t : ℝ, t ^ 2 * Real.exp (-(2 * Real.pi) * t ^ 2)
      = ∫ t : ℝ, Real.exp (-(2 * Real.pi) * t ^ 2) := by
  have hb : 0 < 2 * Real.pi := by positivity
  have i0 := integrable_exp_neg_mul_sq hb
  have i1 := integrable_mul_exp_neg_mul_sq hb
  have i2 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(2 * Real.pi) * t ^ 2)) volume := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine ⟨i0, i2, ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * Real.exp (-(2 * Real.pi) * t ^ 2))
      (Real.exp (-(2 * Real.pi) * t ^ 2)
        - 4 * Real.pi * (t ^ 2 * Real.exp (-(2 * Real.pi) * t ^ 2))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(2 * Real.pi) * t ^ 2) (-(2 * Real.pi) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-(2 * Real.pi))
    have := (hasDerivAt_id t).mul h1.exp
    refine this.congr_deriv ?_
    simp only [id]; ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i0.sub (i2.const_mul _)) i1
  rw [integral_sub i0 (i2.const_mul _), integral_const_mul] at h
  linarith

/-- **The constant in the inequality of Heisenberg, Pauli and Weyl is optimal**: there is equality for the
Gaussian, whose norm is positive and finite. -/
theorem heisenberg_gauss :
    MemLp gauss 2 volume ∧ sqNorm volume gauss ≠ 0 ∧
      sqNorm volume gauss
        = 2 * (posMoment 1 0 gauss ^ (1 / 2 : ℝ) * freqMoment 1 gauss ^ (1 / 2 : ℝ)) := by
  obtain ⟨i0, i2, hI⟩ := integral_sq_mul_gauss
  have hπ := Real.pi_pos
  set I := ∫ t : ℝ, Real.exp (-(2 * Real.pi) * t ^ 2) with hIdef
  have hI0 : 0 < I := by
    rw [hIdef, integral_gaussian]; positivity
  have hJ : ∫ t : ℝ, t ^ 2 * Real.exp (-(2 * Real.pi) * t ^ 2) = I / (4 * Real.pi) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact hI
  have hcont : Continuous gauss := by unfold gauss; fun_prop
  have hen : ∀ t, ‖gauss t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-(2 * Real.pi) * t ^ 2)) := fun t => by
    rw [gauss, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have hS : sqNorm volume gauss = ENNReal.ofReal I := by
    rw [sqNorm, hIdef, ofReal_integral_eq_lintegral_ofReal i0 (Eventually.of_forall fun t => (Real.exp_pos _).le)]
    exact lintegral_congr hen
  have hmem : MemLp gauss 2 volume := by
    rw [memLp_iff, eLpNorm_two_eq hcont.aestronglyMeasurable, hS]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hint : Integrable gauss volume := (integrable_exp_neg_mul_sq hπ).ofReal
  have hF : fourierL2 gauss =ᵐ[volume] gauss := by
    refine (fourierL2_ae_eq hint hmem).trans (Eventually.of_forall fun ξ => ?_)
    have h := congrFun (fourier_gaussian_pi (b := 1) (by simp)) ξ
    have e : gauss = fun x : ℝ => Complex.exp (-Real.pi * 1 * (x : ℂ) ^ 2) := by
      funext x; rw [gauss]; push_cast; ring_nf
    rw [← e] at h
    rw [h, gauss]; push_cast; simp
  have hP : posMoment 1 0 gauss = ENNReal.ofReal (I / (4 * Real.pi)) := by
    rw [posMoment, ← hJ, ofReal_integral_eq_lintegral_ofReal i2
      (Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    refine lintegral_congr fun t => ?_
    rw [hen, Real.rpow_one, sub_zero, ENNReal.ofReal_mul (sq_nonneg t), ← sq_abs t,
      ENNReal.rpow_two, ENNReal.ofReal_pow (abs_nonneg t), sq_abs]
  have hQ : freqMoment 1 gauss = ENNReal.ofReal (Real.pi * I) := by
    have e1 : freqMoment 1 gauss = ENNReal.ofReal ((2 * Real.pi) ^ 2) * posMoment 1 0 gauss := by
      rw [freqMoment, posMoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hF] with ξ hξ
      rw [hξ, ← mul_assoc]
      congr 1
      rw [Real.rpow_one, Real.rpow_one, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.rpow_two (ENNReal.ofReal (2 * Real.pi)), ENNReal.ofReal_pow (by positivity)]
    rw [e1, hP, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  refine ⟨hmem, by rw [hS]; exact (ENNReal.ofReal_pos.2 hI0).ne', ?_⟩
  rw [hS, hP, hQ, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have : I / (4 * Real.pi) * (Real.pi * I) = (I / 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; field_simp; ring
  rw [this, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

end StrongMaximalAndKinetic
