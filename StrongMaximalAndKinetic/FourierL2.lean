import Mathlib

/-!
# The Fourier transform of square integrable functions

`fourierL2 u` is the Fourier transform of `u ∈ L²(E)` as a function, where `E` is a finite-dimensional
real inner product space; the normalisation is `∫ e^{-2πi⟨x,ξ⟩} u(x) dx`.  We prove that it agrees with the
integral for integrable functions, and its behaviour under changes of variables which preserve the measure.
-/

open MeasureTheory FourierTransform Set Filter
open scoped ENNReal ContDiff Topology

namespace StrongMaximalAndKinetic

/-- The square of the norm of `L²`. -/
noncomputable def sqNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ

theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℂ}
    (hu : AEStronglyMeasurable u μ) : eLpNorm u 2 μ = sqNorm μ u ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
  simp [sqNorm]

theorem sqNorm_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℂ}
    (hu : AEStronglyMeasurable u μ) : sqNorm μ u = eLpNorm u 2 μ ^ (2 : ℝ) := by
  rw [eLpNorm_two_eq hu, ← ENNReal.rpow_mul]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open Classical in
/-- The Fourier transform of `u ∈ L²(E)`, as a function; it is zero if `u` is not in `L²(E)`. -/
noncomputable def fourierL2 (u : E → ℂ) : E → ℂ :=
  if h : MemLp u 2 volume then ((𝓕 (h.toLp u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) else 0

theorem fourierL2_eq {u : E → ℂ} (h : MemLp u 2 volume) :
    fourierL2 u = ((𝓕 (h.toLp u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) := by simp [fourierL2, h]

theorem memLp_fourierL2 {u : E → ℂ} (h : MemLp u 2 volume) : MemLp (fourierL2 u) 2 volume := by
  rw [fourierL2_eq h]; exact Lp.memLp _

/-- Plancherel's theorem. -/
theorem eLpNorm_fourierL2 {u : E → ℂ} (h : MemLp u 2 volume) :
    eLpNorm (fourierL2 u) 2 volume = eLpNorm u 2 volume := by
  have h1 := Lp.norm_fourier_eq (h.toLp u)
  rw [Lp.norm_def, Lp.norm_def,
    ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)] at h1
  rw [fourierL2_eq h, h1]
  exact eLpNorm_congr_ae h.coeFn_toLp

theorem fourierL2_congr {u v : E → ℂ} (h : u =ᵐ[volume] v) : fourierL2 u = fourierL2 v := by
  by_cases hu : MemLp u 2 volume
  · have hv : MemLp v 2 volume := (memLp_congr_ae h).1 hu
    rw [fourierL2_eq hu, fourierL2_eq hv, (MemLp.toLp_eq_toLp_iff hu hv).2 h]
  · have hv : ¬ MemLp v 2 volume := fun hv => hu ((memLp_congr_ae h).2 hv)
    simp [fourierL2, hu, hv]

theorem fourierL2_sub {u v : E → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    fourierL2 (u - v) =ᵐ[volume] fourierL2 u - fourierL2 v := by
  rw [fourierL2_eq hu, fourierL2_eq hv, fourierL2_eq (hu.sub hv), MemLp.toLp_sub hu hv]
  have : 𝓕 (hu.toLp u - hv.toLp v) = 𝓕 (hu.toLp u) - 𝓕 (hv.toLp v) :=
    (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _
  rw [this]
  exact Lp.coeFn_sub _ _

theorem eLpNorm_fourierL2_sub {u v : E → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    eLpNorm (fourierL2 u - fourierL2 v) 2 volume = eLpNorm (u - v) 2 volume := by
  rw [← eLpNorm_congr_ae (fourierL2_sub hu hv), eLpNorm_fourierL2 (hu.sub hv)]

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {u : E → ℂ} (h1 : Integrable u volume) :
    Continuous (𝓕 u : E → ℂ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h1

/-- For integrable functions in `L²` the Fourier transform is given by the integral. -/
theorem fourierL2_ae_eq {u : E → ℂ} (h1 : Integrable u volume) (h2 : MemLp u 2 volume) :
    fourierL2 u =ᵐ[volume] (𝓕 u : E → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((memLp_fourierL2 h2).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable h1).locallyIntegrable fun g hg hgc => ?_
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set ψ : SchwartzMap E ℂ := hc.toSchwartzMap hd with hψ
  have hψa : ∀ x, ψ x = (g x : ℂ) := fun x => rfl
  have e1 := congrArg (fun T => T ψ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp u))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have e2 : ∫ x, g x • fourierL2 u x = ∫ x, ψ x • (𝓕 (h2.toLp u) : Lp ℂ 2 (volume : Measure E)) x := by
    rw [fourierL2_eq h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hψa]
  have e3 : ∫ x, (𝓕 ψ) x • (h2.toLp u) x = ∫ x, (𝓕 ψ) x • u x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have e4 : ∫ x, (𝓕 ψ) x • u x = ∫ x, ψ x • (𝓕 u : E → ℂ) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure E))
      (ν := (volume : Measure E)) (L := innerₗ E) (f := (ψ : E → ℂ)) (g := u)
      Real.continuous_fourierChar (by exact continuous_inner) ψ.integrable h1
    rw [flip_innerₗ] at h
    exact h
  rw [e2, ← e1, e3, e4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [hψa]

/-- Approximation by integrable functions. -/
theorem exists_integrable_close {u : E → ℂ} (h : MemLp u 2 volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ v : E → ℂ, Integrable v volume ∧ MemLp v 2 volume ∧ eLpNorm (u - v) 2 volume ≤ ε := by
  obtain ⟨v, hv, hle, hc, hm⟩ := h.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε
  exact ⟨v, hc.integrable_of_hasCompactSupport hv, hm, hle⟩

/-- **Change of variables.**  Let `S` and `S'` preserve the measure and let `|e| ≤ 1`.  If
`𝓕(v ∘ S) = e · (𝓕 v) ∘ S'` holds for the Fourier integrals of all integrable functions `v`, then it holds
in `L²`. -/
theorem fourierL2_comp {S S' : E → E} (hS : MeasurePreserving S volume volume)
    (hS' : MeasurePreserving S' volume volume) {e : E → ℂ} (he : Continuous e) (he1 : ∀ x, ‖e x‖ ≤ 1)
    (h : ∀ v : E → ℂ, Integrable v volume → ∀ ξ, (𝓕 (v ∘ S) : E → ℂ) ξ = e ξ * (𝓕 v : E → ℂ) (S' ξ))
    {u : E → ℂ} (hu : MemLp u 2 volume) :
    fourierL2 (u ∘ S) =ᵐ[volume] fun ξ => e ξ * fourierL2 u (S' ξ) := by
  have hmul : ∀ g : E → ℂ, MemLp g 2 volume →
      MemLp (fun ξ => e ξ * g (S' ξ)) 2 volume ∧
        eLpNorm (fun ξ => e ξ * g (S' ξ)) 2 volume ≤ eLpNorm g 2 volume := fun g hg => by
    have hg' := hg.comp_measurePreserving hS'
    have hm : AEStronglyMeasurable (fun ξ => e ξ * g (S' ξ)) volume :=
      he.aestronglyMeasurable.mul hg'.aestronglyMeasurable
    have hle : eLpNorm (fun ξ => e ξ * g (S' ξ)) 2 volume ≤ eLpNorm g 2 volume := by
      rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hS']
      refine eLpNorm_mono_ae hm (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (he1 ξ)
    exact ⟨hle.trans_lt hg, hle⟩
  have huS := hu.comp_measurePreserving hS
  have hR := (hmul _ (memLp_fourierL2 hu)).1
  suffices hz : eLpNorm (fourierL2 (u ∘ S) - fun ξ => e ξ * fourierL2 u (S' ξ)) 2 volume = 0 by
    rw [eLpNorm_eq_zero_iff two_ne_zero] at hz
    exact hz.mono fun x hx => sub_eq_zero.1 hx
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have hε' : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  obtain ⟨v, hv1, hv2, hle⟩ := exists_integrable_close hu hε'
  have hvS := hv2.comp_measurePreserving hS
  have hv1S : Integrable (v ∘ S) volume := (hS.integrable_comp hv1.aestronglyMeasurable).2 hv1
  have hv : fourierL2 (v ∘ S) =ᵐ[volume] fun ξ => e ξ * fourierL2 v (S' ξ) := by
    filter_upwards [fourierL2_ae_eq hv1S hvS,
      hS'.quasiMeasurePreserving.ae (fourierL2_ae_eq hv1 hv2)] with ξ h1 h2
    rw [h1, h2, h v hv1]
  have e1 : (fourierL2 (u ∘ S) - fun ξ => e ξ * fourierL2 u (S' ξ)) =ᵐ[volume]
      (fourierL2 (u ∘ S) - fourierL2 (v ∘ S)) + fun ξ => e ξ * (fourierL2 v - fourierL2 u) (S' ξ) := by
    filter_upwards [hv] with ξ h1
    simp only [Pi.sub_apply, Pi.add_apply, h1]
    ring
  rw [eLpNorm_congr_ae e1, zero_add]
  have a1 : eLpNorm (fourierL2 (u ∘ S) - fourierL2 (v ∘ S)) 2 volume ≤ (ε : ℝ≥0∞) / 2 := by
    rw [eLpNorm_fourierL2_sub huS hvS]
    have : u ∘ S - v ∘ S = (u - v) ∘ S := rfl
    rw [this, eLpNorm_comp_measurePreserving (hu.sub hv2).aestronglyMeasurable hS]
    exact hle
  have a2 : eLpNorm (fun ξ => e ξ * (fourierL2 v - fourierL2 u) (S' ξ)) 2 volume ≤ (ε : ℝ≥0∞) / 2 := by
    refine (hmul _ ((memLp_fourierL2 hv2).sub (memLp_fourierL2 hu))).2.trans ?_
    rw [eLpNorm_fourierL2_sub hv2 hu, eLpNorm_sub_comm]
    exact hle
  calc _ ≤ _ := eLpNorm_add_le (by norm_num)
    _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add a1 a2
    _ = ε := ENNReal.add_halves _

end StrongMaximalAndKinetic
