import StrongMaximalAndKinetic.FourierL2

/-!
# The partial Fourier transform on `L²`

For `f ∈ L²(Y × E)` the partial Fourier transform in the second variable is a function in `L²(Y × E)`
which for almost every `y` agrees with the Fourier transform of `f(y, ·)`.
-/

open MeasureTheory FourierTransform Set Filter
open scoped ENNReal Topology

namespace StrongMaximalAndKinetic

variable {Y : Type*} [MeasureSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fubini's theorem for the norm of `L²(Y × E)`. -/
theorem sqNorm_prod {g : Y × E → ℂ} (hg : StronglyMeasurable g) :
    sqNorm volume g = ∫⁻ y, sqNorm volume fun x => g (y, x) := by
  rw [sqNorm, Measure.volume_eq_prod, lintegral_prod _ (hg.eNorm.pow_const _).aemeasurable]
  rfl

theorem measurable_sqNorm_fibre {g : Y × E → ℂ} (hg : StronglyMeasurable g) :
    Measurable fun y => sqNorm (volume : Measure E) fun x => g (y, x) :=
  (hg.eNorm.pow_const (2 : ℝ)).lintegral_prod_right'

theorem memLp_two_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℂ}
    (hu : AEStronglyMeasurable u μ) : MemLp u 2 μ ↔ sqNorm μ u < ⊤ := by
  rw [memLp_iff, eLpNorm_two_eq hu, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]

/-- Almost every section of a function in `L²(Y × E)` is in `L²(E)`. -/
theorem memLp_fibre {g : Y × E → ℂ} (hg : StronglyMeasurable g) (h2 : MemLp g 2 volume) :
    ∀ᵐ y : Y, MemLp (fun x => g (y, x)) 2 volume := by
  rw [memLp_two_iff hg.aestronglyMeasurable, sqNorm_prod hg] at h2
  filter_upwards [ae_lt_top (measurable_sqNorm_fibre hg) h2.ne] with y hy
  exact (memLp_two_iff (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 hy

/-- The Fourier integral in the second variable is jointly measurable. -/
theorem stronglyMeasurable_fourier_fibre {g : Y × E → ℂ} (hg : StronglyMeasurable g) :
    StronglyMeasurable fun z : Y × E => (𝓕 (fun x => g (z.1, x)) : E → ℂ) z.2 := by
  simp only [Real.fourier_eq]
  refine StronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))
    (f := fun q : (Y × E) × E => Real.fourierChar (-(inner ℝ q.2 q.1.2)) • g (q.1.1, q.2)) ?_
  have h1 : StronglyMeasurable fun q : (Y × E) × E => g (q.1.1, q.2) :=
    hg.comp_measurable (by fun_prop)
  have h2 : Measurable fun q : (Y × E) × E => (Real.fourierChar (-(inner ℝ q.2 q.1.2)) : ℂ) := by
    have : Measurable fun q : (Y × E) × E => -(inner ℝ q.2 q.1.2 : ℝ) := by fun_prop
    exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp this
  simp only [Circle.smul_def]
  exact h2.stronglyMeasurable.smul h1

/-- **Existence of the partial Fourier transform.** -/
theorem exists_partialFourier {f : Y × E → ℂ} (hf : MemLp f 2 volume) :
    ∃ U : Y × E → ℂ, StronglyMeasurable U ∧ MemLp U 2 volume ∧
      ∀ᵐ y : Y, (fun x => U (y, x)) =ᵐ[volume] fourierL2 fun x => f (y, x) := by
  -- a measurable representative and its truncations
  set f' : Y × E → ℂ := hf.aestronglyMeasurable.mk f with hf'
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf2 : MemLp f' 2 volume := (memLp_congr_ae hae).1 hf
  set B : ℕ → Set (Y × E) := fun k => Prod.snd ⁻¹' Metric.ball (0 : E) k with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => measurable_snd Metric.isOpen_ball.measurableSet
  set F : ℕ → Y × E → ℂ := fun k => (B k).indicator f' with hF
  have hFm : ∀ k, StronglyMeasurable (F k) := fun k => hfm.indicator (hBm k)
  have hF2 : ∀ k, MemLp (F k) 2 volume := fun k => hf2.indicator (hBm k).nullMeasurableSet
  have hFy : ∀ k y, (fun x => F k (y, x)) = (Metric.ball (0 : E) k).indicator fun x => f' (y, x) :=
    fun k y => by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : E) k
      · simp only [hF, hB, indicator_of_mem hx]
        exact indicator_of_mem (s := Prod.snd ⁻¹' Metric.ball (0 : E) k) (by exact hx) _
      · simp only [hF, hB, indicator_of_notMem hx]
        exact indicator_of_notMem (s := Prod.snd ⁻¹' Metric.ball (0 : E) k) (by exact hx) _
  set W : ℕ → Y × E → ℂ := fun k z => (𝓕 (fun x => F k (z.1, x)) : E → ℂ) z.2 with hW
  have hWm : ∀ k, StronglyMeasurable (W k) := fun k => stronglyMeasurable_fourier_fibre (hFm k)
  have hgood := memLp_fibre hfm hf2
  have hFibre : ∀ᵐ y : Y, ∀ k, MemLp (fun x => F k (y, x)) 2 volume ∧
      fourierL2 (fun x => F k (y, x)) =ᵐ[volume] fun x => W k (y, x) := by
    filter_upwards [hgood] with y hy k
    have h2 : MemLp (fun x => F k (y, x)) 2 volume := by
      rw [hFy]; exact hy.indicator measurableSet_ball.nullMeasurableSet
    refine ⟨h2, fourierL2_ae_eq ?_ h2⟩
    rw [hFy, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) k)) :=
      ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
    exact (hy.restrict _).integrable (by norm_num)
  have hdiff : ∀ k l, sqNorm volume (W k - W l) = sqNorm volume (F k - F l) := fun k l => by
    rw [sqNorm_prod ((hWm k).sub (hWm l)), sqNorm_prod ((hFm k).sub (hFm l))]
    refine lintegral_congr_ae ?_
    filter_upwards [hFibre] with y hy
    have e1 : (fun x => (W k - W l) (y, x)) =ᵐ[volume]
        fourierL2 (fun x => F k (y, x)) - fourierL2 (fun x => F l (y, x)) := by
      filter_upwards [(hy k).2, (hy l).2] with x h1 h2
      simp only [Pi.sub_apply, h1, h2]
    have hs := (memLp_fourierL2 (hy k).1).sub (memLp_fourierL2 (hy l).1)
    have e2 : sqNorm volume (fun x => (W k - W l) (y, x))
        = sqNorm volume (fourierL2 (fun x => F k (y, x)) - fourierL2 (fun x => F l (y, x))) :=
      lintegral_congr_ae (by filter_upwards [e1] with x hx; rw [hx])
    rw [e2, sqNorm_eq hs.aestronglyMeasurable, eLpNorm_fourierL2_sub (hy k).1 (hy l).1,
      ← sqNorm_eq ((hy k).1.sub (hy l).1).aestronglyMeasurable]
    rfl
  have hW2 : ∀ k, MemLp (W k) 2 volume := fun k => by
    rw [memLp_two_iff (hWm k).aestronglyMeasurable, sqNorm_prod (hWm k)]
    have h := (memLp_two_iff (hFm k).aestronglyMeasurable).1 (hF2 k)
    rw [sqNorm_prod (hFm k)] at h
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h
    filter_upwards [hFibre] with y hy
    have e2 : sqNorm volume (fun x => W k (y, x)) = sqNorm volume (fourierL2 (fun x => F k (y, x))) :=
      lintegral_congr_ae (by filter_upwards [(hy k).2] with x hx; rw [hx])
    rw [e2, sqNorm_eq (memLp_fourierL2 (hy k).1).aestronglyMeasurable, eLpNorm_fourierL2 (hy k).1,
      ← sqNorm_eq (hy k).1.aestronglyMeasurable]
  -- the truncations converge
  have hlim : Tendsto (fun k => sqNorm volume (F k - f')) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _z : Y × E, 0 := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence (fun z => ‖f' z‖ₑ ^ (2 : ℝ))
      (fun k => ((hFm k).sub hfm).eNorm.pow_const _) (fun k => Eventually.of_forall fun z => ?_)
      ((memLp_two_iff hfm.aestronglyMeasurable).1 hf2).ne (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ B k
      · simp [hF, hz]
      · simp [hF, hz]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z.2‖
      filter_upwards [eventually_ge_atTop N] with k hk
      have hz : z ∈ B k := by
        simp only [hB, mem_preimage, mem_ball_zero_iff]
        exact hN.trans_le (by exact_mod_cast hk)
      simp [hF, hz]
  have hcv : Tendsto (fun k => (hF2 k).toLp (F k)) atTop (𝓝 (hf2.toLp f')) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have h1 : Tendsto (fun k => sqNorm volume (F k - f') ^ (1 / 2 : ℝ)) atTop (𝓝 (0 ^ (1 / 2 : ℝ))) :=
      hlim.ennrpow_const _
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    refine h1.congr fun k => ?_
    rw [eLpNorm_two_eq ((hFm k).sub hfm).aestronglyMeasurable]
  have hcau : CauchySeq fun k => (hW2 k).toLp (W k) := by
    have h1 := hcv.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    refine fun ε hε => (h1 ε hε).imp fun N hN k hk l hl => ?_
    refine lt_of_eq_of_lt ?_ (hN k hk l hl)
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_two_eq ((hWm k).sub (hWm l)).aestronglyMeasurable, hdiff,
      ← eLpNorm_two_eq ((hFm k).sub (hFm l)).aestronglyMeasurable]
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcau
  have hVm : StronglyMeasurable (V : Y × E → ℂ) := Lp.stronglyMeasurable V
  have hV2 : MemLp (V : Y × E → ℂ) 2 volume := Lp.memLp V
  have hWlim : Tendsto (fun k => sqNorm volume ((V : Y × E → ℂ) - W k)) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hV
    have h2 := h1.ennrpow_const (2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun k => ?_
    rw [sqNorm_eq (hVm.sub (hWm k)).aestronglyMeasurable, eLpNorm_sub_comm]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hW2 k).coeFn_toLp] with z hz
    simp only [Pi.sub_apply, hz]
  refine ⟨V, hVm, hV2, ?_⟩
  -- almost every section converges along a subsequence
  set G : ℕ → Y → ℝ≥0∞ := fun k y => sqNorm volume (fun x => ((V : Y × E → ℂ) - W k) (y, x))
    + sqNorm volume (fun x => (F k - f') (y, x)) with hG
  have hGm : ∀ k, Measurable (G k) := fun k =>
    (measurable_sqNorm_fibre (hVm.sub (hWm k))).add (measurable_sqNorm_fibre ((hFm k).sub hfm))
  have hGlim : Tendsto (fun k => ∫⁻ y, G k y) atTop (𝓝 0) := by
    have := hWlim.add hlim
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [hG, lintegral_add_left (measurable_sqNorm_fibre (hVm.sub (hWm k))),
      ← sqNorm_prod (hVm.sub (hWm k)), ← sqNorm_prod ((hFm k).sub hfm)]
  have hzero : ∀ᵐ y : Y, liminf (fun k => G k y) atTop = 0 := by
    have h1 : ∫⁻ y, liminf (fun k => G k y) atTop = 0 :=
      le_antisymm ((lintegral_liminf_le hGm).trans_eq hGlim.liminf_eq) zero_le
    exact (lintegral_eq_zero_iff (Measurable.liminf hGm)).1 h1
  have haey : ∀ᵐ y : Y, (fun x => f (y, x)) =ᵐ[volume] fun x => f' (y, x) := by
    have := hae
    rw [Measure.volume_eq_prod] at this
    exact Measure.ae_ae_of_ae_prod this
  filter_upwards [hzero, hFibre, hgood, haey, memLp_fibre hVm hV2] with y h0 hk hy hya hVy
  rw [fourierL2_congr hya]
  have hs := hVy.sub (memLp_fourierL2 hy)
  suffices hz : eLpNorm ((fun x => (V : Y × E → ℂ) (y, x)) - fourierL2 fun x => f' (y, x)) 2 volume = 0 by
    rw [eLpNorm_eq_zero_iff two_ne_zero] at hz
    exact hz.mono fun x hx => sub_eq_zero.1 hx
  set e := eLpNorm ((fun x => (V : Y × E → ℂ) (y, x)) - fourierL2 fun x => f' (y, x)) 2 volume with he
  have hle : ∀ k, (e / 2) ^ (2 : ℝ) ≤ G k y := fun k => by
    have hWy : MemLp (fun x => W k (y, x)) 2 volume := (memLp_congr_ae (hk k).2).1 (memLp_fourierL2 (hk k).1)
    have t1 : e ≤ eLpNorm ((fun x => (V : Y × E → ℂ) (y, x)) - fun x => W k (y, x)) 2 volume
        + eLpNorm ((fun x => F k (y, x)) - fun x => f' (y, x)) 2 volume := by
      rw [← eLpNorm_fourierL2_sub (hk k).1 hy]
      refine le_trans (le_of_eq ?_) (eLpNorm_add_le (by norm_num))
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hk k).2] with x hx
      simp only [Pi.sub_apply, Pi.add_apply, hx]; ring
    rw [eLpNorm_two_eq (hVy.sub hWy).aestronglyMeasurable,
      eLpNorm_two_eq ((hk k).1.sub hy).aestronglyMeasurable] at t1
    have t2 : e ≤ 2 * G k y ^ (1 / 2 : ℝ) := by
      rw [two_mul]
      refine t1.trans (add_le_add ?_ ?_)
      · exact ENNReal.rpow_le_rpow le_self_add (by norm_num)
      · exact ENNReal.rpow_le_rpow le_add_self (by norm_num)
    have t3 : e / 2 ≤ G k y ^ (1 / 2 : ℝ) := ENNReal.div_le_of_le_mul (by rwa [mul_comm])
    calc (e / 2) ^ (2 : ℝ) ≤ (G k y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow t3 (by norm_num)
      _ = G k y := by rw [← ENNReal.rpow_mul]; norm_num
  have hfin : (e / 2) ^ (2 : ℝ) ≤ 0 := by
    rw [← h0]
    exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hle)
  have := (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)).1 (le_antisymm hfin zero_le)
  simpa [ENNReal.div_eq_zero_iff] using this

open Classical in
/-- The partial Fourier transform in the second variable, as a function; it is zero if `f` is not in
`L²(Y × E)`. -/
noncomputable def partialFourier (f : Y × E → ℂ) : Y × E → ℂ :=
  if h : MemLp f 2 volume then (exists_partialFourier h).choose else 0

theorem partialFourier_spec {f : Y × E → ℂ} (hf : MemLp f 2 volume) :
    StronglyMeasurable (partialFourier f) ∧ MemLp (partialFourier f) 2 volume ∧
      ∀ᵐ y : Y, (fun x => partialFourier f (y, x)) =ᵐ[volume] fourierL2 fun x => f (y, x) := by
  have h := (exists_partialFourier hf).choose_spec
  have e : partialFourier f = (exists_partialFourier hf).choose := by simp [partialFourier, hf]
  rw [e]
  exact h

/-- The partial Fourier transform is determined by its sections, up to a set of measure zero. -/
theorem partialFourier_unique {f U : Y × E → ℂ} (hf : MemLp f 2 volume) (hU : StronglyMeasurable U)
    (h : ∀ᵐ y : Y, (fun x => U (y, x)) =ᵐ[volume] fourierL2 fun x => f (y, x)) :
    U =ᵐ[volume] partialFourier f := by
  obtain ⟨hm, -, hs⟩ := partialFourier_spec hf
  have hset : MeasurableSet {z | U z = partialFourier f z} := hU.measurableSet_eq_fun hm
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
  filter_upwards [h, hs] with y h1 h2
  exact h1.trans h2.symm

end StrongMaximalAndKinetic
