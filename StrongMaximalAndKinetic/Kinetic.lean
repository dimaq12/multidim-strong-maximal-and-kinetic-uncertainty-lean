import StrongMaximalAndKinetic.PartialFourier
import StrongMaximalAndKinetic.Uncertainty

/-!
# Transfer of regularity for kinetic equations

`V` is a finite-dimensional real inner product space, for instance `ℝ^d`.  The phase space `V × V` with the
variables `y = (x, v)` carries its Euclidean norm.  For `f ∈ L²(ℝ × V × V)` we bound the norm of
`|D_x|^{αβ/(α+β)} f` by the norms of `|D_v|^β f` and `|T|^α f`, where `T = ∂_t + v · ∇_x`.
-/

open MeasureTheory FourierTransform Set Filter
open scoped ENNReal Topology

namespace StrongMaximalAndKinetic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The phase space, with the variables `(x, v)` or, on the side of the Fourier transform, `(φ, ξ)`. -/
abbrev Phase (V : Type*) := WithLp 2 (V × V)

/-- The free flow `(x, v) ↦ (x + t v, v)`. -/
noncomputable def flow (t : ℝ) (y : Phase V) : Phase V := WithLp.toLp 2 (y.fst + t • y.snd, y.snd)

/-- The dual flow `(φ, ξ) ↦ (φ, ξ - t φ)`. -/
noncomputable def dualFlow (t : ℝ) (η : Phase V) : Phase V := WithLp.toLp 2 (η.fst, η.snd - t • η.fst)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem inner_flow (t : ℝ) (y η : Phase V) : inner ℝ (flow t y) (dualFlow t η) = inner ℝ y η := by
  simp only [flow, dualFlow, WithLp.prod_inner_apply, inner_add_left, inner_sub_right, inner_smul_left,
    inner_smul_right]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_flow : Continuous fun q : ℝ × Phase V => flow q.1 q.2 := by
  unfold flow; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_dualFlow : Continuous fun q : ℝ × Phase V => dualFlow q.1 q.2 := by
  unfold dualFlow; fun_prop

theorem measurePreserving_dualFlow (t : ℝ) :
    MeasurePreserving (dualFlow t : Phase V → Phase V) volume volume := by
  have h : MeasurePreserving (fun q : V × V => (id q.1, q.2 + (-(t • q.1)))) (volume.prod volume)
      (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun φ ξ => ξ + (-(t • φ))) (MeasurePreserving.id _) ?_ ?_
    · exact (by fun_prop : Continuous fun q : V × V => q.2 + (-(t • q.1))).measurable
    · exact Eventually.of_forall fun φ => (measurePreserving_add_right volume (-(t • φ))).map_eq
  have h2 := (WithLp.volume_preserving_toLp V V).comp (h.comp (WithLp.volume_preserving_ofLp V V))
  convert h2 using 1
  funext η
  simp [dualFlow, sub_eq_add_neg]

theorem measurePreserving_flow (t : ℝ) : MeasurePreserving (flow t : Phase V → Phase V) volume volume := by
  have h : MeasurePreserving (fun q : V × V => (id q.1, q.2 + t • q.1)) (volume.prod volume)
      (volume.prod volume) := by
    refine MeasurePreserving.skew_product (g := fun v x => x + t • v) (MeasurePreserving.id _) ?_ ?_
    · exact (by fun_prop : Continuous fun q : V × V => q.2 + t • q.1).measurable
    · exact Eventually.of_forall fun v => (measurePreserving_add_right volume (t • v)).map_eq
  have hsw : MeasurePreserving (Prod.swap : V × V → V × V) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h2 := (WithLp.volume_preserving_toLp V V).comp
    (hsw.comp (h.comp (hsw.comp (WithLp.volume_preserving_ofLp V V))))
  convert h2 using 1
  funext y
  rfl

/-- `(Γ f)(t, x, v) = f(t, x + t v, v)`, the function `f` along the free flow. -/
noncomputable def alongFlow (f : ℝ × Phase V → ℂ) (z : ℝ × Phase V) : ℂ := f (z.1, flow z.1 z.2)

theorem measurePreserving_skewFlow :
    MeasurePreserving (fun z : ℝ × Phase V => (z.1, flow z.1 z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact MeasurePreserving.skew_product (g := fun t y => flow t y) (MeasurePreserving.id _)
    continuous_flow.measurable (Eventually.of_forall fun t => (measurePreserving_flow t).map_eq)

theorem memLp_alongFlow {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) : MemLp (alongFlow f) 2 volume :=
  hf.comp_measurePreserving measurePreserving_skewFlow

/-- The Fourier transform of a function along the flow. -/
theorem fourierL2_flow {u : Phase V → ℂ} (hu : MemLp u 2 volume) (t : ℝ) :
    fourierL2 (u ∘ flow t) =ᵐ[volume] fun η => fourierL2 u (dualFlow t η) := by
  have h := fourierL2_comp (measurePreserving_flow (V := V) t) (measurePreserving_dualFlow t)
    (e := fun _ => 1) continuous_const (fun _ => by simp) (fun w hw η => ?_) hu
  · simpa using h
  have hm : AEStronglyMeasurable (fun y => Real.fourierChar (-(inner ℝ y (dualFlow t η))) • w y)
      (volume.map (flow t)) := by
    rw [(measurePreserving_flow t).map_eq]
    refine AEStronglyMeasurable.smul ?_ hw.aestronglyMeasurable
    have hc : Continuous fun y : Phase V => -(inner ℝ y (dualFlow t η)) :=
      (continuous_id.inner continuous_const).neg
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp hc)).aestronglyMeasurable
  rw [one_mul, Real.fourier_eq, Real.fourier_eq]
  conv_rhs => rw [← (measurePreserving_flow (V := V) t).map_eq]
  rw [integral_map (measurePreserving_flow t).aemeasurable hm]
  simp only [inner_flow, Function.comp_apply]

/-! ### The three norms -/

/-- The square of the norm of `|D_x|^γ f`, with the multiplier `(2π|φ|)^γ`. -/
noncomputable def xEnergy (γ : ℝ) (f : ℝ × Phase V → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((2 * Real.pi * ‖z.2.fst‖) ^ γ) ^ (2 : ℝ) * ‖partialFourier f z‖ₑ ^ (2 : ℝ)

/-- The square of the norm of `|D_v|^β f`, with the multiplier `(2π|ξ|)^β`. -/
noncomputable def vEnergy (β : ℝ) (f : ℝ × Phase V → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((2 * Real.pi * ‖z.2.snd‖) ^ β) ^ (2 : ℝ) * ‖partialFourier f z‖ₑ ^ (2 : ℝ)

/-- The Fourier transform of `Γ f` in all variables, as a function of `((φ, ξ), τ)`: first in `(x, v)`, then
in `t`. -/
noncomputable def flowFourier (f : ℝ × Phase V → ℂ) : Phase V × ℝ → ℂ :=
  partialFourier (partialFourier (alongFlow f) ∘ Prod.swap)

/-- The square of the norm of `|T|^α f`, where `T = ∂_t + v · ∇_x = Γ⁻¹ ∂_t Γ`, with the multiplier
`|2πτ|^α` applied to the Fourier transform of `Γ f`. -/
noncomputable def transportEnergy (α : ℝ) (f : ℝ × Phase V → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (|2 * Real.pi * z.2| ^ α) ^ (2 : ℝ) * ‖flowFourier f z‖ₑ ^ (2 : ℝ)

theorem alongFlow_fibre {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ t : ℝ, (fun η => partialFourier (alongFlow f) (t, η)) =ᵐ[volume]
      fun η => partialFourier f (t, dualFlow t η) := by
  obtain ⟨-, -, h1⟩ := partialFourier_spec (memLp_alongFlow hf)
  obtain ⟨-, -, h2⟩ := partialFourier_spec hf
  set f' := hf.aestronglyMeasurable.mk f
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have haey : ∀ᵐ t : ℝ, (fun x => f (t, x)) =ᵐ[volume] fun x => f' (t, x) := by
    rw [Measure.volume_eq_prod] at hae
    exact Measure.ae_ae_of_ae_prod hae
  filter_upwards [h1, h2, haey, memLp_fibre hf.aestronglyMeasurable.stronglyMeasurable_mk
    ((memLp_congr_ae hae).1 hf)] with t a1 a2 a3 a4
  have hm : MemLp (fun x => f (t, x)) 2 volume := (memLp_congr_ae a3).2 a4
  have e : (fun x => alongFlow f (t, x)) = (fun x => f (t, x)) ∘ flow t := rfl
  rw [e] at a1
  have b := (measurePreserving_dualFlow (V := V) t).quasiMeasurePreserving.ae a2
  filter_upwards [a1, fourierL2_flow hm t, b] with η c1 c2 c3
  rw [c1, c2, ← c3]

/-- The integral of a weight against `|f̂|²`, written along the flow. -/
theorem energy_eq {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) {w : Phase V → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z : ℝ × Phase V, w z.2 * ‖partialFourier f z‖ₑ ^ (2 : ℝ)
      = ∫⁻ η : Phase V, ∫⁻ t : ℝ, w (dualFlow t η) * ‖partialFourier (alongFlow f) (t, η)‖ₑ ^ (2 : ℝ) := by
  obtain ⟨hg, -, -⟩ := partialFourier_spec hf
  obtain ⟨hh, -, -⟩ := partialFourier_spec (memLp_alongFlow hf)
  have hm1 : Measurable fun z : ℝ × Phase V => w z.2 * ‖partialFourier f z‖ₑ ^ (2 : ℝ) :=
    (hw.comp measurable_snd).mul (hg.eNorm.pow_const _)
  have hm2 : Measurable fun z : ℝ × Phase V =>
      w (dualFlow z.1 z.2) * ‖partialFourier (alongFlow f) z‖ₑ ^ (2 : ℝ) :=
    (hw.comp continuous_dualFlow.measurable).mul (hh.eNorm.pow_const _)
  rw [lintegral_lintegral_swap (f := fun (η : Phase V) (t : ℝ) =>
    w (dualFlow t η) * ‖partialFourier (alongFlow f) (t, η)‖ₑ ^ (2 : ℝ))
    (hm2.comp measurable_swap).aemeasurable, Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [alongFlow_fibre hf] with t ht
  have hw1 : Measurable fun y : Phase V => w y * ‖partialFourier f (t, y)‖ₑ ^ (2 : ℝ) :=
    hm1.comp measurable_prodMk_left
  rw [← (measurePreserving_dualFlow (V := V) t).lintegral_comp hw1]
  refine lintegral_congr_ae ?_
  filter_upwards [ht] with η hη
  rw [hη]

/-- The norm of `|T|^α f` in terms of the functions `t ↦ (Γ f)^(t, φ, ξ)`. -/
theorem transportEnergy_eq (α : ℝ) {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) :
    transportEnergy α f
      = ∫⁻ η : Phase V, freqMoment α fun t => partialFourier (alongFlow f) (t, η) := by
  obtain ⟨-, hh2, -⟩ := partialFourier_spec (memLp_alongFlow hf)
  have hs : MemLp (partialFourier (alongFlow f) ∘ Prod.swap) 2 (volume : Measure (Phase V × ℝ)) :=
    hh2.comp_measurePreserving Measure.measurePreserving_swap
  obtain ⟨hU, -, hUf⟩ := partialFourier_spec hs
  have hm : Measurable fun z : Phase V × ℝ =>
      ENNReal.ofReal (|2 * Real.pi * z.2| ^ α) ^ (2 : ℝ) * ‖flowFourier f z‖ₑ ^ (2 : ℝ) := by
    refine Measurable.mul (by fun_prop) (hU.eNorm.pow_const _)
  rw [transportEnergy, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hUf] with η hη
  refine lintegral_congr_ae ?_
  filter_upwards [hη] with τ hτ
  rw [flowFourier, hτ]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The distance of `ξ` to the point `t φ` of the line spanned by `φ`. -/
theorem norm_mul_abs_sub_le (φ ξ : V) (t : ℝ) :
    ‖φ‖ * |t - inner ℝ ξ φ / ‖φ‖ ^ 2| ≤ ‖ξ - t • φ‖ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  have hn : 0 < ‖φ‖ := norm_pos_iff.2 hφ
  have h := abs_real_inner_le_norm (ξ - t • φ) φ
  have e : inner ℝ (ξ - t • φ) φ = -(‖φ‖ ^ 2 * (t - inner ℝ ξ φ / ‖φ‖ ^ 2)) := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ‖φ‖ ^ 2)] at h
  refine le_of_mul_le_mul_right ?_ hn
  calc _ = ‖φ‖ ^ 2 * |t - inner ℝ ξ φ / ‖φ‖ ^ 2| := by ring
    _ ≤ _ := h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The moment of a function on the line in the direction of the flow. -/
theorem posMoment_le (β : ℝ) (hβ : 0 < β) (η : Phase V) (u : ℝ → ℂ) :
    ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ β) ^ (2 : ℝ)
        * posMoment β (inner ℝ η.snd η.fst / ‖η.fst‖ ^ 2) u
      ≤ ∫⁻ t, ENNReal.ofReal ((2 * Real.pi * ‖(dualFlow t η).snd‖) ^ β) ^ (2 : ℝ) * ‖u t‖ₑ ^ (2 : ℝ) := by
  have hπ := Real.pi_pos
  rw [posMoment, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun t => ?_
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (abs_nonneg _), mul_assoc (2 * Real.pi)]
  gcongr
  exact norm_mul_abs_sub_le η.fst η.snd t

/-! ### The theorems -/

/-- **Transfer of regularity with an explicit constant.**  For all `α, β > 0` and all
`f ∈ L²(ℝ × V × V)`,
`‖|D_x|^{αβ/(α+β)} f‖ ≤ 2 (8/π)^{β/2} ‖|D_v|^β f‖ + 2 (8/π)^{α/2} ‖|T|^α f‖`. -/
theorem kinetic_transfer {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    xEnergy (α * β / (α + β)) f ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (2 * kap β) * vEnergy β f ^ (1 / 2 : ℝ)
        + ENNReal.ofReal (2 * kap α) * transportEnergy α f ^ (1 / 2 : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨hh, hh2, -⟩ := partialFourier_spec (memLp_alongFlow hf)
  set h := partialFourier (alongFlow f) with hdef
  have hsw : StronglyMeasurable (h ∘ Prod.swap) := hh.comp_measurable measurable_swap
  have hs : MemLp (h ∘ Prod.swap) 2 (volume : Measure (Phase V × ℝ)) :=
    hh2.comp_measurePreserving Measure.measurePreserving_swap
  have hfib := memLp_fibre hsw hs
  set P : Phase V → ℝ≥0∞ := fun η => ∫⁻ t,
    ENNReal.ofReal ((2 * Real.pi * ‖(dualFlow t η).snd‖) ^ β) ^ (2 : ℝ) * ‖h (t, η)‖ₑ ^ (2 : ℝ) with hP
  set Q : Phase V → ℝ≥0∞ := fun η => ∫⁻ τ,
    ENNReal.ofReal (|2 * Real.pi * τ| ^ α) ^ (2 : ℝ) * ‖flowFourier f (η, τ)‖ₑ ^ (2 : ℝ) with hQ
  obtain ⟨hU, -, hUf⟩ := partialFourier_spec hs
  have hPm : Measurable P := by
    have : Measurable fun q : Phase V × ℝ =>
        ENNReal.ofReal ((2 * Real.pi * ‖(dualFlow q.2 q.1).snd‖) ^ β) ^ (2 : ℝ)
          * ‖h (q.2, q.1)‖ₑ ^ (2 : ℝ) := by
      refine Measurable.mul ?_ (hsw.eNorm.pow_const _)
      have h1 : Continuous fun q : Phase V × ℝ => ‖(dualFlow q.2 q.1).snd‖ := by
        unfold dualFlow; fun_prop
      exact (((h1.measurable.const_mul _).pow_const β).ennreal_ofReal).pow_const _
    exact this.lintegral_prod_right'
  have hQm : Measurable Q := by
    have : Measurable fun z : Phase V × ℝ =>
        ENNReal.ofReal (|2 * Real.pi * z.2| ^ α) ^ (2 : ℝ) * ‖flowFourier f z‖ₑ ^ (2 : ℝ) :=
      Measurable.mul (by fun_prop) (hU.eNorm.pow_const _)
    exact this.lintegral_prod_right'
  have hQe : ∀ᵐ η : Phase V, Q η = freqMoment α fun t => h (t, η) := by
    filter_upwards [hUf] with η hη
    refine lintegral_congr_ae ?_
    filter_upwards [hη] with τ hτ
    rw [flowFourier, hτ]
    rfl
  have hv : vEnergy β f = ∫⁻ η, P η :=
    energy_eq hf (w := fun η => ENNReal.ofReal ((2 * Real.pi * ‖η.snd‖) ^ β) ^ (2 : ℝ)) (by fun_prop)
  have ht : transportEnergy α f = ∫⁻ η, Q η := by
    rw [transportEnergy_eq α hf]
    exact (lintegral_congr_ae hQe).symm
  have hx : xEnergy (α * β / (α + β)) f = ∫⁻ η : Phase V,
      ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ (α * β / (α + β))) ^ (2 : ℝ)
        * sqNorm volume fun t => h (t, η) := by
    rw [xEnergy, energy_eq hf
      (w := fun η => ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ (α * β / (α + β))) ^ (2 : ℝ)) (by fun_prop)]
    refine lintegral_congr fun η => ?_
    rw [sqNorm, ← lintegral_const_mul' _ _ (by simp)]
    rfl
  have hsqrt : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hsqrt' : ∀ x : ℝ≥0∞, (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have key : ∀ᵐ η : Phase V, ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ (α * β / (α + β))) ^ (2 : ℝ)
        * sqNorm volume (fun t => h (t, η))
      ≤ ((fun η => ENNReal.ofReal (2 * kap β) * P η ^ (1 / 2 : ℝ))
        + fun η => ENNReal.ofReal (2 * kap α) * Q η ^ (1 / 2 : ℝ)) η ^ (2 : ℝ) := by
    filter_upwards [hfib, hQe] with η h1 h2
    have h3 := uncertainty_additive h1 (b := 2 * Real.pi * ‖η.fst‖)
      (inner ℝ η.snd η.fst / ‖η.fst‖ ^ 2) hα hβ (by positivity)
    have h4 : ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ β) *
        posMoment β (inner ℝ η.snd η.fst / ‖η.fst‖ ^ 2) (fun t => h (t, η)) ^ (1 / 2 : ℝ)
        ≤ P η ^ (1 / 2 : ℝ) := by
      rw [← hsqrt' (ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ β)),
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      exact ENNReal.rpow_le_rpow (posMoment_le β hβ η _) (by norm_num)
    rw [← hsqrt (sqNorm volume fun t => h (t, η)), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine ENNReal.rpow_le_rpow (h3.trans ?_) (by norm_num)
    have e1 : ∀ (c : ℝ) (x : ℝ≥0∞), ENNReal.ofReal (2 * c) * x = 2 * (ENNReal.ofReal c * x) := fun c x => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
    change _ ≤ ENNReal.ofReal (2 * kap β) * P η ^ (1 / 2 : ℝ) + ENNReal.ofReal (2 * kap α) * Q η ^ (1 / 2 : ℝ)
    rw [h2, e1, e1, ← mul_add]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h4) le_rfl)
  have hpull : ∀ (c : ℝ) (R : Phase V → ℝ≥0∞),
      (∫⁻ η, (ENNReal.ofReal c * R η ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        = ENNReal.ofReal c * (∫⁻ η, R η) ^ (1 / 2 : ℝ) := fun c R => by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num), hsqrt]
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsqrt']
  rw [hx, hv, ht, ← hpull, ← hpull]
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae key) (by norm_num)).trans ?_
  exact ENNReal.lintegral_Lp_add_le ((hPm.pow_const _).const_mul _).aemeasurable
    ((hQm.pow_const _).const_mul _).aemeasurable (by norm_num)

/-- **Transfer of regularity for `α = β = 1` with constant one**:
`‖|D_x|^{1/2} f‖² ≤ ‖|D_v| f‖² + ‖T f‖²` for all `f ∈ L²(ℝ × V × V)`. -/
theorem kinetic_transfer_one {f : ℝ × Phase V → ℂ} (hf : MemLp f 2 volume) :
    xEnergy (1 / 2) f ≤ vEnergy 1 f + transportEnergy 1 f := by
  have hπ := Real.pi_pos
  obtain ⟨hh, hh2, -⟩ := partialFourier_spec (memLp_alongFlow hf)
  set h := partialFourier (alongFlow f) with hdef
  have hsw : StronglyMeasurable (h ∘ Prod.swap) := hh.comp_measurable measurable_swap
  have hs : MemLp (h ∘ Prod.swap) 2 (volume : Measure (Phase V × ℝ)) :=
    hh2.comp_measurePreserving Measure.measurePreserving_swap
  have hPm : Measurable fun η : Phase V => ∫⁻ t,
      ENNReal.ofReal ((2 * Real.pi * ‖(dualFlow t η).snd‖) ^ (1 : ℝ)) ^ (2 : ℝ)
        * ‖h (t, η)‖ₑ ^ (2 : ℝ) := by
    have : Measurable fun q : Phase V × ℝ =>
        ENNReal.ofReal ((2 * Real.pi * ‖(dualFlow q.2 q.1).snd‖) ^ (1 : ℝ)) ^ (2 : ℝ)
          * ‖h (q.2, q.1)‖ₑ ^ (2 : ℝ) := by
      refine Measurable.mul ?_ (hsw.eNorm.pow_const _)
      have h1 : Continuous fun q : Phase V × ℝ => ‖(dualFlow q.2 q.1).snd‖ := by
        unfold dualFlow; fun_prop
      exact (((h1.measurable.const_mul _).pow_const 1).ennreal_ofReal).pow_const _
    exact this.lintegral_prod_right'
  rw [transportEnergy_eq 1 hf, xEnergy, energy_eq hf
      (w := fun η => ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) (by fun_prop),
    vEnergy, energy_eq hf
      (w := fun η => ENNReal.ofReal ((2 * Real.pi * ‖η.snd‖) ^ (1 : ℝ)) ^ (2 : ℝ)) (by fun_prop),
    ← lintegral_add_left hPm]
  refine lintegral_mono_ae ?_
  filter_upwards [memLp_fibre hsw hs] with η h1
  have h3 := heisenberg_additive h1 (inner ℝ η.snd η.fst / ‖η.fst‖ ^ 2)
    (b := 2 * Real.pi * ‖η.fst‖) (by positivity)
  have h4 := posMoment_le 1 one_pos η fun t => h (t, η)
  rw [Real.rpow_one] at h4
  calc _ = ENNReal.ofReal (2 * Real.pi * ‖η.fst‖) * sqNorm volume fun t => h (t, η) := by
        rw [sqNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t => ?_
        have e : ENNReal.ofReal ((2 * Real.pi * ‖η.fst‖) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
            = ENNReal.ofReal (2 * Real.pi * ‖η.fst‖) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
        exact congrArg (· * ‖h (t, η)‖ₑ ^ (2 : ℝ)) e
    _ ≤ _ := h3
    _ ≤ _ := add_le_add h4 le_rfl

end StrongMaximalAndKinetic
