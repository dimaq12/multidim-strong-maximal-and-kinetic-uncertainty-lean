import Mathlib

/-!
# The strong maximal operator and the rectangular `A_p` characteristic

Boxes are the products of `n` bounded closed intervals of positive length, and the measure is Lebesgue
measure on `Fin n → ℝ`.  All quantities take values in `[0, ∞]`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace StrongMaximalAndKinetic

variable {n : ℕ}

/-- The strong maximal function: the supremum of the averages of `|f|` over all axis-parallel boxes
which contain `x`. -/
noncomputable def strongMaximal (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (a : Fin n → ℝ) (b : Fin n → ℝ) (_ : ∀ i, a i < b i) (_ : x ∈ Icc a b), ⨍⁻ y in Icc a b, ‖f y‖ₑ

/-- The rectangular `A_p` characteristic
`sup_R ⟨w⟩_R ⟨w^{-1/(p-1)}⟩_R^{p-1}` over all axis-parallel boxes `R`. The power of `w` is taken in
`[0, ∞]`, so that it is `∞` at the zeros of `w`. -/
noncomputable def strongAp (p : ℝ) (w : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (a : Fin n → ℝ) (b : Fin n → ℝ) (_ : ∀ i, a i < b i),
    (⨍⁻ x in Icc a b, ENNReal.ofReal (w x)) *
      (⨍⁻ x in Icc a b, ENNReal.ofReal (w x) ^ (-1 / (p - 1))) ^ (p - 1)

/-- The norm of `L^p(w)`, for functions with values in `[0, ∞]`. -/
noncomputable def weightedNorm (p : ℝ) (w : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p * ENNReal.ofReal (w x)) ^ (1 / p)

/-- The norm of the strong maximal operator on `L^p(w)`. -/
noncomputable def strongMaximalNorm (p : ℝ) (w : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (f : (Fin n → ℝ) → ℝ) (_ : Measurable f) (_ : weightedNorm p w (fun x => ‖f x‖ₑ) ≤ 1),
    weightedNorm p w (strongMaximal f)

/-- Every constant in a norm inequality dominates the operator norm. -/
theorem strongMaximalNorm_le {p : ℝ} {w : (Fin n → ℝ) → ℝ} {C : ℝ≥0∞}
    (h : ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
      weightedNorm p w (strongMaximal f) ≤ C * weightedNorm p w fun x => ‖f x‖ₑ) :
    strongMaximalNorm p w ≤ C := by
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun h1 => (h f hf).trans ?_
  calc C * _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

theorem volume_box {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    volume (Icc a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => (sub_pos.2 (hab i)).le]

/-- The constant weight has characteristic one. -/
theorem strongAp_one {p : ℝ} : strongAp p (fun _ : Fin n → ℝ => 1) = 1 := by
  have key : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
      (⨍⁻ _x in Icc a b, ENNReal.ofReal 1) *
        (⨍⁻ _x in Icc a b, ENNReal.ofReal 1 ^ (-1 / (p - 1))) ^ (p - 1) = 1 := by
    intro a b hab
    have h0 : volume (Icc a b) ≠ 0 := by
      rw [volume_box hab]
      exact (ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => sub_pos.2 (hab i))).ne'
    have h1 : volume (Icc a b) ≠ ⊤ := by rw [volume_box hab]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_one, ENNReal.one_rpow, setLAverage_const h0 h1, ENNReal.one_rpow, one_mul]
  refine le_antisymm (iSup_le fun a => iSup_le fun b => iSup_le fun hab => (key a b hab).le) ?_
  have hab : ∀ i : Fin n, (0 : Fin n → ℝ) i < (1 : Fin n → ℝ) i := fun _ => zero_lt_one
  rw [← key 0 1 hab]
  exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le hab le_rfl))

/-- A function which is positive on a part of positive measure of some box and vanishes (or is negative)
on another part of positive measure has infinite characteristic. -/
theorem strongAp_eq_top {p : ℝ} (hp : 1 < p) {w : (Fin n → ℝ) → ℝ} (hw : Measurable w)
    {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (h0 : volume (Icc a b ∩ {x | w x ≤ 0}) ≠ 0)
    (h1 : volume (Icc a b ∩ {x | 0 < w x}) ≠ 0) : strongAp p w = ⊤ := by
  have hp' : 0 < p - 1 := sub_pos.2 hp
  have hneg : -1 / (p - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hp'
  have hv : volume (Icc a b) ≠ ⊤ := by rw [volume_box hab]; exact ENNReal.ofReal_ne_top
  have hm : Measurable fun x => ENNReal.ofReal (w x) := hw.ennreal_ofReal
  have e0 : MeasurableSet {x | w x ≤ 0} := measurableSet_le hw measurable_const
  have e1 : MeasurableSet {x | 0 < w x} := measurableSet_lt measurable_const hw
  have i1 : ∫⁻ x in Icc a b, ENNReal.ofReal (w x) ≠ 0 := by
    intro h
    rw [lintegral_eq_zero_iff hm, Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at h
    refine h1 (measure_mono_null ?_ h)
    rintro x ⟨hx, hx'⟩
    exact ⟨by simpa using hx', hx⟩
  have i2 : ∫⁻ x in Icc a b, ENNReal.ofReal (w x) ^ (-1 / (p - 1)) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _x in Icc a b ∩ {x | w x ≤ 0}, ⊤ := by
          rw [setLIntegral_const, ENNReal.top_mul h0]
      _ = ∫⁻ x in Icc a b ∩ {x | w x ≤ 0}, ENNReal.ofReal (w x) ^ (-1 / (p - 1)) := by
          refine setLIntegral_congr_fun (measurableSet_Icc.inter e0) fun x hx => ?_
          have hx' : w x ≤ 0 := hx.2
          simp only [ENNReal.ofReal_of_nonpos hx', ENNReal.zero_rpow_of_neg hneg]
      _ ≤ _ := lintegral_mono_set inter_subset_left
  refine top_unique (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab ?_)))
  rw [setLAverage_eq, setLAverage_eq, i2, ENNReal.top_div_of_ne_top hv, ENNReal.top_rpow_of_pos hp',
    ENNReal.mul_top (ENNReal.div_ne_zero.2 ⟨i1, hv⟩)]

/-- The strong maximal function dominates the average over every box which contains the point. -/
theorem laverage_le_strongMaximal (f : (Fin n → ℝ) → ℝ) {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hx : x ∈ Icc a b) : ⨍⁻ y in Icc a b, ‖f y‖ₑ ≤ strongMaximal f x :=
  le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hx le_rfl)))

end StrongMaximalAndKinetic
