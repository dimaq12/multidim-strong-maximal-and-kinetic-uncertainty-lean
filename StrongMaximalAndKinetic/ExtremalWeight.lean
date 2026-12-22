import StrongMaximalAndKinetic.MassRecurrence
import StrongMaximalAndKinetic.LatticeCount
import StrongMaximalAndKinetic.IntervalPartition
import StrongMaximalAndKinetic.StrongMaximal

/-!
# The extremal weights

The density `σ` has the mass `m(u)` on the cell with multi-index `u`, and `w = σ^{-(p-1)}`.  The weight is
defined on the whole space through the reflection `tri`.  We estimate its rectangular `A_p`
characteristic from above and from below, and the norm of the strong maximal operator from below.
-/

open MeasureTheory Set
open scoped ENNReal

namespace StrongMaximalAndKinetic

variable {n : ℕ}

/-- The multi-index of the cell which contains the reflection of `x`. -/
noncomputable def idxv (D : ℕ) (x : Fin n → ℝ) : Fin n → ℕ := fun i => idx D (x i)

theorem measurable_idxv (D : ℕ) : Measurable (idxv (n := n) D) :=
  measurable_pi_iff.2 fun i => (measurable_idx D).comp (measurable_pi_apply i)

/-- The density `σ` as a function of the multi-index; the measure of the cell is taken in units of the
measure of the smallest cell. -/
noncomputable def sigmaVal (θ : ℝ) (u : Fin n → ℕ) : ℝ := cellMass θ u / ∏ i, len (u i)

/-- The weight `w = σ^{-(p-1)}` as a function of the multi-index. -/
noncomputable def weightVal (p θ : ℝ) (u : Fin n → ℕ) : ℝ := sigmaVal θ u ^ (-(p - 1))

/-- The weight on `ℝⁿ`. -/
noncomputable def extremalWeight (p θ : ℝ) (D : ℕ) (x : Fin n → ℝ) : ℝ := weightVal p θ (idxv D x)

theorem lenProd_pos (u : Fin n → ℕ) : 0 < ∏ i, len (u i) := Finset.prod_pos fun _ _ => len_pos _

theorem sigmaVal_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (u : Fin n → ℕ) : 0 < sigmaVal θ u :=
  div_pos (cellMass_pos h0 h1 u) (lenProd_pos u)

theorem weightVal_pos {p θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (u : Fin n → ℕ) : 0 < weightVal p θ u :=
  Real.rpow_pos_of_pos (sigmaVal_pos h0 h1 u) _

theorem extremalWeight_pos {p θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (D : ℕ) (x : Fin n → ℝ) :
    0 < extremalWeight p θ D x := weightVal_pos h0 h1 _

theorem measurable_extremalWeight (p θ : ℝ) (D : ℕ) : Measurable (extremalWeight (n := n) p θ D) :=
  (measurable_of_countable (weightVal p θ)).comp (measurable_idxv D)

theorem extremalWeight_dual {p θ : ℝ} (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) (D : ℕ) (x : Fin n → ℝ) :
    extremalWeight p θ D x ^ (-1 / (p - 1)) = sigmaVal θ (idxv D x) := by
  have hp' : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [extremalWeight, weightVal, ← Real.rpow_mul (sigmaVal_pos h0 h1 _).le,
    show -(p - 1) * (-1 / (p - 1)) = 1 by field_simp, Real.rpow_one]

/-- The dual weight, with the power taken in `[0, ∞]`. -/
theorem ofReal_extremalWeight_dual {p θ : ℝ} (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) (D : ℕ)
    (x : Fin n → ℝ) :
    ENNReal.ofReal (extremalWeight p θ D x) ^ (-1 / (p - 1)) =
      ENNReal.ofReal (sigmaVal θ (idxv D x)) := by
  rw [ENNReal.ofReal_rpow_of_pos (extremalWeight_pos h0 h1 D x), extremalWeight_dual hp h0 h1]

/-! ### Averages over boxes -/

theorem lintegral_idxv (D : ℕ) (G : (Fin n → ℕ) → ℝ≥0∞) (R : Set (Fin n → ℝ)) :
    ∫⁻ x in R, G (idxv D x)
      = ∑ u ∈ Fintype.piFinset fun _ : Fin n => Finset.range (D + 1),
          G u * volume (R ∩ {x | idxv D x = u}) := by
  have hm : ∀ u : Fin n → ℕ, MeasurableSet {x | idxv D x = u} := fun u =>
    measurable_idxv D (measurableSet_singleton u)
  have h : ∀ x : Fin n → ℝ, G (idxv D x)
      = ∑ u ∈ Fintype.piFinset fun _ : Fin n => Finset.range (D + 1),
          {x | idxv D x = u}.indicator (fun _ => G u) x := fun x => by
    rw [Finset.sum_eq_single (idxv D x)]
    · simp
    · intro u _ hu
      exact indicator_of_notMem (fun h : idxv D x = u => hu h.symm) _
    · intro h
      refine absurd (Fintype.mem_piFinset.2 fun i => ?_) h
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (idx_le D _))
  simp_rw [h]
  rw [lintegral_finsetSum _ fun u _ => measurable_const.indicator (hm u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lintegral_indicator_const (hm u), Measure.restrict_apply (hm u), inter_comm]

/-- **Upper bound for averages.**  For every box there is an anchored box, given by a multi-index `r`,
such that averages over the box of nonnegative functions which depend only on the cell are bounded by
`8^n` times the average over the anchored box. -/
theorem laverage_box_le (D : ℕ) {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ∃ r : Fin n → ℕ, (∀ i, r i ≤ D) ∧ ∀ G : (Fin n → ℕ) → ℝ, (∀ u, 0 ≤ G u) →
      ⨍⁻ x in Icc a b, ENNReal.ofReal (G (idxv D x))
        ≤ ENNReal.ofReal (8 ^ n * ∑ u ∈ below r, G u * ∏ i, ker (r i) (u i)) := by
  choose r hrD hr using fun i => exists_anchored D (hab i)
  refine ⟨r, hrD, fun G hG => ?_⟩
  have hV : 0 < ∏ i, (b i - a i) := Finset.prod_pos fun i _ => sub_pos.2 (hab i)
  have hvol : ∀ u : Fin n → ℕ, volume (Icc a b ∩ {x | idxv D x = u})
      ≤ ENNReal.ofReal (8 ^ n * (∏ i, (b i - a i)) * ∏ i, ker (r i) (u i)) := fun u => by
    have hs : Icc a b ∩ {x | idxv D x = u}
        = Set.pi univ fun i => Icc (a i) (b i) ∩ {t | idx D t = u i} := by
      ext x
      simp only [mem_inter_iff, mem_Icc, Pi.le_def, mem_ofPred_eq, funext_iff, idxv, mem_pi, mem_univ,
        true_implies]
      exact ⟨fun h i => ⟨⟨h.1.1 i, h.1.2 i⟩, h.2 i⟩, fun h => ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2⟩,
        fun i => (h i).2⟩⟩
    rw [hs, volume_pi_pi]
    calc ∏ i, volume (Icc (a i) (b i) ∩ {t | idx D t = u i})
        ≤ ∏ i, ENNReal.ofReal (8 * (b i - a i) * ker (r i) (u i)) :=
          Finset.prod_le_prod fun i _ => hr i (u i)
      _ = ENNReal.ofReal (∏ i, (8 * (b i - a i) * ker (r i) (u i))) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (by norm_num) (sub_pos.2 (hab i)).le) (ker_nonneg _ _)).symm
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
  have hk : ∀ u : Fin n → ℕ, 0 ≤ ∏ i, ker (r i) (u i) := fun u =>
    Finset.prod_nonneg fun i _ => ker_nonneg _ _
  have hsum : ∑ u ∈ Fintype.piFinset fun _ : Fin n => Finset.range (D + 1), G u * ∏ i, ker (r i) (u i)
      = ∑ u ∈ below r, G u * ∏ i, ker (r i) (u i) := by
    refine (Finset.sum_subset (fun u hu => ?_) fun u _ hu => ?_).symm
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
      have h1 := mem_below.1 hu i
      have h2 := hrD i
      omega
    · obtain ⟨i, hi⟩ : ∃ i, r i < u i := by
        by_contra hc
        push Not at hc
        exact hu (mem_below.2 hc)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ker, not_le.2 hi]), mul_zero]
  rw [setLAverage_eq, volume_box hab]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ => mul_nonneg (hG u) (hk u)))]
  rw [lintegral_idxv D fun u => ENNReal.ofReal (G u)]
  calc _ ≤ ∑ u ∈ Fintype.piFinset fun _ : Fin n => Finset.range (D + 1),
          ENNReal.ofReal (G u * (8 ^ n * (∏ i, (b i - a i)) * ∏ i, ker (r i) (u i))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [ENNReal.ofReal_mul (hG u)]
        gcongr
        exact hvol u
    _ = ENNReal.ofReal (∑ u ∈ Fintype.piFinset fun _ : Fin n => Finset.range (D + 1),
          G u * (8 ^ n * (∏ i, (b i - a i)) * ∏ i, ker (r i) (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (hG u)
          (mul_nonneg (mul_nonneg (by positivity) hV.le) (hk u))).symm
    _ = _ := by
        congr 1
        rw [← hsum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring

/-- The cell with multi-index `u`. -/
noncomputable def cell (D : ℕ) (u : Fin n → ℕ) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Ico (lo (u i) / 2 ^ D) (2 ^ u i / 2 ^ D)

/-- The upper corner of the anchored box with multi-index `r`. -/
noncomputable def corner (D : ℕ) (r : Fin n → ℕ) : Fin n → ℝ := fun i => 2 ^ r i / 2 ^ D

theorem measurableSet_cell (D : ℕ) (u : Fin n → ℕ) : MeasurableSet (cell D u) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem idxv_of_mem_cell {D : ℕ} {u : Fin n → ℕ} (hu : ∀ i, u i ≤ D) {x : Fin n → ℝ}
    (hx : x ∈ cell D u) : idxv D x = u :=
  funext fun i => idx_of_mem (hu i) (hx i (mem_univ i)).1 (hx i (mem_univ i)).2

theorem volume_cell (D : ℕ) (u : Fin n → ℕ) :
    volume (cell D u) = ENNReal.ofReal ((∏ i, len (u i)) / (2 ^ D) ^ n) := by
  rw [cell, volume_pi_pi]
  simp only [Real.volume_Ico, ← sub_div, two_pow_sub_lo]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (div_nonneg (len_pos _).le (by positivity)),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem corner_pos (D : ℕ) (r : Fin n → ℕ) (i : Fin n) : (0 : Fin n → ℝ) i < corner D r i := by
  unfold corner; simp only [Pi.zero_apply]; positivity

theorem volume_anchored (D : ℕ) (r : Fin n → ℕ) :
    volume (Icc 0 (corner D r)) = ENNReal.ofReal ((∏ i, (2 : ℝ) ^ r i) / (2 ^ D) ^ n) := by
  rw [volume_box (corner_pos D r)]
  simp only [corner, Pi.zero_apply, sub_zero]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cell_subset (D : ℕ) {u r : Fin n → ℕ} (h : ∀ i, u i ≤ r i) : cell D u ⊆ Icc 0 (corner D r) := by
  intro x hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact le_trans (div_nonneg (lo_nonneg _) (by positivity)) (hx i (mem_univ i)).1
  · refine (hx i (mem_univ i)).2.le.trans ?_
    unfold corner
    have := h i
    gcongr
    norm_num

/-- **Lower bound for averages** over anchored boxes by the contribution of one cell. -/
theorem laverage_anchored_ge (D : ℕ) {u r : Fin n → ℕ} (h : ∀ i, u i ≤ r i)
    {F : (Fin n → ℝ) → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ x ∈ cell D u, ENNReal.ofReal c ≤ F x) :
    ENNReal.ofReal (c * ((∏ i, len (u i)) / ∏ i, (2 : ℝ) ^ r i)) ≤ ⨍⁻ x in Icc 0 (corner D r), F x := by
  have hN : 0 < ∏ i, (2 : ℝ) ^ r i := Finset.prod_pos fun i _ => by positivity
  have h2 : (0 : ℝ) < (2 ^ D) ^ n := by positivity
  rw [setLAverage_eq, volume_anchored, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 (div_pos hN h2)).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (mul_nonneg hc (div_nonneg (lenProd_pos u).le hN.le))]
  calc _ = ENNReal.ofReal c * volume (cell D u) := by
        rw [volume_cell, ← ENNReal.ofReal_mul hc]
        congr 1
        field_simp
    _ = ∫⁻ _x in cell D u, ENNReal.ofReal c := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in cell D u, F x := setLIntegral_mono' (measurableSet_cell D u) hF
    _ ≤ _ := lintegral_mono_set (cell_subset D h)

/-! ### The characteristic of the weight -/

theorem ker_prod {r u : Fin n → ℕ} (h : ∀ i, u i ≤ r i) :
    ∏ i, ker (r i) (u i) = (∏ i, len (u i)) / ∏ i, (2 : ℝ) ^ r i := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp [ker, h i]

theorem ker_prod_le {r u : Fin n → ℕ} (h : ∀ i, u i ≤ r i) :
    ∏ i, ker (r i) (u i) ≤ (1 / 2 : ℝ) ^ (∑ i, (r i - u i)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ker_nonneg _ _) fun i _ => ?_
  have h1 : (2 : ℝ) ^ r i = 2 ^ (r i - u i) * 2 ^ u i := by rw [← pow_add, Nat.sub_add_cancel (h i)]
  simp only [ker, h i, ite_true]
  rw [div_le_iff₀ (by positivity), h1, ← mul_assoc, ← mul_pow]
  norm_num
  exact len_le _

theorem sum_half_pow_le (r : Fin n → ℕ) :
    ∑ u ∈ below r, (1 / 2 : ℝ) ^ (∑ i, (r i - u i)) ≤ 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  unfold below
  rw [← Finset.prod_univ_sum (fun i => Finset.range (r i + 1)) (fun i j => (1 / 2 : ℝ) ^ (r i - j))]
  calc _ ≤ ∏ _i : Fin n, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => by positivity) fun i _ => ?_
        have h := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (r i + 1)
        have h2 : ∑ j ∈ Finset.range (r i + 1), (1 / 2 : ℝ) ^ (r i - j)
            = ∑ j ∈ Finset.range (r i + 1), (1 / 2 : ℝ) ^ j := by
          rw [← h]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
        rw [h2]
        have h3 := Summable.sum_le_tsum (Finset.range (r i + 1)) (fun j _ => by positivity)
          (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h3
        norm_num at h3 ⊢
        exact h3
    _ = 2 ^ n := by simp

/-- The estimate over anchored boxes. -/
theorem anchored_estimate {p θ : ℝ} (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ}
    (hD : θ * (1 + D : ℝ) ^ (n - 1) ≤ 1 / 3) {r : Fin n → ℕ} (hr : ∀ i, r i ≤ D) :
    (∑ u ∈ below r, weightVal p θ u * ∏ i, ker (r i) (u i)) *
        (∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i)) ^ (p - 1)
      ≤ 2 ^ n * θ ^ (-(p - 1)) := by
  have hp' : 0 < p - 1 := sub_pos.2 hp
  set N : ℝ := ∏ i, (2 : ℝ) ^ r i with hN
  have hN0 : 0 < N := Finset.prod_pos fun i _ => by positivity
  have hS := cumMass_pos h0 h1 r
  have hσ : ∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i) = cumMass θ r / N := by
    rw [← sum_cellMass h0 h1 r, Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ker_prod (mem_below.1 hu), sigmaVal]
    exact div_mul_div_cancel₀ (lenProd_pos u).ne'
  rw [hσ, Finset.sum_mul]
  calc _ ≤ ∑ u ∈ below r, θ ^ (-(p - 1)) * (1 / 2 : ℝ) ^ (∑ i, (r i - u i)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hur := mem_below.1 hu
        set e := ∑ i, (r i - u i) with he
        have hl := lenProd_pos u
        have hm := cellMass_pos h0 h1 u
        have hK := ker_prod_le hur
        have hKe : ∏ i, ker (r i) (u i) = (∏ i, len (u i)) / N := ker_prod hur
        have hK0 : 0 < ∏ i, ker (r i) (u i) := by rw [hKe]; exact div_pos hl hN0
        have hg := cumMass_growth h0 h1 hD e r hr hur rfl
        have hx : (∏ i, ker (r i) (u i)) * (cumMass θ r / cellMass θ u) ≤ θ⁻¹ := by
          have h2 : cumMass θ r / cellMass θ u ≤ (3 / 2) ^ e * θ⁻¹ := by
            rw [div_le_iff₀ hm]
            calc cumMass θ r ≤ (3 / 2) ^ e * cumMass θ u := hg
              _ = (3 / 2) ^ e * θ⁻¹ * (θ * cumMass θ u) := by field_simp
              _ ≤ _ := by
                  gcongr
                  exact theta_cumMass_le_cellMass h0 h1 u
          calc _ ≤ (1 / 2 : ℝ) ^ e * ((3 / 2) ^ e * θ⁻¹) :=
                mul_le_mul hK h2 (div_pos hS hm).le (by positivity)
            _ = (3 / 4) ^ e * θ⁻¹ := by rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ 1 * θ⁻¹ := by
                gcongr
                exact pow_le_one₀ (by norm_num) (by norm_num)
            _ = θ⁻¹ := one_mul _
        have hw : weightVal p θ u * (cumMass θ r / N) ^ (p - 1)
            = ((∏ i, ker (r i) (u i)) * (cumMass θ r / cellMass θ u)) ^ (p - 1) := by
          rw [weightVal, Real.rpow_neg (sigmaVal_pos h0 h1 u).le,
            ← Real.inv_rpow (sigmaVal_pos h0 h1 u).le,
            ← Real.mul_rpow (inv_nonneg.2 (sigmaVal_pos h0 h1 u).le) (div_pos hS hN0).le]
          congr 1
          rw [hKe, sigmaVal]
          field_simp
        calc _ = weightVal p θ u * (cumMass θ r / N) ^ (p - 1) * ∏ i, ker (r i) (u i) := by ring
          _ ≤ (θ⁻¹) ^ (p - 1) * (1 / 2 : ℝ) ^ e := by
              rw [hw]
              refine mul_le_mul (Real.rpow_le_rpow ?_ hx hp'.le) hK hK0.le (by positivity)
              exact mul_nonneg hK0.le (div_pos hS hm).le
          _ = _ := by rw [Real.inv_rpow h0.le, Real.rpow_neg h0.le]
    _ = θ ^ (-(p - 1)) * ∑ u ∈ below r, (1 / 2 : ℝ) ^ (∑ i, (r i - u i)) := by rw [Finset.mul_sum]
    _ ≤ θ ^ (-(p - 1)) * 2 ^ n := by
        gcongr
        exact sum_half_pow_le r
    _ = _ := mul_comm _ _

/-- **Upper bound for the characteristic**, over all boxes in `ℝⁿ`. -/
theorem strongAp_extremalWeight_le {p θ : ℝ} (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ}
    (hD : θ * (1 + D : ℝ) ^ (n - 1) ≤ 1 / 3) :
    strongAp p (extremalWeight (n := n) p θ D)
      ≤ ENNReal.ofReal (((8 : ℝ) ^ n) ^ p * 2 ^ n * θ ^ (-(p - 1))) := by
  have hp' : 0 < p - 1 := sub_pos.2 hp
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  obtain ⟨r, hrD, hr⟩ := laverage_box_le D hab
  have hw := hr (weightVal p θ) fun u => (weightVal_pos h0 h1 u).le
  have hs := hr (sigmaVal θ) fun u => (sigmaVal_pos h0 h1 u).le
  have hk : ∀ u : Fin n → ℕ, 0 ≤ ∏ i, ker (r i) (u i) := fun u =>
    Finset.prod_nonneg fun i _ => ker_nonneg _ _
  have hA : 0 ≤ ∑ u ∈ below r, weightVal p θ u * ∏ i, ker (r i) (u i) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (weightVal_pos h0 h1 u).le (hk u)
  have hB : 0 ≤ ∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (sigmaVal_pos h0 h1 u).le (hk u)
  simp_rw [ofReal_extremalWeight_dual hp h0 h1]
  calc _ ≤ ENNReal.ofReal (8 ^ n * ∑ u ∈ below r, weightVal p θ u * ∏ i, ker (r i) (u i)) *
          ENNReal.ofReal (8 ^ n * ∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i)) ^ (p - 1) :=
        mul_le_mul' hw (ENNReal.rpow_le_rpow hs hp'.le)
    _ = ENNReal.ofReal ((8 ^ n * ∑ u ∈ below r, weightVal p θ u * ∏ i, ker (r i) (u i)) *
          (8 ^ n * ∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i)) ^ (p - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'.le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) hB]
        have h8 : ((8 : ℝ) ^ n) ^ p = 8 ^ n * (8 ^ n) ^ (p - 1) := by
          rw [← Real.rpow_one_add' (by positivity) (by linarith)]
          congr 1; ring
        rw [h8]
        calc _ = 8 ^ n * ((8 : ℝ) ^ n) ^ (p - 1) *
              ((∑ u ∈ below r, weightVal p θ u * ∏ i, ker (r i) (u i)) *
                (∑ u ∈ below r, sigmaVal θ u * ∏ i, ker (r i) (u i)) ^ (p - 1)) := by ring
          _ ≤ 8 ^ n * ((8 : ℝ) ^ n) ^ (p - 1) * (2 ^ n * θ ^ (-(p - 1))) := by
              exact mul_le_mul_of_nonneg_left (anchored_estimate hp h0 h1 hD hrD) (by positivity)
          _ = _ := by ring

/-- **Lower bound for the characteristic.** -/
theorem le_strongAp_extremalWeight {p θ : ℝ} (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ} (hn : 1 ≤ n)
    (hD1 : 1 ≤ D) (hD : θ * (1 + D : ℝ) ^ (n - 1) ≤ 1 / 3) :
    ENNReal.ofReal ((4 : ℝ) ^ (-p) * θ ^ (-(p - 1))) ≤ strongAp p (extremalWeight (n := n) p θ D) := by
  have hp' : 0 < p - 1 := sub_pos.2 hp
  let l : Fin n := ⟨0, hn⟩
  set e : Fin n → ℕ := Function.update 0 l ((0 : Fin n → ℕ) l + 1) with he
  have hel : e l = 1 := by simp [he]
  have hei : ∀ i, i ≠ l → e i = 0 := fun i hi => by simp [he, hi]
  have heD : ∀ i, e i ≤ D := fun i => by
    by_cases hi : i = l
    · rw [hi, hel]; exact hD1
    · rw [hei i hi]; exact Nat.zero_le _
  have he0 : e ≠ 0 := fun h => by rw [h] at hel; simp at hel
  have hlen : ∏ i, len (e i) = 1 := Finset.prod_eq_one fun i _ => by
    by_cases hi : i = l
    · rw [hi, hel]; simp [len]
    · rw [hei i hi]; simp [len]
  have hpow : ∏ i, (2 : ℝ) ^ e i = 2 := by
    rw [Finset.prod_eq_single l (fun i _ hi => by rw [hei i hi, pow_zero]) (by simp), hel, pow_one]
  have hm : cellMass θ e ≤ 2 * θ := by
    have := cumMass_step_le h0 h1 hD 0 (fun i => Nat.zero_le _) l
    rw [cumMass_zero h0 h1] at this
    simp only [cellMass, he0, ite_false]
    nlinarith
  have hm0 := cellMass_pos h0 h1 e
  have hσe : sigmaVal θ e = cellMass θ e := by rw [sigmaVal, hlen, div_one]
  have hσ0 : sigmaVal θ (0 : Fin n → ℕ) = 1 := by simp [sigmaVal, cellMass, len]
  have hw := laverage_anchored_ge D (u := e) (r := e) (fun _ => le_rfl)
    (F := fun x => ENNReal.ofReal (extremalWeight p θ D x)) (weightVal_pos (p := p) h0 h1 e).le
    fun x hx => by rw [extremalWeight, idxv_of_mem_cell heD hx]
  have hs := laverage_anchored_ge D (u := 0) (r := e) (fun _ => Nat.zero_le _)
    (F := fun x => ENNReal.ofReal (extremalWeight p θ D x) ^ (-1 / (p - 1))) (zero_le_one' ℝ)
    fun x hx => by
      rw [ofReal_extremalWeight_dual hp h0 h1, idxv_of_mem_cell (u := 0) (fun _ => Nat.zero_le _) hx, hσ0]
  have hlen0 : ∏ i : Fin n, len ((0 : Fin n → ℕ) i) = 1 := by simp [len]
  rw [hlen, hpow] at hw
  rw [hlen0, hpow] at hs
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (corner D e) (le_iSup_of_le (corner_pos D e)
    (mul_le_mul' hw (ENNReal.rpow_le_rpow hs hp'.le)))))
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp'.le,
    ← ENNReal.ofReal_mul (mul_nonneg (weightVal_pos h0 h1 e).le (by norm_num))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW : (2 * θ) ^ (-(p - 1)) ≤ weightVal p θ e := by
    rw [weightVal, hσe]
    exact Real.rpow_le_rpow_of_nonpos hm0 hm (by linarith)
  have h2θ : (2 * θ) ^ (-(p - 1)) = 2 ^ (-(p - 1)) * θ ^ (-(p - 1)) :=
    Real.mul_rpow (by norm_num) h0.le
  have hhalf : (1 * (1 / 2) : ℝ) ^ (p - 1) = 2 ^ (-(p - 1)) := by
    rw [one_mul, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have h4 : (4 : ℝ) ^ (-p) = 2 ^ (-p) * 2 ^ (-p) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2p : (2 : ℝ) ^ (-p) = 2 ^ (-(p - 1)) * (1 / 2) := by
    rw [show -p = -(p - 1) + (-1) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; norm_num
  have h21 : (2 : ℝ) ^ (-p) ≤ 2 ^ (-(p - 1)) := by
    rw [h2p]
    have : (0 : ℝ) < 2 ^ (-(p - 1)) := by positivity
    linarith
  rw [hhalf]
  calc (4 : ℝ) ^ (-p) * θ ^ (-(p - 1)) = 2 ^ (-p) * (2 ^ (-p) * θ ^ (-(p - 1))) := by rw [h4]; ring
    _ ≤ 2 ^ (-(p - 1)) * (2 ^ (-p) * θ ^ (-(p - 1))) := by gcongr
    _ = (2 * θ) ^ (-(p - 1)) * (1 / 2) * 2 ^ (-(p - 1)) := by rw [h2θ, h2p]; ring
    _ ≤ _ := by gcongr

/-! ### The strong maximal operator -/

/-- **Lower bound for the norm** in terms of the number of lattice points in the hyperbolic region. -/
theorem le_strongMaximalNorm {p θ : ℝ} (hn : 1 ≤ n) (hp : 1 < p) (h0 : 0 < θ) (h1 : θ < 1) {D M : ℕ}
    (hM : θ * 2 ^ n * M ≤ 1 / 2) :
    ENNReal.ofReal (((hyperbolic n D M).card * (((2 : ℝ) ^ n) ^ (-p) * (2 * θ) ^ (-(p - 1)))) ^ (1 / p))
      ≤ strongMaximalNorm p (extremalWeight (n := n) p θ D) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp' : 0 < p - 1 := sub_pos.2 hp
  set V : ℝ := (2 ^ D) ^ n with hV
  have hV0 : 0 < V := by positivity
  set c : ℝ := V ^ (1 / p) with hc
  have hc0 : 0 < c := by positivity
  have hcp : c ^ p = V := by rw [hc, ← Real.rpow_mul hV0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  set f : (Fin n → ℝ) → ℝ := (cell D 0).indicator fun _ => c with hf
  have hfm : Measurable f := measurable_const.indicator (measurableSet_cell D 0)
  have hlen0 : ∏ i : Fin n, len ((0 : Fin n → ℕ) i) = 1 := by simp [len]
  have hσ0 : sigmaVal θ (0 : Fin n → ℕ) = 1 := by simp [sigmaVal, cellMass, len]
  have hfn : weightedNorm p (extremalWeight p θ D) (fun x => ‖f x‖ₑ) ≤ 1 := by
    have h : ∀ x, ‖f x‖ₑ ^ p * ENNReal.ofReal (extremalWeight p θ D x)
        = (cell D 0).indicator (fun _ => ENNReal.ofReal V) x := fun x => by
      by_cases hx : x ∈ cell D 0
      · rw [hf, indicator_of_mem hx, indicator_of_mem hx, extremalWeight,
          idxv_of_mem_cell (u := 0) (fun _ => Nat.zero_le _) hx, weightVal, hσ0, Real.one_rpow,
          ENNReal.ofReal_one, mul_one, Real.eNorm_of_nonneg hc0.le,
          ENNReal.ofReal_rpow_of_pos hc0, hcp]
      · rw [hf, indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hp0,
          zero_mul]
    rw [weightedNorm]
    simp_rw [h]
    rw [lintegral_indicator_const (measurableSet_cell D 0), volume_cell, hlen0, ← ENNReal.ofReal_mul hV0.le,
      mul_one_div_cancel hV0.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
  refine le_iSup_of_le f (le_iSup_of_le hfm (le_iSup_of_le hfn ?_))
  rw [weightedNorm, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  set H := hyperbolic n D M
  have hHD : ∀ r ∈ H, ∀ i, r i ≤ D := fun r hr i => ((mem_hyperbolic.1 hr).1 i).2
  have hdisj : Set.PairwiseDisjoint (↑H) (cell (n := n) D) := by
    intro r hr s hs hrs
    refine disjoint_left.2 fun x hx hx' => hrs ?_
    rw [← idxv_of_mem_cell (hHD r hr) hx, ← idxv_of_mem_cell (hHD s hs) hx']
  have hcell : ∀ r ∈ H, ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-p) * (2 * θ) ^ (-(p - 1)))
      ≤ ∫⁻ x in cell D r, strongMaximal f x ^ p * ENNReal.ofReal (extremalWeight p θ D x) := by
    intro r hr
    obtain ⟨hr1, hrM⟩ := mem_hyperbolic.1 hr
    set N : ℝ := ∏ i, (2 : ℝ) ^ r i with hN
    have hN0 : 0 < N := Finset.prod_pos fun i _ => by positivity
    have hℓ : ∏ i, len (r i) = N / 2 ^ n := by
      have : ∀ i, len (r i) = 2 ^ r i / 2 := fun i => by
        obtain ⟨q, hq⟩ : ∃ q, r i = q + 1 := ⟨r i - 1, by have := (hr1 i).1; omega⟩
        rw [hq, len_succ, pow_succ]; ring
      simp_rw [this]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hMf : ∀ x ∈ cell D r, ENNReal.ofReal (c / N) ≤ strongMaximal f x := fun x hx => by
      have h := laverage_anchored_ge D (u := 0) (r := r) (fun _ => Nat.zero_le _)
        (F := fun x => ‖f x‖ₑ) hc0.le fun y hy => by
          rw [hf, indicator_of_mem hy, Real.eNorm_of_nonneg hc0.le]
      rw [hlen0, mul_one_div] at h
      exact h.trans (laverage_le_strongMaximal f (corner_pos D r) (cell_subset D (fun _ => le_rfl) hx))
    have hS : cumMass θ r ≤ 2 := by
      refine cumMass_le_two h0 h1 r (fun i => (hr1 i).1) (le_trans ?_ hM)
      have : (∏ i, (r i : ℝ)) ≤ M := by exact_mod_cast hrM
      gcongr
    have hm : cellMass θ r ≤ 2 * θ := by
      have hr0 : r ≠ 0 := fun h => by
        have := (hr1 ⟨0, hn⟩).1
        rw [h] at this
        simp at this
      simp only [cellMass, hr0, ite_false]
      nlinarith
    have hm0 := cellMass_pos h0 h1 r
    calc _ ≤ ENNReal.ofReal ((c / N) ^ p * weightVal p θ r * ((∏ i, len (r i)) / V)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (c / N) ^ p * weightVal p θ r * ((∏ i, len (r i)) / V)
              = ((2 : ℝ) ^ n) ^ (-p) * cellMass θ r ^ (-(p - 1)) := by
            have hℓ0 := lenProd_pos r
            rw [weightVal, sigmaVal, Real.div_rpow hc0.le hN0.le, hcp, Real.rpow_neg (by positivity),
              Real.div_rpow hm0.le hℓ0.le, Real.rpow_neg hm0.le, Real.rpow_neg (by positivity)]
            have e2 : N ^ p = (2 ^ n) ^ p * ((∏ i, len (r i)) ^ (p - 1) * ∏ i, len (r i)) := by
              rw [← Real.rpow_add_one hℓ0.ne', sub_add_cancel, ← Real.mul_rpow (by positivity) hℓ0.le, hℓ]
              congr 1
              field_simp
            rw [e2]
            have : 0 < (∏ i, len (r i)) ^ (p - 1) := by positivity
            field_simp
          rw [e1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hm0 hm (by linarith)
      _ = ∫⁻ _x in cell D r, ENNReal.ofReal ((c / N) ^ p * weightVal p θ r) := by
          rw [setLIntegral_const, volume_cell, ← ENNReal.ofReal_mul]
          exact mul_nonneg (by positivity) (weightVal_pos h0 h1 r).le
      _ ≤ _ := by
          refine setLIntegral_mono' (measurableSet_cell D r) fun x hx => ?_
          rw [extremalWeight, idxv_of_mem_cell (hHD r hr) hx, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_pos (div_pos hc0 hN0)]
          gcongr
          exact hMf x hx
  calc _ = ∑ _r ∈ H, ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-p) * (2 * θ) ^ (-(p - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ r ∈ H, ∫⁻ x in cell D r, strongMaximal f x ^ p * ENNReal.ofReal (extremalWeight p θ D x) :=
        Finset.sum_le_sum hcell
    _ = ∫⁻ x in ⋃ r ∈ H, cell D r, strongMaximal f x ^ p * ENNReal.ofReal (extremalWeight p θ D x) :=
        (lintegral_biUnion_finset hdisj (fun r _ => measurableSet_cell D r) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

end StrongMaximalAndKinetic
