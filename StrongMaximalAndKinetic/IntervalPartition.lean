import Mathlib

/-!
# The geometric partition of an interval and its reflection

The interval `[0,1]` is divided into `I₀ = [0, 2^{-D})` and `I_u = [2^{u-1-D}, 2^{u-D})`, `1 ≤ u ≤ D`.
The partition is extended to the line by the function `tri t = dist(t, 2ℤ)`.  The main result compares
the distribution of the index on an arbitrary interval with that on an anchored interval `[0, 2^{r-D})`.
-/

open MeasureTheory Set

namespace StrongMaximalAndKinetic

/-- The distance of `t` to the even integers. -/
noncomputable def tri (t : ℝ) : ℝ := |t - 2 * round (t / 2)|

theorem tri_le_abs_sub (t : ℝ) (k : ℤ) : tri t ≤ |t - 2 * k| := by
  have h := round_le (t / 2) k
  have e1 : t - 2 * round (t / 2) = 2 * (t / 2 - round (t / 2)) := by ring
  have e2 : t - 2 * (k : ℝ) = 2 * (t / 2 - k) := by ring
  rw [tri, e1, e2, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem tri_nonneg (t : ℝ) : 0 ≤ tri t := abs_nonneg _

theorem tri_le_add (s t : ℝ) : tri s ≤ tri t + |s - t| := by
  refine (tri_le_abs_sub s (round (t / 2))).trans ?_
  have e : s - 2 * (round (t / 2) : ℝ) = (t - 2 * round (t / 2)) + (s - t) := by ring
  rw [e]
  exact abs_add_le _ _

theorem continuous_tri : Continuous tri := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h1 := tri_le_add s t
  have h2 := tri_le_add t s
  rw [abs_sub_comm t s] at h2
  constructor <;> linarith

theorem tri_periodic : Function.Periodic tri 2 := fun t => by
  have : (t + 2) / 2 = t / 2 + 1 := by ring
  rw [tri, tri, this, round_add_one]
  push_cast
  congr 1
  ring

theorem tri_of_abs_le {t : ℝ} (h : |t| ≤ 1) : tri t = |t| := by
  refine le_antisymm (by simpa using tri_le_abs_sub t 0) ?_
  unfold tri
  set k := round (t / 2)
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2 : |2 * (k : ℝ)| ≤ |t - 2 * k| + |t| := by
      have := abs_sub_abs_le_abs_sub (2 * (k : ℝ)) t
      rw [abs_sub_comm (2 * (k : ℝ)) t] at this
      linarith
    rw [abs_mul, abs_two] at h2
    linarith

/-- The index of the interval of the partition which contains `tri t`. -/
noncomputable def idx (D : ℕ) (t : ℝ) : ℕ := ((Finset.range D).filter fun j => (2 : ℝ) ^ j / 2 ^ D ≤ tri t).card

theorem idx_le (D : ℕ) (t : ℝ) : idx D t ≤ D :=
  (Finset.card_filter_le _ _).trans (Finset.card_range D).le

theorem lt_idx_iff {D j : ℕ} (hj : j < D) (t : ℝ) : j < idx D t ↔ (2 : ℝ) ^ j / 2 ^ D ≤ tri t := by
  constructor
  · intro h
    by_contra hc
    have hs : ((Finset.range D).filter fun j => (2 : ℝ) ^ j / 2 ^ D ≤ tri t) ⊆ Finset.range j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      by_contra hij
      push Not at hij
      refine hc (le_trans ?_ hi.2)
      gcongr
      norm_num
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    exact absurd h (not_lt.2 this)
  · intro h
    have hs : Finset.range (j + 1) ⊆ (Finset.range D).filter fun j => (2 : ℝ) ^ j / 2 ^ D ≤ tri t := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, le_trans ?_ h⟩
      gcongr
      · norm_num
      · omega
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    exact this

theorem tri_lt_of_idx {D u : ℕ} (hu : u < D) {t : ℝ} (h : idx D t = u) : tri t < 2 ^ u / 2 ^ D := by
  by_contra hc
  push Not at hc
  have := (lt_idx_iff hu t).2 hc
  omega

theorem le_tri_of_idx {D u : ℕ} {t : ℝ} (h : idx D t = u + 1) : (2 : ℝ) ^ u / 2 ^ D ≤ tri t := by
  have := idx_le D t
  exact (lt_idx_iff (by omega) t).1 (by omega)

theorem idx_periodic (D : ℕ) : Function.Periodic (idx D) 2 := fun t => by
  simp only [idx, tri_periodic t]

theorem measurable_idx (D : ℕ) : Measurable (idx D) := by
  have : idx D = fun t => ∑ j ∈ Finset.range D, if (2 : ℝ) ^ j / 2 ^ D ≤ tri t then 1 else 0 := by
    funext t
    rw [idx, Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const continuous_tri.measurable

/-- The length of the `u`-th interval of the partition, in units of `2^{-D}`. -/
noncomputable def len (u : ℕ) : ℝ := if u = 0 then 1 else 2 ^ (u - 1)

theorem len_zero : len 0 = 1 := rfl

theorem len_succ (u : ℕ) : len (u + 1) = 2 ^ u := by simp [len]

theorem len_pos (u : ℕ) : 0 < len u := by unfold len; split_ifs <;> positivity

theorem len_le (u : ℕ) : len u ≤ 2 ^ u := by
  cases u with
  | zero => simp [len]
  | succ u => rw [len_succ]; gcongr <;> norm_num

theorem half_le_len (u : ℕ) : (2 : ℝ) ^ u / 2 ≤ len u := by
  cases u with
  | zero => norm_num [len]
  | succ u => rw [len_succ, pow_succ]; linarith

/-- The left end of the `u`-th interval, in units of `2^{-D}`. -/
noncomputable def lo (u : ℕ) : ℝ := if u = 0 then 0 else 2 ^ (u - 1)

theorem lo_nonneg (u : ℕ) : 0 ≤ lo u := by unfold lo; split_ifs <;> positivity

theorem two_pow_sub_lo (u : ℕ) : (2 : ℝ) ^ u - lo u = len u := by
  cases u with
  | zero => simp [len, lo]
  | succ u => simp [len, lo, pow_succ]; ring

/-- On `[lo u, 2^u) 2^{-D}` the index is `u`. -/
theorem idx_of_mem {D u : ℕ} (hu : u ≤ D) {t : ℝ} (h1 : lo u / 2 ^ D ≤ t) (h2 : t < 2 ^ u / 2 ^ D) :
    idx D t = u := by
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have h0 : 0 ≤ t := le_trans (div_nonneg (lo_nonneg u) hD.le) h1
  have ht1 : t ≤ 1 := by
    refine h2.le.trans ((div_le_one hD).2 ?_)
    gcongr
    norm_num
  have ht : tri t = t := by rw [tri_of_abs_le (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  refine le_antisymm ?_ ?_
  · by_contra hc
    push Not at hc
    have := idx_le D t
    have := (lt_idx_iff (by omega : u < D) t).1 hc
    rw [ht] at this
    linarith
  · cases u with
    | zero => exact Nat.zero_le _
    | succ u =>
      refine (lt_idx_iff (by omega) t).2 ?_
      rw [ht]
      simpa [lo] using h1

/-- The part of one period on which the index is `u` has measure at most `2 |I_u|`. -/
theorem volume_idx_period (D u : ℕ) :
    volume.real ({t | idx D t = u} ∩ Ioc (-1) 1) ≤ 2 * (len u / 2 ^ D) := by
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hsub : {t | idx D t = u} ∩ Ioc (-1) 1 ⊆
      Icc (lo u / 2 ^ D) (2 ^ u / 2 ^ D) ∪ Icc (-(2 ^ u / 2 ^ D)) (-(lo u / 2 ^ D)) := by
    rintro t ⟨ht, ht1, ht2⟩
    have hta : |t| ≤ 1 := abs_le.2 ⟨ht1.le, ht2⟩
    have hu := idx_le D t
    rw [mem_ofPred_eq] at ht
    have h1 : lo u / 2 ^ D ≤ |t| := by
      rw [← tri_of_abs_le hta]
      cases u with
      | zero => simpa [lo] using tri_nonneg t
      | succ u => simpa [lo] using le_tri_of_idx ht
    have h2 : |t| ≤ 2 ^ u / 2 ^ D := by
      rcases Nat.lt_or_ge u D with h | h
      · rw [← tri_of_abs_le hta]; exact (tri_lt_of_idx h ht).le
      · have : u = D := by omega
        rw [this, div_self hD.ne']; exact hta
    rcases le_total 0 t with h0 | h0
    · left; rw [abs_of_nonneg h0] at h1 h2; exact ⟨h1, h2⟩
    · right; rw [abs_of_nonpos h0] at h1 h2; constructor <;> linarith
  have hle : lo u / 2 ^ D ≤ 2 ^ u / 2 ^ D := by
    have := two_pow_sub_lo u
    have := len_pos u
    gcongr
    linarith
  calc _ ≤ volume.real (Icc (lo u / 2 ^ D) (2 ^ u / 2 ^ D) ∪ Icc (-(2 ^ u / 2 ^ D)) (-(lo u / 2 ^ D))) :=
        measureReal_mono hsub (by
          refine ne_of_lt ((measure_union_le _ _).trans_lt ?_)
          simp)
    _ ≤ _ := measureReal_union_le _ _
    _ = 2 * (len u / 2 ^ D) := by
        rw [Real.volume_real_Icc_of_le hle, Real.volume_real_Icc_of_le (by linarith),
          ← two_pow_sub_lo u]
        ring

/-- The part of an interval of length `ℓ` on which the index is `u` has measure at most
`max(1, ℓ) 2 |I_u|`. -/
theorem volume_idx_le (D u : ℕ) {a b : ℝ} (hab : a < b) :
    volume.real (Icc a b ∩ {t | idx D t = u}) ≤ max 1 (b - a) * (2 * (len u / 2 ^ D)) := by
  set E := {t | idx D t = u} with hE
  have hEm : MeasurableSet E := measurable_idx D (measurableSet_singleton u)
  set f : ℝ → ℝ := E.indicator 1 with hf
  have hper : Function.Periodic f 2 := fun t => by
    simp only [hf, hE, indicator, mem_ofPred_eq, idx_periodic D t, Pi.one_apply]
  have hint : ∀ x y : ℝ, x ≤ y → ∫ t in x..y, f t = volume.real (E ∩ Ioc x y) := fun x y hxy => by
    rw [intervalIntegral.integral_of_le hxy, hf, integral_indicator_one hEm,
      measureReal_restrict_apply hEm]
  set N := ⌈(b - a) / 2⌉₊ with hN
  have hNb : b ≤ a + N * 2 := by
    have := Nat.le_ceil ((b - a) / 2)
    rw [← hN] at this
    linarith
  have hNle : (N : ℝ) ≤ max 1 (b - a) := by
    rcases le_total (b - a) 2 with h | h
    · refine le_max_of_le_left ?_
      have : N ≤ 1 := Nat.ceil_le.2 (by push_cast; linarith)
      exact_mod_cast this
    · refine le_max_of_le_right ?_
      have := Nat.ceil_lt_add_one (show 0 ≤ (b - a) / 2 by linarith)
      rw [← hN] at this
      linarith
  have h1 : volume.real (E ∩ Ioc a (a + N * 2)) = N * volume.real (E ∩ Ioc (-1) 1) := by
    rw [← hint _ _ (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]), ← hint _ _ (by norm_num)]
    have h2 := hper.intervalIntegral_add_zsmul_eq (N : ℤ) a fun x y => by
      have : IsFiniteMeasure (volume.restrict (uIoc x y)) :=
        ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact intervalIntegrable_iff.2 ((integrable_const (1 : ℝ)).indicator hEm)
    have h3 := hper.intervalIntegral_add_eq a (-1)
    simp only [natCast_zsmul, nsmul_eq_mul] at h2
    rw [h2, h3]
    norm_num
  calc volume.real (Icc a b ∩ E) = volume.real (E ∩ Ioc a b) := by
        refine measureReal_congr ?_
        rw [inter_comm]
        exact ae_eq_set_inter .rfl Ioc_ae_eq_Icc.symm
    _ ≤ volume.real (E ∩ Ioc a (a + N * 2)) := by
        refine measureReal_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right hNb)) ?_
        exact ne_of_lt ((measure_mono inter_subset_right).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
    _ = N * volume.real (E ∩ Ioc (-1) 1) := h1
    _ ≤ max 1 (b - a) * (2 * (len u / 2 ^ D)) :=
        mul_le_mul hNle (volume_idx_period D u) measureReal_nonneg (by positivity)

/-- The proportion of the anchored interval `[0, 2^r)` which is occupied by the `u`-th interval. -/
noncomputable def ker (r u : ℕ) : ℝ := if u ≤ r then len u / 2 ^ r else 0

theorem ker_nonneg (r u : ℕ) : 0 ≤ ker r u := by
  unfold ker; split_ifs
  · exact div_nonneg (len_pos u).le (by positivity)
  · exact le_rfl

/-- **Comparison with anchored intervals.**  For every interval `[a, b]` there is an index `r ≤ D` such
that, for every `u`, the proportion of `[a, b]` on which the index is `u` is at most eight times the
proportion of `[0, 2^{r-D})` occupied by `I_u`. -/
theorem exists_anchored (D : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ r ≤ D, ∀ u, volume (Icc a b ∩ {t | idx D t = u}) ≤ ENNReal.ofReal (8 * (b - a) * ker r u) := by
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  set S := {u | ∃ t ∈ Icc a b, idx D t = u} with hS
  have hSb : BddAbove S := ⟨D, by rintro u ⟨t, -, rfl⟩; exact idx_le D t⟩
  have hSn : S.Nonempty := ⟨_, a, left_mem_Icc.2 hab.le, rfl⟩
  obtain ⟨t, ht, htr⟩ := Nat.sSup_mem hSn hSb
  set r := sSup S
  refine ⟨r, htr ▸ idx_le D t, fun u => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hfin : volume (Icc a b ∩ {t | idx D t = u}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp))
  rw [← ofReal_measureReal hfin]
  rcases Nat.lt_or_ge r u with hru | hur
  · have : Icc a b ∩ {t | idx D t = u} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro s ⟨hs, hsu⟩
      exact absurd (le_csSup hSb ⟨s, hs, hsu⟩) (not_le.2 hru)
    rw [this]; simp
  refine ENNReal.ofReal_le_ofReal ?_
  have hker : ker r u = len u / 2 ^ r := by simp [ker, hur]
  rw [hker]
  have hr0 : (0 : ℝ) < 2 ^ r := by positivity
  rcases Nat.lt_or_ge (u + 1) r with h | h
  · -- the interval is long compared with `2^{r-D}`
    rcases eq_empty_or_nonempty (Icc a b ∩ {t | idx D t = u}) with he | ⟨s, hs, hsu⟩
    · rw [he]; simp only [measureReal_empty]
      have := len_pos u
      positivity
    have hrD : r ≤ D := htr ▸ idx_le D t
    have h1 : tri s < 2 ^ u / 2 ^ D := tri_lt_of_idx (by omega) hsu
    obtain ⟨q, hq⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
    have h2 : (2 : ℝ) ^ (q + 1) / 2 ^ D ≤ tri t := le_tri_of_idx (by rw [htr, hq])
    have h3 : tri t ≤ tri s + (b - a) := by
      refine (tri_le_add t s).trans ?_
      gcongr
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have h4 : (2 : ℝ) ^ u / 2 ^ D ≤ 2 ^ q / 2 ^ D := by
      gcongr
      · norm_num
      · omega
    have h5 : (2 : ℝ) ^ r / 2 ^ D ≤ 4 * (b - a) := by
      rw [hq, pow_add]
      rw [pow_succ] at h2
      have : (2 : ℝ) ^ q * 2 / 2 ^ D = 2 * (2 ^ q / 2 ^ D) := by ring
      have : (2 : ℝ) ^ q * 2 ^ 2 / 2 ^ D = 4 * (2 ^ q / 2 ^ D) := by ring
      linarith
    have h6 : (2 : ℝ) ^ r / 2 ^ D ≤ 1 := by
      rw [div_le_one hD]
      gcongr
      norm_num
    have h7 : max 1 (b - a) * (2 ^ r / 2 ^ D) ≤ 4 * (b - a) := by
      rcases max_cases (1 : ℝ) (b - a) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · linarith
      · nlinarith
    calc _ ≤ max 1 (b - a) * (2 * (len u / 2 ^ D)) := volume_idx_le D u hab
      _ = (max 1 (b - a) * (2 ^ r / 2 ^ D)) * (2 * (len u / 2 ^ r)) := by field_simp
      _ ≤ (4 * (b - a)) * (2 * (len u / 2 ^ r)) := by
          have := len_pos u
          gcongr
      _ = _ := by ring
  · have h1 : 1 / 4 ≤ len u / 2 ^ r := by
      rw [div_le_div_iff₀ (by norm_num) hr0, one_mul]
      have h2 := half_le_len u
      have h3 : (2 : ℝ) ^ r ≤ 2 ^ (u + 1) := by
        gcongr
        norm_num
      rw [pow_succ] at h3
      linarith
    calc _ ≤ volume.real (Icc a b) := measureReal_mono inter_subset_left (by simp)
      _ = b - a := Real.volume_real_Icc_of_le hab.le
      _ ≤ 8 * (b - a) * (1 / 4) := by linarith
      _ ≤ _ := by gcongr

end StrongMaximalAndKinetic
