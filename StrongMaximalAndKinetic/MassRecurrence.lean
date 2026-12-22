import Mathlib

/-!
# The mass recurrence in `n` parameters

For `0 < θ < 1` and `r : Fin n → ℕ` the cumulative mass is
`S(r) = (1 - θ) ∑ₖ θ^k ∏ᵢ C(rᵢ + k, k)`.  The cell masses are `m(0) = 1` and `m(r) = θ S(r)` for `r ≠ 0`.
We prove that `S(r)` is the sum of `m(u)` over `u ≤ r`, that `S` grows by a factor at most `3/2` when
one index grows by one, and that `S ≤ 2` on a hyperbolic region.
-/

open Finset

namespace StrongMaximalAndKinetic

variable {n : ℕ}

/-- `C(a + b, b) ≤ (a + 1)^b`. -/
theorem choose_le_pow (a b : ℕ) : (a + b).choose b ≤ (a + 1) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : (a + b + 1) * (a + b).choose b = (a + (b + 1)).choose (b + 1) * (b + 1) :=
      Nat.add_one_mul_choose_eq (a + b) b
    refine Nat.le_of_mul_le_mul_right (c := b + 1) ?_ (Nat.succ_pos b)
    rw [← h, pow_succ]
    calc (a + b + 1) * (a + b).choose b ≤ ((a + 1) * (b + 1)) * (a + 1) ^ b :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = (a + 1) ^ b * (a + 1) * (b + 1) := by ring

/-- The product of binomial coefficients in the generating series. -/
def chooseProd (r : Fin n → ℕ) (k : ℕ) : ℝ := ∏ i, ((r i + k).choose k : ℝ)

theorem chooseProd_nonneg (r : Fin n → ℕ) (k : ℕ) : 0 ≤ chooseProd r k :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem chooseProd_zero (r : Fin n → ℕ) : chooseProd r 0 = 1 := by simp [chooseProd]

theorem summable_chooseProd {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) :
    Summable fun k : ℕ => θ ^ k * chooseProd r k := by
  have hs : Summable fun k : ℕ => ((k : ℝ) ^ (∑ i, r i)) * θ ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one _ (by rwa [Real.norm_of_nonneg h0.le])
  have hs' := ((summable_nat_add_iff 1).2 hs).mul_left θ⁻¹
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg h0.le _) (chooseProd_nonneg r k))
    (fun k => ?_) hs'
  have hb : chooseProd r k ≤ ((k + 1 : ℕ) : ℝ) ^ (∑ i, r i) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
    have := choose_le_pow k (r i)
    rw [← Nat.choose_symm_add, add_comm] at this
    exact_mod_cast this
  calc θ ^ k * chooseProd r k ≤ θ ^ k * ((k + 1 : ℕ) : ℝ) ^ (∑ i, r i) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg h0.le _)
    _ = θ⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (∑ i, r i) * θ ^ (k + 1)) := by
        rw [pow_succ]; field_simp

/-- The cumulative mass `S(r) = (1 - θ) ∑ₖ θ^k ∏ᵢ C(rᵢ + k, k)`. -/
noncomputable def cumMass (θ : ℝ) (r : Fin n → ℕ) : ℝ := (1 - θ) * ∑' k : ℕ, θ ^ k * chooseProd r k

/-- The cell mass: `m(0) = 1` and `m(r) = θ S(r)` for `r ≠ 0`. -/
noncomputable def cellMass (θ : ℝ) (r : Fin n → ℕ) : ℝ := if r = 0 then 1 else θ * cumMass θ r

/-- The multi-indices `u ≤ r`. -/
def below (r : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun i => range (r i + 1)

theorem mem_below {r u : Fin n → ℕ} : u ∈ below r ↔ ∀ i, u i ≤ r i := by
  simp [below]

theorem one_le_cumMass {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) : 1 ≤ cumMass θ r := by
  have hle : ∑' k : ℕ, θ ^ k ≤ ∑' k : ℕ, θ ^ k * chooseProd r k := by
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_geometric_of_lt_one h0.le h1)
      (summable_chooseProd h0 h1 r)
    refine le_mul_of_one_le_right (pow_nonneg h0.le _) ?_
    refine Finset.one_le_prod₀ fun i _ => ?_
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k (r i))
  rw [tsum_geometric_of_lt_one h0.le h1] at hle
  calc (1 : ℝ) = (1 - θ) * (1 - θ)⁻¹ := by field_simp [(sub_pos.2 h1).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sub_pos.2 h1).le

theorem cumMass_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) : 0 < cumMass θ r :=
  one_pos.trans_le (one_le_cumMass h0 h1 r)

theorem cumMass_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : cumMass θ (0 : Fin n → ℕ) = 1 := by
  have h : ∀ k : ℕ, chooseProd (0 : Fin n → ℕ) k = 1 := fun k => by simp [chooseProd]
  simp only [cumMass, h, mul_one, tsum_geometric_of_lt_one h0.le h1]
  field_simp [(sub_pos.2 h1).ne']

/-- Summation of the products of binomial coefficients over `u ≤ r`. -/
theorem sum_chooseProd (r : Fin n → ℕ) (k : ℕ) :
    ∑ u ∈ below r, chooseProd u k = chooseProd r (k + 1) := by
  unfold chooseProd below
  rw [← prod_univ_sum (fun i => range (r i + 1)) (fun _ j => ((j + k).choose k : ℝ))]
  refine prod_congr rfl fun i _ => ?_
  have := Nat.sum_range_add_choose (r i) k
  rw [← add_assoc]
  exact_mod_cast this

theorem sum_theta_cumMass {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) :
    ∑ u ∈ below r, θ * cumMass θ u + (1 - θ) = cumMass θ r := by
  have hs := summable_chooseProd h0 h1 r
  have h : ∑ u ∈ below r, ∑' k : ℕ, θ ^ k * chooseProd u k
      = ∑' k : ℕ, θ ^ k * chooseProd r (k + 1) := by
    rw [← Summable.tsum_finsetSum fun u _ => summable_chooseProd h0 h1 u]
    refine tsum_congr fun k => ?_
    rw [← mul_sum, sum_chooseProd]
  have h2 : ∑' k : ℕ, θ ^ k * chooseProd r k
      = 1 + θ * ∑' k : ℕ, θ ^ k * chooseProd r (k + 1) := by
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, chooseProd_zero, mul_one, pow_succ]
    congr 1
    exact tsum_congr fun k => by ring
  unfold cumMass
  rw [h2, ← h, mul_add, mul_sum, mul_sum]
  rw [mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun u _ => by ring

/-- **The cumulative masses are the sums of the cell masses**, for every `n` and every `r`,
including the boundary cases where some of the indices vanish. -/
theorem sum_cellMass {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) :
    ∑ u ∈ below r, cellMass θ u = cumMass θ r := by
  have hmem : (0 : Fin n → ℕ) ∈ below r := mem_below.2 fun i => Nat.zero_le _
  rw [← sum_theta_cumMass h0 h1 r, ← add_sum_erase _ _ hmem, ← add_sum_erase _ (fun u => θ * cumMass θ u) hmem]
  have : ∑ u ∈ (below r).erase 0, cellMass θ u = ∑ u ∈ (below r).erase 0, θ * cumMass θ u :=
    sum_congr rfl fun u hu => by simp [cellMass, ne_of_mem_erase hu]
  rw [this, cumMass_zero h0 h1]
  simp only [cellMass, ite_true]
  ring

theorem cellMass_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) : 0 < cellMass θ r := by
  unfold cellMass
  split_ifs
  · exact one_pos
  · exact mul_pos h0 (cumMass_pos h0 h1 r)

theorem theta_cumMass_le_cellMass {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) :
    θ * cumMass θ r ≤ cellMass θ r := by
  unfold cellMass
  split_ifs with h
  · rw [h, cumMass_zero h0 h1]; linarith
  · exact le_rfl

/-- One step in the coordinate `l`, for the products of binomial coefficients. -/
theorem chooseProd_step (r : Fin n → ℕ) (l : Fin n) (j : ℕ) :
    chooseProd (Function.update r l (r l + 1)) (j + 1) - chooseProd r (j + 1)
      ≤ (∏ i ∈ univ.erase l, (1 + r i : ℝ)) * chooseProd (Function.update r l (r l + 1)) j := by
  have hs : ∀ (q : Fin n → ℕ) (k : ℕ), chooseProd q k
      = ((q l + k).choose k : ℝ) * ∏ i ∈ univ.erase l, ((q i + k).choose k : ℝ) := fun q k =>
    (mul_prod_erase univ (fun i => ((q i + k).choose k : ℝ)) (mem_univ l)).symm
  have hu : ∀ k : ℕ, ∏ i ∈ univ.erase l, ((Function.update r l (r l + 1) i + k).choose k : ℝ)
      = ∏ i ∈ univ.erase l, ((r i + k).choose k : ℝ) := fun k =>
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hs _ (j + 1), hs r (j + 1), hs _ j, hu, hu, Function.update_self]
  have h1 : ((r l + 1 + (j + 1)).choose (j + 1) : ℝ) - ((r l + (j + 1)).choose (j + 1) : ℝ)
      = ((r l + 1 + j).choose j : ℝ) := by
    have := Nat.choose_succ_succ (r l + (j + 1)) j
    have e1 : r l + 1 + (j + 1) = (r l + (j + 1)).succ := by omega
    have e2 : r l + 1 + j = r l + (j + 1) := by omega
    rw [e1, e2, show j + 1 = j.succ from rfl, this]
    push_cast; ring
  have h2 : ∏ i ∈ univ.erase l, ((r i + (j + 1)).choose (j + 1) : ℝ)
      ≤ ∏ i ∈ univ.erase l, ((1 + r i : ℝ) * ((r i + j).choose j : ℝ)) := by
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
    have e : (r i + j + 1) * (r i + j).choose j = (r i + (j + 1)).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq (r i + j) j
    have e' : (r i + (j + 1)).choose (j + 1) ≤ (1 + r i) * (r i + j).choose j := by
      refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (Nat.succ_pos j)
      rw [← e]
      calc (r i + j + 1) * (r i + j).choose j ≤ ((1 + r i) * (j + 1)) * (r i + j).choose j :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    exact_mod_cast e'
  rw [prod_mul_distrib] at h2
  calc _ = ((r l + 1 + j).choose j : ℝ) * ∏ i ∈ univ.erase l, ((r i + (j + 1)).choose (j + 1) : ℝ) := by
        rw [← sub_mul, h1]
    _ ≤ ((r l + 1 + j).choose j : ℝ) * _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- One step in the coordinate `l`, for the cumulative masses. -/
theorem cumMass_step {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) (l : Fin n) :
    cumMass θ (Function.update r l (r l + 1)) - cumMass θ r
      ≤ θ * (∏ i ∈ univ.erase l, (1 + r i : ℝ)) * cumMass θ (Function.update r l (r l + 1)) := by
  set q := Function.update r l (r l + 1)
  have hq := summable_chooseProd h0 h1 q
  have hr := summable_chooseProd h0 h1 r
  have h : ∑' k : ℕ, θ ^ k * chooseProd q k - ∑' k : ℕ, θ ^ k * chooseProd r k
      ≤ θ * (∏ i ∈ univ.erase l, (1 + r i : ℝ)) * ∑' k : ℕ, θ ^ k * chooseProd q k := by
    rw [← hq.tsum_sub hr, ← tsum_mul_left, (hq.sub hr).tsum_eq_zero_add]
    simp only [chooseProd_zero, sub_self, zero_add]
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff 1).2 (hq.sub hr)) (hq.mul_left _)
    calc θ ^ (j + 1) * chooseProd q (j + 1) - θ ^ (j + 1) * chooseProd r (j + 1)
        = θ ^ (j + 1) * (chooseProd q (j + 1) - chooseProd r (j + 1)) := by ring
      _ ≤ θ ^ (j + 1) * ((∏ i ∈ univ.erase l, (1 + r i : ℝ)) * chooseProd q j) :=
          mul_le_mul_of_nonneg_left (chooseProd_step r l j) (pow_nonneg h0.le _)
      _ = _ := by ring
  unfold cumMass
  calc _ = (1 - θ) * (∑' k : ℕ, θ ^ k * chooseProd q k - ∑' k : ℕ, θ ^ k * chooseProd r k) := by ring
    _ ≤ (1 - θ) * _ := mul_le_mul_of_nonneg_left h (sub_pos.2 h1).le
    _ = _ := by ring

/-- **The step bound**: if `θ (1 + D)^(n-1) ≤ 1/3`, then `S(r + e_l) ≤ (3/2) S(r)` for `r ≤ D`. -/
theorem cumMass_step_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ}
    (hD : θ * (1 + D : ℝ) ^ (n - 1) ≤ 1 / 3) (r : Fin n → ℕ) (hr : ∀ i, r i ≤ D) (l : Fin n) :
    cumMass θ (Function.update r l (r l + 1)) ≤ 3 / 2 * cumMass θ r := by
  have h := cumMass_step h0 h1 r l
  have hp : ∏ i ∈ univ.erase l, (1 + r i : ℝ) ≤ (1 + D : ℝ) ^ (n - 1) := by
    calc ∏ i ∈ univ.erase l, (1 + r i : ℝ) ≤ ∏ _i ∈ univ.erase l, (1 + D : ℝ) :=
          prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
            have : (r i : ℝ) ≤ D := by exact_mod_cast hr i
            linarith
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
  have hS := cumMass_pos h0 h1 (Function.update r l (r l + 1))
  have : θ * (∏ i ∈ univ.erase l, (1 + r i : ℝ)) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hp h0.le).trans hD
  nlinarith [mul_le_mul_of_nonneg_right this hS.le]

/-- Growth of the cumulative masses between two multi-indices. -/
theorem cumMass_growth {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {D : ℕ}
    (hD : θ * (1 + D : ℝ) ^ (n - 1) ≤ 1 / 3) {u : Fin n → ℕ} (N : ℕ) :
    ∀ r : Fin n → ℕ, (∀ i, r i ≤ D) → (∀ i, u i ≤ r i) → ∑ i, (r i - u i) = N →
      cumMass θ r ≤ (3 / 2) ^ N * cumMass θ u := by
  induction N with
  | zero =>
    intro r _ hu h
    have : r = u := by
      funext i
      have := (sum_eq_zero_iff.1 h) i (mem_univ i)
      have := hu i
      omega
    simp [this]
  | succ N ih =>
    intro r hr hu h
    obtain ⟨l, -, hl⟩ : ∃ l ∈ univ, r l - u l ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [sum_eq_zero hc] at h
      omega
    set q := Function.update r l (r l - 1) with hq
    have hql : q l = r l - 1 := by simp [hq]
    have hqi : ∀ i, i ≠ l → q i = r i := fun i hi => by simp [hq, hi]
    have hrq : r = Function.update q l (q l + 1) := by
      funext i
      by_cases hi : i = l
      · subst hi; rw [Function.update_self, hql]; omega
      · rw [Function.update_of_ne hi, hqi i hi]
    have hqD : ∀ i, q i ≤ D := fun i => by
      by_cases hi : i = l
      · subst hi; rw [hql]; have := hr i; omega
      · rw [hqi i hi]; exact hr i
    have hqu : ∀ i, u i ≤ q i := fun i => by
      by_cases hi : i = l
      · subst hi; rw [hql]; omega
      · rw [hqi i hi]; exact hu i
    have hsum : ∑ i, (q i - u i) = N := by
      rw [← add_sum_erase _ _ (mem_univ l)] at h ⊢
      have : ∑ i ∈ univ.erase l, (q i - u i) = ∑ i ∈ univ.erase l, (r i - u i) :=
        sum_congr rfl fun i hi => by rw [hqi i (ne_of_mem_erase hi)]
      rw [this, hql]
      omega
    calc cumMass θ r = cumMass θ (Function.update q l (q l + 1)) := by rw [← hrq]
      _ ≤ 3 / 2 * cumMass θ q := cumMass_step_le h0 h1 hD q hqD l
      _ ≤ 3 / 2 * ((3 / 2) ^ N * cumMass θ u) := by
          have := ih q hqD hqu hsum
          linarith
      _ = _ := by ring

/-- **The hyperbolic region**: if all `rᵢ ≥ 1` and `θ 2^n ∏ rᵢ ≤ 1/2`, then `S(r) ≤ 2`. -/
theorem cumMass_le_two {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (r : Fin n → ℕ) (hr : ∀ i, 1 ≤ r i)
    (h : θ * 2 ^ n * ∏ i, (r i : ℝ) ≤ 1 / 2) : cumMass θ r ≤ 2 := by
  have hb : ∀ k : ℕ, θ ^ k * chooseProd r k ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have h2 : chooseProd r k ≤ (2 ^ n * ∏ i, (r i : ℝ)) ^ k := by
      have : (2 : ℝ) ^ n * ∏ i, (r i : ℝ) = ∏ i, (2 * r i : ℝ) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [this, ← prod_pow]
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
      have h3 : (r i + k).choose k ≤ (2 * r i) ^ k :=
        (choose_le_pow (r i) k).trans (Nat.pow_le_pow_left (by have := hr i; omega) k)
      exact_mod_cast h3
    calc θ ^ k * chooseProd r k ≤ θ ^ k * (2 ^ n * ∏ i, (r i : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg h0.le _)
      _ = (θ * 2 ^ n * ∏ i, (r i : ℝ)) ^ k := by rw [← mul_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h k
  have hg : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have := Summable.tsum_le_tsum hb (summable_chooseProd h0 h1 r) hg
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
  have h4 := cumMass_pos h0 h1 r
  unfold cumMass at h4 ⊢
  have h5 : 0 ≤ ∑' k : ℕ, θ ^ k * chooseProd r k :=
    tsum_nonneg fun k => mul_nonneg (pow_nonneg h0.le _) (chooseProd_nonneg r k)
  norm_num at this
  nlinarith

end StrongMaximalAndKinetic
