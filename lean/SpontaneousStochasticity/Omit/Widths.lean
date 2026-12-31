module

public import SpontaneousStochasticity.Interfaces.Omit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRightNhds

/-! # The prescribed omission widths and their eventual admissibility

The integer widths are those of sections/05-contraction.tex:154–162.
-/

public section

namespace SpontaneousStochasticity.Omit

open Filter Interfaces.Omit
open scoped Topology

/-- ABK Proposition 3.23 supplies the constant used to define the widths. -/
theorem exists_isOmissionHomogenizationConstant (d : ℕ) :
    ∃ Chom : ℝ, isOmissionHomogenizationConstant d Chom :=
  Algsuperdiff.Frozen.Section3.homogenization_step d

/-- The two formulae in `sections/05-contraction.tex:158–159`. -/
theorem blockWidthsStmt_cond : blockWidthsStmt :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

private theorem omissionLowerWidth_tendsto (d : ℕ) (Chom eps : ℝ) (hChom : 1 ≤ Chom) :
    Tendsto (fun gamma : ℝ => Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  let h₁ : ℤ := omissionFirstWidth Chom eps
  have hh₁ : 0 ≤ h₁ := by
    have hceil : (0 : ℤ) ≤ ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ := by
      have h : (0 : ℝ) ≤ (⌈2 * Chom * |Real.log (eps ^ 2)|⌉ : ℤ) :=
        (by positivity : 0 ≤ 2 * Chom * |Real.log (eps ^ 2)|).trans (Int.le_ceil _)
      exact_mod_cast h
    exact (le_max_of_le_left hceil).trans (le_add_of_nonneg_right (by norm_num))
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousWithinAt
    rwa [Real.sqrt_zero] at h
  have hlog : Tendsto (fun gamma : ℝ => Real.log gamma * Real.sqrt gamma) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hupper : Tendsto (fun gamma : ℝ =>
      Real.sqrt gamma * (((d : ℝ) + 2) * ((h₁ : ℝ) + 1) + 2) -
        (Real.log gamma * Real.sqrt gamma) * (((d : ℝ) + 2) / Real.log 3))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, sub_zero] using
      (hsqrt.mul_const (((d : ℝ) + 2) * ((h₁ : ℝ) + 1) + 2)).sub
        (hlog.mul_const (((d : ℝ) + 2) / Real.log 3))
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  refine hzero.squeeze' hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with gamma hg
    have hlog : 0 ≤ Real.log gamma⁻¹ / Real.log 3 := by
      rw [Real.log_inv]
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hg.1.le hg.2.le)) (by positivity)
    have hcast : (0 : ℝ) ≤ (⌈Real.log gamma⁻¹ / Real.log 3⌉ : ℤ) :=
      hlog.trans (Int.le_ceil _)
    have hceil : (0 : ℤ) ≤ ⌈Real.log gamma⁻¹ / Real.log 3⌉ := by exact_mod_cast hcast
    have hw : 0 ≤ omissionLowerWidth d Chom eps gamma :=
      add_nonneg (mul_nonneg (by positivity) (add_nonneg hh₁ hceil)) (by norm_num)
    exact mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hw)
  · refine Eventually.of_forall fun gamma => ?_
    have hceil := (Int.ceil_lt_add_one (Real.log gamma⁻¹ / Real.log 3)).le
    rw [Real.log_inv] at hceil
    calc
      Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) ≤
          Real.sqrt gamma * (((d : ℝ) + 2) *
            ((h₁ : ℝ) + (-Real.log gamma / Real.log 3 + 1)) + 2) := by
        unfold omissionLowerWidth
        push_cast
        rw [Real.log_inv]
        have hsum : (h₁ : ℝ) + (⌈-Real.log gamma / Real.log 3⌉ : ℤ) ≤
            (h₁ : ℝ) + (-Real.log gamma / Real.log 3 + 1) :=
          add_le_add le_rfl hceil
        have hprod := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (d : ℝ) + 2)
        exact mul_le_mul_of_nonneg_left (add_le_add hprod le_rfl) (Real.sqrt_nonneg _)
      _ = _ := by ring

/-- The small-disorder admissibility conditions in `sections/05-contraction.tex:162`. -/
theorem blockWidthsAdmissibleStmt_cond : blockWidthsAdmissibleStmt := by
  intro d Chom c1 eps hChom hc1 heps _
  have hlim := omissionLowerWidth_tendsto d Chom eps hChom.1
  refine ⟨hlim, ?_⟩
  have hsmall : ∀ᶠ gamma : ℝ in 𝓝[>] 0,
      Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) < min eps (c1 / 8) :=
    hlim.eventually (eventually_lt_nhds (lt_min heps (by positivity : 0 < c1 / 8)))
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousWithinAt
    rwa [Real.sqrt_zero] at h
  have hs : ∀ᶠ gamma : ℝ in 𝓝[>] 0, Real.sqrt gamma < c1 / 8 :=
    hsqrt.eventually (eventually_lt_nhds (by positivity : 0 < c1 / 8))
  obtain ⟨delta, hdelta, hwithin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall.and hs)
  let gamma0 := min (delta / 2) (1 / 2)
  refine ⟨gamma0, lt_min (half_pos hdelta) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro gamma hg hgamma
  have hgdelta : gamma < delta :=
    hgamma.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hdelta))
  obtain ⟨hw, hr⟩ := hwithin (show gamma ∈ Set.Ioo 0 delta from ⟨hg, hgdelta⟩)
  change Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) < min eps (c1 / 8) at hw
  change Real.sqrt gamma < c1 / 8 at hr
  have hrpos := Real.sqrt_pos.2 hg
  have hlarge : 8 < c1 / Real.sqrt gamma :=
    (lt_div_iff₀ hrpos).2 (by linarith only [hr])
  have hf : c1 / Real.sqrt gamma - 1 < (Blocks.blockWidth c1 gamma : ℝ) := by
    simpa only [Blocks.blockWidth, div_eq_mul_inv] using
      Int.sub_one_lt_floor (c1 / Real.sqrt gamma)
  have hfh : c1 / (2 * Real.sqrt gamma) ≤ (Blocks.blockWidth c1 gamma : ℝ) := by
    calc
      c1 / (2 * Real.sqrt gamma) = (c1 / Real.sqrt gamma) / 2 := by rw [div_div, mul_comm 2]
      _ ≤ _ := by linarith only [hlarge, hf]
  have hwdiv : (omissionLowerWidth d Chom eps gamma : ℝ) ≤ c1 / (8 * Real.sqrt gamma) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hrpos)).2
    have h := hw.le.trans (min_le_right eps (c1 / 8))
    linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (4 : ℝ) ≤ (Blocks.blockWidth c1 gamma : ℝ) by
      linarith only [hlarge, hf])
  · apply hwdiv.trans
    have h := div_le_div_of_nonneg_right hfh (by norm_num : (0 : ℝ) ≤ 4)
    rwa [div_div, show 2 * Real.sqrt gamma * 4 = 8 * Real.sqrt gamma by ring] at h
  · have h := mul_le_mul_of_nonneg_left (hw.le.trans (min_le_left eps (c1 / 8))) hrpos.le
    rw [← mul_assoc, Real.mul_self_sqrt hg.le, mul_comm (Real.sqrt gamma) eps] at h
    exact h

end SpontaneousStochasticity.Omit
