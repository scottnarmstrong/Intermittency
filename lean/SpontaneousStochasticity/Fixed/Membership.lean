module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.FieldAdmission
import SpontaneousStochasticity.Fixed.FieldStationary
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Grad.MeanDefect

/-! # The common fixed-cutoff admission and stationary identities -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Filter Interfaces.Fixed
open scoped ENNReal Topology

/-- The geometric mean defect envelope forces vanishing mean defect. -/
theorem fixed_mean_defect_vanish {D : ℤ → ℝ} (hD : ∀ n, 0 ≤ D n)
    (r : ℤ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbound : ∀ n : ℤ, r ≤ n → D n ≤ C * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))) :
    Tendsto D atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := fixed_defect_threshold α C (ε / 2) hα (half_pos hε)
  filter_upwards [eventually_ge_atTop (r + (N : ℤ))] with n hn
  have hr : r ≤ n := by omega
  have hn' : (N : ℝ) ≤ ((n - r : ℤ) : ℝ) := by
    exact_mod_cast (show (N : ℤ) ≤ n - r by omega)
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (mul_le_mul_of_nonpos_left hn' (neg_nonpos.mpr hα.le))) hC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD n)]
  exact ((hbound n hr).trans (he.trans (hN N le_rfl))).trans_lt (half_lt_self hε)

/-- Part (i) of the proposition, at the same parameters as the defect
theorem. The mean flux identifies the viscosity-weighted unit-slope energy. -/
theorem fixedCutoffIStmt_holds : fixedCutoffIStmt := by
  intro d _ cstar hcstar
  obtain ⟨A, hA, H⟩ := exists_fixed_field_admission d cstar hcstar
  obtain ⟨c, α, C, Cp, nδ, Hdef⟩ := fixed_fcDefectStmt_holds d A 4 hA (by norm_num)
  have hparams := Hdef
  obtain ⟨hc, hα, hC, _, hdef⟩ := hparams
  obtain ⟨γ₀, hg, hg', H⟩ := H c hc.1
  refine ⟨A, c, α, C, γ₀, Cp, nδ, hA, Hdef, hg, hg', ?_⟩
  intro γ hγ hsmall P hP ν m r κ G hf
  have hclass := (H γ hγ hsmall P hP ν m r κ G hf).1
  refine ⟨hclass, ?_⟩
  intro hκ e he a s F hF
  let μ := shellSkewCoeffLaw P ν hκ
  have hs : 0 < shellEffectiveConductivity μ := (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1
  have hd := ((hdef γ cstar P hP κ ν r).1 1 le_rfl).1 hclass hκ hs
  have hnonneg := (shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2).1
  have hlim := fixed_mean_defect_vanish hnonneg r hC.le hα.1
    (fun n hn => (hd n hn 0).1)
  obtain ⟨F₀, _, _, _, huniq, _, hFm, _⟩ := fixed_field_stationary_pair hP ν hf hκ e
  have hmem : F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure := (huniq F hF).symm ▸ hFm
  exact ⟨hmem, fixed_unit_stationary_flux_energy hP ν hκ e he F hF hlim⟩

end SpontaneousStochasticity.Fixed
