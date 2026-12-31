module

public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Perturb.Characterization
import SpontaneousStochasticity.Perturb.DepthTail
import SpontaneousStochasticity.Perturb.PerturbedHolder
import SpontaneousStochasticity.Perturb.SkewDivergence
import SpontaneousStochasticity.Composite.ScalarComparison

/-! # The statements on skew perturbations -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Interfaces.Perturb
open scoped ENNReal

/-- The skew divergence identity and the equivalent equation with the new load. -/
theorem skewDivergenceStmt_holds : skewDivergenceStmt := by
  intro d U hU H h hskew c w divH
  obtain ⟨_, hU, hUb, _⟩ := hU
  refine ⟨fun φ => perturb_skew_divergence_integral hU hUb H hskew c w φ, ?_⟩
  intro A F hA hF
  exact perturb_skew_divergence hU hUb H hskew c w A F hA hF

/-- The grid majorant, expressed as a spatial supremum, has the asserted tail
and exponential moments for each admissible regularity constant. -/
theorem skewPerturbationDepthTailStmt_holds : skewPerturbationDepthTailStmt := by
  intro d inst cstar _ Creg hreg
  obtain ⟨γ₀, C, hγ₀, hγcap, hC, hβ₀, _, hdepth⟩ := perturb_depth_tail d cstar Creg hreg
  refine ⟨γ₀, C, hγ₀, hγcap, hβ₀, zero_lt_one.trans_le hC, ?_⟩
  intro γ _ hγ P hP m ν β Y
  have hYeq : Y = perturbDepth hP ν Creg m :=
    funext fun ω => (perturbDepth_eq_spatial_sup hP ν Creg m ω).symm
  rw [hYeq]
  obtain ⟨hmeas, htail, hmoment, hevent⟩ := hdepth hP hγ m ν
  refine ⟨hmeas, ?_, hevent.mono (fun _ h => ⟨h.1, h.2.1⟩), ?_⟩
  · intro k
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail k)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hC) (Real.exp_nonneg _))] at h
  · intro p hp hγp
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    have hsmall : γ ≤ (4 * p)⁻¹ ^ (2 : ℕ) := by
      simpa only [zpow_neg, zpow_ofNat, inv_pow] using hγp
    obtain ⟨hi, hbound⟩ := hmoment p hp hsmall
    let D (ω : ShellSequence d) := (3 : ℝ) ^ (β * ((perturbDepth hP ν Creg m ω).toNat : ℝ))
    have hD (ω) : 0 ≤ D ω := Real.rpow_nonneg (by norm_num) _
    have hDm : Measurable D :=
      (Measurable.of_discrete (f := fun n : ℕ∞ => (3 : ℝ) ^ (β * (n.toNat : ℝ)))).comp
        (hmeas.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl)
    have hpow (ω) : D ω ^ p = (3 : ℝ) ^ (p * β * ((perturbDepth hP ν Creg m ω).toNat : ℝ)) := by
      dsimp only [D]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      ring_nf
    change eLpNorm D (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₀)
      ENNReal.ofReal_ne_top hDm.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hD _),
      ENNReal.ofReal_rpow_of_nonneg (hD _) hp₀.le, hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound

/-- The common per-center Hölder estimate, with the scalar comparison
supplied by the unconditional cutoff theorem. -/
theorem perturbed_holder : perturbedHolderStmt := by
  intro d inst cstar hcstar Creg hreg
  obtain ⟨γ₀, C, hγ₀, hγcap, hβ₀, hC, hholder⟩ :=
    perturbed_holder_cond Composite.cutoff_effectiveDiffusivity_comparison d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hγ₀, hγcap, hβ₀, hC, ?_⟩
  intro γ hγ hsmall P hP m ν z s β U V
  have hYeq : skewPerturbationDepth hP ν Creg m = perturbDepth hP ν Creg m :=
    funext fun ω => (perturbDepth_eq_spatial_sup hP ν Creg m ω).symm
  simp only [hYeq]
  filter_upwards [hholder γ hγ hsmall P hP m ν z] with ω hω
  obtain ⟨hregω, hfin, hsolve⟩ := hω
  refine ⟨hregω, hfin, ?_⟩
  intro sign h g u hh hLip hskew hgc hg hu
  have hHe : skewPerturbationDerivativeSize m U s h = perturbSize m z s h := (perturbSize_eq_spatial_sup m z s h hLip).symm
  rw [hHe]
  exact hsolve sign h g u hh hLip hskew hgc hg hu

/-- The perturbed Hölder statement, unconditionally. -/
theorem perturbedHolderStmt_holds : perturbedHolderStmt :=
  perturbed_holder

end SpontaneousStochasticity.Perturb
