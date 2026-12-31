module

public import LagrangianIntermittency.Ext.Floor.Neighbour.PoissonComparison
public import SpontaneousStochasticity.Brown.Dirichlet
import LagrangianIntermittency.Ext.Floor.Neighbour.NewtonLoad
import SpontaneousStochasticity.Gridholder.ABK

/-! # Poisson comparison for the indicator load

The load `σ̄ᵢ 3⁻²ⁱ 1_E` in `sections/06-floor.tex:133` gives a scale-independent
essential-supremum error proportional to the good-cube tolerance. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling SpontaneousStochasticity SpontaneousStochasticity.Gridholder
open DivergenceFormProcess.Form
open scoped ENNReal

namespace LagrangianIntermittency

/-- The good-cube injection estimate with the normalized scalar indicator
load and zero-trace witnesses for both scalar Poisson equations. -/
theorem floor_indicator_poisson_of_charge_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (Cgood : ℝ) (hCgood : 0 < Cgood) :
    ∃ γLocal a₀ C₁ : ℝ, 0 < γLocal ∧ γLocal ≤ 1 / 32 ∧ 0 < a₀ ∧ 0 < C₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal → ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    ∀ (i : ℤ) (z : Vec d) (ω : Cutoff.CutoffSample d), ω ∈ goodCubeEvent M Cgood i z δ →
    ∀ charge : {j : ℤ // i ≤ j} → ℝ,
      (∀ j, (3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
        (localCubeSecondDerivNorm i (ShellField.translate z (ω.1 j.1)) +
          (3 : ℝ) ^ (-i) * localCubeDerivNorm i (ShellField.translate z (ω.1 j.1))) ≤ charge j) →
      (∑' j, ENNReal.ofReal (charge j)) ≤ ENNReal.ofReal (a₀ * δ * (Real.sqrt M.gamma)⁻¹) →
    ∀ m : ℤ, i ≤ m → ∀ E : Set (Vec d), MeasurableSet E →
    let U := cubeSetAt z i
    let σ : ℝ := Annealed.sigmaBar M i
    let f := E.indicator (fun _ => σ * (((3 : ℝ) ^ i) ^ 2)⁻¹)
    ∃ w v : H10Function U,
      IsScalarForcedWeakSolution (coeffField M.nu m ω.1) U f w.toH1Function ∧
      IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) U f v.toH1Function ∧
      eLpNorm (fun x => w.toH1Function x - v.toH1Function x) ⊤ (volume.restrict U) ≤
        ENNReal.ofReal (C₁ * δ) := by
  classical
  obtain ⟨γLocal, a₀, C, hγLocal, hγ32, ha₀, hC, hcomp⟩ :=
    floor_poisson_of_charge_majorant d cstar hcstar Cgood hCgood
  obtain ⟨C₀, hC₀, hlift⟩ := floor_newtonLoad d hd
  refine ⟨γLocal, a₀, C * C₀, hγLocal, hγ32, ha₀, mul_pos hC hC₀, ?_⟩
  intro γ hγ hγle M hM δ hδ i z ω hg charge hcharge hsum m him E hE U σ f
  let r : ℝ := (3 : ℝ) ^ i
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hσ : 0 < σ := Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M i
  let K := σ * (r ^ 2)⁻¹
  have hK : 0 ≤ K := by positivity
  have hfdef : f = E.indicator (fun _ => K) := rfl
  rw [hfdef]
  let μ : Measure (Vec d) := volume.restrict U
  have hU := isOpenBoundedConvexDomain_cubeSetAt z i
  let : IsFiniteMeasure μ := hU.isFiniteMeasure_restrict_volume
  have hfbd : ∀ᵐ x ∂μ, ‖E.indicator (fun _ : Vec d => K) x‖ ≤ K := by
    filter_upwards with x
    rw [Set.indicator_apply]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hK, hK]
  have hf : MemLp (E.indicator (fun _ : Vec d => K)) ⊤ μ :=
    memLp_top_of_bound (measurable_const.indicator hE).aestronglyMeasurable K hfbd
  have hfnorm : lpNorm (E.indicator (fun _ : Vec d => K)) ⊤ μ ≤ K := by
    rw [lpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK (eLpNormEssSup_le_of_ae_bound hfbd)
  have heU : U = openCube z r := gridholder_cubeSetAt_eq_openCube z i
  have hL := hlift z i (E.indicator (fun _ : Vec d => K))
  rw [← heU] at hL
  obtain ⟨g, -, hseminorm, htest⟩ := hL hf
  let H : ℝ := C₀ * (3 : ℝ) ^ ((i : ℝ) / 2) * K
  have hH : 0 ≤ H := by unfold H; positivity
  have hgH : holderSeminormOn U (1 / 2) g ≤ ENNReal.ofReal H :=
    hseminorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfnorm (by positivity)))
  have hH' := (holderSeminormOn_le_ofReal_iff hH).1 hgH
  obtain ⟨w₁, hw₁⟩ := exists_isDirichletSolutionAt_cutoff M m i z ω hH'
  obtain ⟨v₁, hv₁⟩ := exists_isDirichletSolutionAt_comparator M i z hH'
  have hw₁' := (liabk5_isDirichletSolutionAt_coeffField M m ω z i w₁ g).2 hw₁
  have herr := hcomp γ hγ hγle M hM δ hδ i z ω hg charge hcharge hsum m him g w₁ v₁ hw₁' hv₁
  obtain ⟨⟨w, hw, hwg⟩, hwt⟩ := hw₁'
  obtain ⟨⟨v, hv, hvg⟩, hvt⟩ := hv₁
  refine ⟨w, v, ⟨hf.mono_exponent le_top, ?_⟩, ⟨hf.mono_exponent le_top, ?_⟩, ?_⟩
  · intro φ
    rw [← integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg
      (fun p => vecDot (matVecMul (coeffField M.nu m ω.1 x) p) (φ.toH1Function.grad x)) (hwg x))]
    exact (hwt φ).trans (by rw [htest φ, neg_neg])
  · intro φ
    rw [← integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg
      (fun p => vecDot (matVecMul (σ • (1 : Mat d)) p) (φ.toH1Function.grad x)) (hvg x))]
    exact (hvt φ).trans (by rw [htest φ, neg_neg])
  · simp_rw [← hw, ← hv]
    refine herr.trans ((mul_le_mul_right hgH _).trans ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hC.le hδ.1.le)
      (inv_nonneg.mpr hσ.le)) (Real.rpow_nonneg (by norm_num) _))]
    apply ENNReal.ofReal_le_ofReal
    unfold H K
    have hpow : (3 : ℝ) ^ (3 * (i : ℝ) / 2) * (3 : ℝ) ^ ((i : ℝ) / 2) = r ^ 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show 3 * (i : ℝ) / 2 + (i : ℝ) / 2 = ((2 * i : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast, zpow_mul']
      rfl
    rw [show C * δ * σ⁻¹ * (3 : ℝ) ^ (3 * (i : ℝ) / 2) *
        (C₀ * (3 : ℝ) ^ ((i : ℝ) / 2) * (σ * (r ^ 2)⁻¹)) =
          C * C₀ * δ * (σ⁻¹ * σ) *
            (((3 : ℝ) ^ (3 * (i : ℝ) / 2) * (3 : ℝ) ^ ((i : ℝ) / 2)) * (r ^ 2)⁻¹) by ring,
      hpow, inv_mul_cancel₀ hσ.ne', mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one, mul_one]

end LagrangianIntermittency
