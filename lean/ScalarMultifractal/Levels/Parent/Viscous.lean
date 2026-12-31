module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import IntermittentField.Frozen.Defs.energyTensor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Ext.Readout.Homogenization
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowCD.Energy
import IntermittentField.Frozen.vecDot_energyTensor

/-!
# The energy measures at positive viscosity and the relaxed statement

Source: `sections/07-levels.tex:95-99` (proof of Proposition 7.5, Step 1). At `ν > 0`,
`μ^ν_ξ(E) = σ̄_0^{-1} ∫_E ν |∇u^ν[ξ]|²` and `μ^ν_τ` is the sum over the coordinate directions; here
`ν` is the viscosity of the model. For a relaxed eligible cell `I` of scale `-m` the amplitude
`A_I`, `A_I² = (σ̄_0/σ̄_{-m}) μ^ν(I)/|I|`, is at least `3^{-Cm}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.Parent

variable {d : ℕ} [NeZero d]

/-- `ν |∇u^ν[ξ]|²`, for the solution in `D = □_0` with the cutoff `0` and the boundary value
`ξ · x`. -/
@[expose] noncomputable def energyDensity (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d)
    (x : Vec d) : ℝ :=
  M.nu * vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x)

/-- `μ^ν_ξ(E) = σ̄_0^{-1} ∫_{E ∩ D} ν |∇u^ν[ξ]|²`. -/
@[expose] noncomputable def slopeViscousMeasure (M : ABKModel d) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Measure (Vec d) :=
  (volume.restrict (cube 0 0)).withDensity fun x ↦
    ENNReal.ofReal ((sigmaBar M 0)⁻¹ * energyDensity M ω ξ x)

/-- `μ^ν_ξ` for a unit vector `ξ`, and `μ^ν_τ = ∑_a μ^ν_{e_a}`. -/
@[expose] noncomputable def viscousMeasure (M : ABKModel d) (ω : ℤ → ShellField d)
    (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : Measure (Vec d) :=
  match e with
  | none => ∑ a, slopeViscousMeasure M ω (Pi.single a 1)
  | some ξ => slopeViscousMeasure M ω ξ.1

/-- **The relaxed statement** for the cell `c + □_{-m}`: for `μ^ν_τ` and every `μ^ν_ξ` for which the
cell is relaxed eligible, there are at least `3^{(s-η/2)L}` children with the tolerance `δ` and the
doubling constant `K₀/2`. -/
@[expose] def RelaxedStatement (M : ABKModel d) (H s t η δ : ℝ) (c : Vec d) (m : ℕ)
    (ω : ℤ → ShellField d) : Prop :=
  ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
    RelaxedEligible H (viscousMeasure M ω e) c m →
      HasChildren (viscousMeasure M ω e) c m (s - η / 2) t δ (1 / 2 * doublingConst d)

theorem energyDensity_nonneg (M : ABKModel d) (ω : ℤ → ShellField d) (ξ x : Vec d) :
    0 ≤ energyDensity M ω ξ x :=
  mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)

omit [NeZero d] in
private theorem sigmaBar_pos' (M : ABKModel d) (l : ℤ) : 0 < sigmaBar M l :=
  (Annealed.sigmaBar M l).2

theorem integrableOn_energyDensity (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    IntegrableOn (energyDensity M ω ξ) (cube 0 0) := by
  have hU : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) 0 0
  obtain ⟨u, -, hg, -, -⟩ := TwoLevel.exists_twoLevel_affine_h1 hU (cube_isDomain 0 0)
    (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ
  refine Integrable.congr ((TwoLevel.twoCD_integrable_vecNormSq_grad u).const_mul M.nu) ?_
  filter_upwards [hg] with x hx
  rw [energyDensity, ← hx]

/-- The mass of a set in `D`. -/
theorem slopeViscousMeasure_apply (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hED : E ⊆ cube 0 0) :
    slopeViscousMeasure M ω ξ E =
      ENNReal.ofReal (sigmaBar M 0)⁻¹ * ∫⁻ x in E, ENNReal.ofReal (energyDensity M ω ξ x) := by
  rw [slopeViscousMeasure, withDensity_apply _ hE, Measure.restrict_restrict hE,
    Set.inter_eq_self_of_subset_left hED, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (inv_nonneg.2 (sigmaBar_pos' M 0).le)

/-- The mass of a cube in `D` is `|Q| ξ · 𝕐_Q ξ`, with the energy tensor `𝕐_Q`. -/
theorem slopeViscousMeasure_cube (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d)
    {q : Vec d} {k : ℤ} (hQ : cube q k ⊆ cube 0 0) :
    slopeViscousMeasure M ω ξ (cube q k) = ENNReal.ofReal ((volume (cube q k)).toReal *
      vecDot ξ (matVecMul (energyTensor M 0 (cube q k) ω) ξ)) := by
  have hv : (volume (cube q k)).toReal ≠ 0 := by
    rw [TwoLevel.chain_volume_cube]
    positivity
  have hi := (integrableOn_energyDensity M ω ξ).mono_set hQ
  rw [slopeViscousMeasure_apply M ω ξ (measurableSet_cube _ _) hQ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ energyDensity_nonneg M ω ξ x),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (sigmaBar_pos' M 0).le), vecDot_energyTensor M 0 q k hQ ω ξ,
    volumeAverage, mul_left_comm, mul_inv_cancel_left₀ hv]
  rfl

instance isFiniteMeasure_slopeViscousMeasure (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    IsFiniteMeasure (slopeViscousMeasure M ω ξ) :=
  isFiniteMeasure_withDensity_ofReal ((integrableOn_energyDensity M ω ξ).const_mul _).2

instance isFiniteMeasure_viscousMeasure (M : ABKModel d) (ω : ℤ → ShellField d)
    (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : IsFiniteMeasure (viscousMeasure M ω e) := by
  cases e with
  | none => exact inferInstanceAs (IsFiniteMeasure (∑ a, slopeViscousMeasure M ω (Pi.single a 1)))
  | some ξ => exact isFiniteMeasure_slopeViscousMeasure M ω ξ.1

/-- Each coordinate direction has at most the mass of the trace. -/
theorem slopeViscousMeasure_single_le (M : ABKModel d) (ω : ℤ → ShellField d) (a : Fin d) :
    slopeViscousMeasure M ω (Pi.single a 1) ≤ viscousMeasure M ω none := by
  refine Measure.le_iff.2 fun E _ ↦ ?_
  rw [viscousMeasure, Measure.finsetSum_apply]
  exact Finset.single_le_sum (f := fun a ↦ slopeViscousMeasure M ω (Pi.single a 1) E)
    (fun _ _ ↦ zero_le) (Finset.mem_univ a)

/-- For a relaxed eligible cell the energy in `81 I` is at most `2 K₀ σ̄_0 μ^ν(I)`. It applies to the
solution in the direction `ξ` for `μ^ν_ξ`, and by the previous lemma to every coordinate solution
for `μ^ν_τ`. -/
theorem RelaxedEligible.lintegral_energyDensity_le {M : ABKModel d} {ω : ℤ → ShellField d}
    {e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}} {H : ℝ} {c : Vec d} {m : ℕ}
    (h : RelaxedEligible H (viscousMeasure M ω e) c m) (hc : cube c (4 - (m : ℤ)) ⊆ cube 0 0)
    {ξ : Vec d} (hξ : slopeViscousMeasure M ω ξ ≤ viscousMeasure M ω e) :
    ∫⁻ x in cube c (4 - (m : ℤ)), ENNReal.ofReal (energyDensity M ω ξ x) ≤
      ENNReal.ofReal (2 * doublingConst d * sigmaBar M 0) *
        viscousMeasure M ω e (cube c (-(m : ℤ))) := by
  have hσ := sigmaBar_pos' M 0
  have h0 : (0 : ℝ) ≤ 2 * doublingConst d := by unfold doublingConst; positivity
  have h1 := (hξ (cube c (4 - (m : ℤ)))).trans h.2
  rw [slopeViscousMeasure_apply M ω ξ (measurableSet_cube _ _) hc] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (sigmaBar M 0))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_comm (sigmaBar M 0)] at h2

/-- `A_I`, with `A_I² = (σ̄_0/σ̄_{-m}) μ^ν(I)/|I|`. -/
@[expose] noncomputable def amplitude (M : ABKModel d) (ω : ℤ → ShellField d)
    (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (c : Vec d) (m : ℕ) : ℝ :=
  Real.sqrt (sigmaBar M 0 / sigmaBar M (-(m : ℤ)) *
    ((viscousMeasure M ω e (cube c (-(m : ℤ)))).toReal / ((3 : ℝ) ^ (-(m : ℤ))) ^ d))

/-- **The amplitude is at least a power of the scale**: `A_I ≥ 3^{-Cm}` for a relaxed eligible cell,
with `C = |H| + 2`. -/
theorem exists_le_amplitude (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (H : ℝ) (ω : ℤ → ShellField d)
        (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (c : Vec d) (m : ℕ), 1 ≤ m →
        RelaxedEligible H (viscousMeasure M ω e) c m →
          (3 : ℝ) ^ (-((|H| + 2) * m)) ≤ amplitude M ω e c m := by
  obtain ⟨_, _, γ₀, _, _, hγ₀, h⟩ := Readout.exists_homogenization_rotCube d cstar hcstar
  refine ⟨γ₀, hγ₀.1, fun γ M hM hrot hγ H ω e c m hm he ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hσ := sigmaBar_pos' M (-(m : ℤ))
  have h1 : (1 / 2 : ℝ) ≤ sigmaBar M 0 / sigmaBar M (-(m : ℤ)) := by
    rw [le_div_iff₀ hσ]
    exact ((h γ M hM hrot hγ).2.1 (-(m : ℤ)) 0 (by lia)).1
  have h2 : 1 / 2 * (3 : ℝ) ^ (-(H * m)) ≤ (viscousMeasure M ω e (cube c (-(m : ℤ)))).toReal := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * (3 : ℝ) ^ (-(H * m)))]
    exact ENNReal.toReal_mono (measure_ne_top _ _) he.1
  have h3 : ((3 : ℝ) ^ (-(m : ℤ))) ^ d ≤ 1 :=
    pow_le_one₀ (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by lia))
  have h4 : 1 / 2 * (3 : ℝ) ^ (-(H * m)) ≤
      (viscousMeasure M ω e (cube c (-(m : ℤ)))).toReal / ((3 : ℝ) ^ (-(m : ℤ))) ^ d :=
    h2.trans (le_div_self ENNReal.toReal_nonneg (by positivity) h3)
  refine le_trans ?_ (mul_le_mul h1 h4 (by positivity) (by positivity))
  have h5 : (3 : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]
    norm_num
  calc ((3 : ℝ) ^ (-((|H| + 2) * m))) ^ 2 = 3 ^ (-((|H| + 2) * m) * 2) := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
    _ ≤ 3 ^ (-2 + -(H * m)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self H) (by linarith : (0 : ℝ) ≤ m),
          mul_nonneg (abs_nonneg H) (by linarith : (0 : ℝ) ≤ m)])
    _ = 3 ^ (-(2 : ℝ)) * 3 ^ (-(H * m)) := Real.rpow_add (by norm_num) _ _
    _ ≤ 1 / 4 * 3 ^ (-(H * m)) := by gcongr
    _ = 1 / 2 * (1 / 2 * 3 ^ (-(H * m))) := by ring

end ScalarMultifractal.Levels.Parent
