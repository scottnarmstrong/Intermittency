module

public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Defs.Interface.MatrixNorms
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Model.Basic.Domains
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The restriction error variable

The three groups in the definition of `X` in the proof of Lemma 6.2. The finite shell increment is
the version of `k_j - k_i` used in the cutoff convention. The derivative essential-supremum norms
agree with the shell-tail interface.
-/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

noncomputable section

/-- The local error sum `X` in the proof of the restriction lemma. The
extended nonnegative carrier records finiteness through its moment bound. -/
def restrictionErrorSum (M : ABKModel d) (z : Vec d) (i j : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let V := cube z i
  let k := fun x ↦ Cutoff.finiteShellIncrement ω i j x
  ENNReal.ofReal (sigmaBar M i)⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ i) * matrixDerivativeLInf V (fderiv ℝ k) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * i)) * matrixSecondDerivativeLInf V (fderiv ℝ (fderiv ℝ k))) +
    ENNReal.ofReal (homogenizationError z i (1 / 16) (coeffField M.nu i ω) (sigmaBar M i)) +
    ∑ l ∈ Finset.Ioc i (j - 1), ENNReal.ofReal ((3 : ℝ) ^ (-(l - i))) *
      ENNReal.ofReal (homogenizationError z l (1 / 16)
        (fun x ↦ coeffField M.nu j ω x - coarseShellAverage z l j ω) (sigmaBar M l))

end

/-- Subtracting a spatially constant matrix from the finite cutoff increment
leaves its derivative equal to the sum of the stored shell derivatives. -/
theorem finiteShellIncrement_fderiv_sub_const (ω : ℤ → ShellField d) (i j : ℤ) (A : Mat d) :
    fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x - A) =
      fun x ↦ ∑ l ∈ Finset.Ioc i j, (ω l).deriv x := by
  funext x
  have h := HasFDerivAt.fun_sum (u := Finset.Ioc i j) fun l _ ↦ (ω l).hasFDerivAt x
  have hfun : (fun y ↦ Cutoff.finiteShellIncrement ω i j y - A) =
      fun y ↦ (∑ l ∈ Finset.Ioc i j, ω l y) - A := by
    funext y
    rw [Cutoff.finiteShellIncrement_apply]
    rfl
  rw [hfun]
  exact (h.sub_const A).fderiv

/-- The second derivative of the same centered finite increment. -/
theorem finiteShellIncrement_secondFderiv_sub_const (ω : ℤ → ShellField d) (i j : ℤ) (A : Mat d) :
    fderiv ℝ (fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x - A)) =
      fun x ↦ ∑ l ∈ Finset.Ioc i j, (ω l).secondDeriv x := by
  rw [finiteShellIncrement_fderiv_sub_const]
  funext x
  exact (HasFDerivAt.fun_sum (u := Finset.Ioc i j) fun l _ ↦ (ω l).deriv_hasFDerivAt x).fderiv

/-- On an open set the essential and pointwise suprema of a continuous
nonnegative function coincide. -/
theorem restriction_essSup_open_eq_iSup {U : Set (Vec d)}
    (hU : IsOpen U) {f : Vec d → ℝ≥0∞} (hf : Continuous f) :
    essSup f (volume.restrict U) = ⨆ x : U, f x := by
  apply le_antisymm
  · exact essSup_le_of_ae_le _ (ae_restrict_of_forall_mem hU.measurableSet
      fun x hx ↦ le_iSup_of_le (⟨x, hx⟩ : U) le_rfl)
  · apply iSup_le
    intro x
    by_contra! h
    have hm : volume.restrict U {y | essSup f (volume.restrict U) < f y} = 0 := by
      simpa only [not_le] using (ae_iff.1 (ENNReal.ae_le_essSup (μ := volume.restrict U) f))
    have ho : IsOpen {y | essSup f (volume.restrict U) < f y} :=
      isOpen_lt continuous_const hf
    rw [Measure.restrict_apply ho.measurableSet] at hm
    exact (ne_of_gt ((ho.inter hU).measure_pos (μ := volume) ⟨x.1, h, x.2⟩)) hm

private theorem measurable_essSup_open {Ω : Type*} [MeasurableSpace Ω] {U : Set (Vec d)}
    (hU : IsOpen U) (f : Ω → Vec d → ℝ≥0∞)
    (hf : ∀ x, Measurable (fun ω ↦ f ω x)) (hcont : ∀ ω, Continuous (f ω)) :
    Measurable (fun ω ↦ essSup (f ω) (volume.restrict U)) := by
  simp_rw [restriction_essSup_open_eq_iSup hU (hcont _)]
  have hm := measurable_iSup_of_lowerSemicontinuous (f := fun x : U ↦ fun ω ↦ f ω x)
    (fun x ↦ hf x) (fun ω ↦ ((hcont ω).comp continuous_subtype_val).lowerSemicontinuous)
  convert hm using 1
  funext ω
  rw [iSup_apply]

private theorem restriction_clm_secondCountable (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] :
    SecondCountableTopology (Vec d →L[ℝ] E) :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin d)).toHomeomorph.secondCountableTopology

/-- The first-derivative essential supremum of the finite increment is measurable. -/
theorem measurable_finiteShellIncrement_derivativeLInf (z : Vec d) (i j : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ matrixDerivativeLInf (cube z i)
      (fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x))) := by
  have hderiv (ω : ℤ → ShellField d) : fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x) =
      fun x ↦ ∑ l ∈ Finset.Ioc i j, (ω l).deriv x := by
    simpa only [sub_zero] using finiteShellIncrement_fderiv_sub_const ω i j 0
  simp_rw [matrixDerivativeLInf, hderiv]
  apply measurable_essSup_open (Model.cube_isDomain z i).1
  · intro x
    let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
    let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
    let : SecondCountableTopology (Mat d) := by
      change SecondCountableTopology (Fin d → Fin d → ℝ)
      infer_instance
    let : SecondCountableTopology (ShellField.MatrixDerivative d) := restriction_clm_secondCountable d _
    exact ((ShellField.matrixDerivativeNorm_continuous (d := d)).measurable.comp
      (Finset.measurable_fun_sum _ fun l _ ↦ (ShellField.continuous_eval_deriv x).measurable.comp
        (measurable_pi_apply l))).ennreal_ofReal
  · intro ω
    exact ENNReal.continuous_ofReal.comp (ShellField.matrixDerivativeNorm_continuous.comp
      (continuous_finsetSum _ fun l _ ↦ (ω l).deriv.continuous))

/-- The second-derivative essential supremum of the finite increment is measurable. -/
theorem measurable_finiteShellIncrement_secondDerivativeLInf (z : Vec d) (i j : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ matrixSecondDerivativeLInf (cube z i)
      (fderiv ℝ (fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x)))) := by
  let : NormedAddCommGroup (ShellField.MatrixDerivative d) := shellFieldNormedAddCommGroup d
  let : NormedSpace ℝ (ShellField.MatrixDerivative d) := shellFieldNormedSpace d
  let : ContinuousAdd (ShellField.MatrixSecondDerivative d) :=
    (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ)).toContinuousAdd
  let : MeasurableSpace (ShellField.MatrixSecondDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixSecondDerivative d) := ⟨rfl⟩
  let : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  let hsct : SecondCountableTopology (ShellField.MatrixDerivative d) :=
    restriction_clm_secondCountable d (Mat d)
  let : SecondCountableTopology (ShellField.MatrixSecondDerivative d) :=
    @restriction_clm_secondCountable d (ShellField.MatrixDerivative d) _ _ hsct
  have hderiv (ω : ℤ → ShellField d) : fderiv ℝ (fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x)) =
      fun x ↦ ∑ l ∈ Finset.Ioc i j, (ω l).secondDeriv x := by
    simpa only [sub_zero] using finiteShellIncrement_secondFderiv_sub_const ω i j 0
  have heq (ω : ℤ → ShellField d) : matrixSecondDerivativeLInf (cube z i)
      (fderiv ℝ (fderiv ℝ (fun x ↦ Cutoff.finiteShellIncrement ω i j x))) =
        essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm
          (∑ l ∈ Finset.Ioc i j, (ω l).secondDeriv x))) (volume.restrict (cube z i)) := by
    exact congrArg (matrixSecondDerivativeLInf (cube z i)) (hderiv ω)
  simp_rw [heq]
  apply measurable_essSup_open (Model.cube_isDomain z i).1
  · intro x
    exact ((ShellField.matrixSecondDerivativeNorm_continuous (d := d)).measurable.comp
      (Finset.measurable_fun_sum _ fun l _ ↦ (ShellField.continuous_eval_secondDeriv x).measurable.comp
        (measurable_pi_apply l))).ennreal_ofReal
  · intro ω
    exact ENNReal.continuous_ofReal.comp (ShellField.matrixSecondDerivativeNorm_continuous.comp
      (continuous_finsetSum _ fun l _ ↦ (ω l).secondDeriv.continuous))


private theorem restriction_weight_sum (i k : ℤ) :
    (∑ l ∈ Finset.Ioc i k, (3 : ℝ) ^ (-(l - i))) ≤ 2 := by
  rw [Int.Ioc_eq_finset_map, Finset.sum_map]
  refine (Finset.sum_le_sum (g := fun a : ℕ ↦ (1 / (2 : ℝ)) ^ a) ?_).trans
    (sum_geometric_two_le _)
  intro a _
  change (3 : ℝ) ^ (-((i + 1 + (a : ℤ)) - i)) ≤ (1 / (2 : ℝ)) ^ a
  rw [show -((i + 1 + (a : ℤ)) - i) = -(a : ℤ) - 1 by omega,
    zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one]
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  rw [← inv_pow, ← one_div]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem restriction_eLpNorm'_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (k : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm' (fun ω ↦ k * f ω) r μ = k * eLpNorm' f r μ := by
  simp_rw [eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul'' _ (hf.pow_const r), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show r * (1 / r) = 1 by field_simp, ENNReal.rpow_one]

/-- Equation (6.17). The weighted sum of the derivative and homogenization errors has its
`2q`-moment bounded by a constant times `√(q γ)`. -/
theorem restriction_error_sum_moment_le_of_inputs (d : ℕ)
    (centered_shell_derivative_moments_le : 2 ≤ d →
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → γ ≤ C⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), m < L → 1 ≤ q →
        let Q := cube z m
        let H := fun (ω : ℤ → ShellField d) x ↦
          Cutoff.finiteShellIncrement ω m L x - coarseShellAverage z m L ω
        ENNReal.ofReal (sigmaBar M m)⁻¹ *
          ((∫⁻ ω, matrixFieldLInf Q (H ω) ^ q ∂M.P.toMeasure) ^ (1 / q) +
            ENNReal.ofReal ((3 : ℝ) ^ m) *
              (∫⁻ ω, matrixDerivativeLInf Q (fderiv ℝ (H ω)) ^ q ∂M.P.toMeasure) ^ (1 / q) +
            ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) *
              (∫⁻ ω, matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω))) ^ q
                ∂M.P.toMeasure) ^ (1 / q)) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)))
    (homogenization_centered_cutoff_moment_le : 2 ≤ d →
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) (hcstar' : cstar ≤ 3 / 2) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
      (∫⁻ ω, restrictionErrorSum M z i j ω ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C₁, hC₁, htail⟩ := centered_shell_derivative_moments_le hd cstar hcstar hcstar'
  obtain ⟨J, _, herror⟩ := homogenization_centered_cutoff_moment_le hd
  obtain ⟨C₂, γ₁, hC₂, hγ₁, hγ₁', herror⟩ := herror cstar hcstar hcstar'
  refine ⟨2 * C₁ + 12 * C₂, by positivity, ?_⟩
  intro A hA
  have hApos : 0 < A := by linarith
  refine ⟨min γ₁ (min C₁⁻¹ ((1 / A) ^ 2)), by positivity, ?_⟩
  intro γ M hM hR hγ hγ₀ p hp hpr q hq hqr y z j i _ hgap
  have hγ₁a := hγ₀.trans (min_le_left _ _)
  have hγmax := hγ₁a.trans hγ₁'
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne)))
  have hij : i < j := by
    have hh' : (1 : ℤ) ≤ blockLength γ := by exact_mod_cast hh
    omega
  have hps : p * Real.sqrt γ ≤ 1 :=
    (Maximal.order_range_bounds hγ hγmax hp hpr).1.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num))
  have hs : Real.sqrt γ ≤ 1 / A := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hγ₀.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hqγ : 2 * q ≤ 3 * γ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hγ]
    have hAP : A * (p * Real.sqrt γ) ≤ A := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hps hApos.le
    calc
      _ ≤ 2 * (A * p) * γ := by gcongr
      _ = 2 * (A * (p * Real.sqrt γ)) * Real.sqrt γ := by
        rw [show 2 * (A * (p * Real.sqrt γ)) * Real.sqrt γ =
          2 * (A * p) * (Real.sqrt γ * Real.sqrt γ) by ring, Real.mul_self_sqrt hγ.le]
      _ ≤ 2 * A * (1 / A) := by gcongr
      _ ≤ 3 := by rw [mul_assoc, mul_one_div_cancel hApos.ne', mul_one]; norm_num
  have hr : 1 ≤ 2 * q := by linarith
  have hrpos : 0 < 2 * q := by linarith
  let μ := M.P.toMeasure
  let N := fun f : (ℤ → ShellField d) → ℝ≥0∞ ↦ eLpNorm' f (2 * q) μ
  let Q := cube z i
  let w := fun l : ℤ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(l - i)))
  let k := fun (ω : ℤ → ShellField d) x ↦ Cutoff.finiteShellIncrement ω i j x
  let D₁ := fun ω ↦ matrixDerivativeLInf Q (fderiv ℝ (k ω))
  let D₂ := fun ω ↦ matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (k ω)))
  let a := ENNReal.ofReal ((3 : ℝ) ^ i)
  let b := ENNReal.ofReal ((3 : ℝ) ^ (2 * i))
  let σ := ENNReal.ofReal (sigmaBar M i)⁻¹
  let T := fun ω ↦ σ * (a * D₁ ω + b * D₂ ω)
  let E := fun l L (ω : ℤ → ShellField d) ↦ ENNReal.ofReal
    (homogenizationError z l (1 / 16) (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z l L ω)
      (sigmaBar M l))
  let S := Finset.Ioc i (j - 1)
  let B := ENNReal.ofReal (4 * C₂ * Real.sqrt (q * γ))
  have hsγ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hroot : Real.sqrt (2 * q * γ) ≤ 2 * Real.sqrt (q * γ) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 (by norm_num)) (Real.sqrt_nonneg _)
  have hE (l L : ℤ) (hlL : l ≤ L) : AEMeasurable (E l L) μ ∧ N (E l L) ≤ B := by
    obtain ⟨hm, he⟩ := herror γ hγ hγ₁a M hM hR z l L (2 * q) hr hqγ
    rw [min_eq_left hlL] at hm he
    refine ⟨hm.ennreal_ofReal, ?_⟩
    simp only [N, eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_right (sub_nonpos.mpr hlL), Int.cast_zero, neg_zero, zero_div, Real.rpow_zero]
    calc
      _ ≤ C₂ * (2 * Real.sqrt (q * γ)) * (1 + 1) := by gcongr
      _ = _ := by ring
  have hEii : E i i = fun ω ↦ ENNReal.ofReal
      (homogenizationError z i (1 / 16) (coeffField M.nu i ω) (sigmaBar M i)) := by
    have hzero (ω : ℤ → ShellField d) : coarseShellAverage z i i ω = 0 := by
      ext a b
      simp [coarseShellAverage, volumeAverageMat, volumeAverage]
    simp only [E, hzero, sub_zero]
  have hm₁ : AEMeasurable D₁ μ := (measurable_finiteShellIncrement_derivativeLInf z i j).aemeasurable
  have hm₂ : AEMeasurable D₂ μ := (measurable_finiteShellIncrement_secondDerivativeLInf z i j).aemeasurable
  have hTm : AEMeasurable T μ := aemeasurable_const.mul
    ((aemeasurable_const.mul hm₁).add (aemeasurable_const.mul hm₂))
  have hT : N T ≤ ENNReal.ofReal (2 * C₁ * Real.sqrt (q * γ)) := by
    have ht := htail γ hγ hγmax (hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
      M hM hR z i j (2 * q) hij hr
    let H := fun ω x ↦ k ω x - coarseShellAverage z i j ω
    have h₁ (ω : ℤ → ShellField d) : fderiv ℝ (k ω) = fderiv ℝ (H ω) := by
      trans (fun x ↦ ∑ l ∈ Finset.Ioc i j, (ω l).deriv x)
      · simpa only [k, sub_zero] using finiteShellIncrement_fderiv_sub_const ω i j 0
      · exact (finiteShellIncrement_fderiv_sub_const ω i j _).symm
    have hN₁ : N D₁ = N (fun ω ↦ matrixDerivativeLInf Q (fderiv ℝ (H ω))) :=
      congrArg N (funext fun ω ↦ congrArg (matrixDerivativeLInf Q) (h₁ ω))
    have hN₂ : N D₂ = N (fun ω ↦ matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω)))) :=
      congrArg N (funext fun ω ↦ congrArg (matrixSecondDerivativeLInf Q) (congrArg (fderiv ℝ) (h₁ ω)))
    have ht' : σ * (a * N D₁ + b * N D₂) ≤ ENNReal.ofReal (C₁ * Real.sqrt (2 * q * γ)) := by
      change σ * (N (fun ω ↦ matrixFieldLInf Q (H ω)) +
        a * N (fun ω ↦ matrixDerivativeLInf Q (fderiv ℝ (H ω))) +
        b * N (fun ω ↦ matrixSecondDerivativeLInf Q (fderiv ℝ (fderiv ℝ (H ω))))) ≤ _ at ht
      rw [hN₁, hN₂]
      refine le_trans (mul_le_mul_right ?_ σ) ht
      exact add_le_add le_add_self le_rfl
    calc
      _ = σ * N (fun ω ↦ a * D₁ ω + b * D₂ ω) :=
        restriction_eLpNorm'_const_mul ((aemeasurable_const.mul hm₁).add
          (aemeasurable_const.mul hm₂)) σ hrpos
      _ ≤ σ * (a * N D₁ + b * N D₂) := by
        apply (fun h ↦ mul_le_mul_right h σ)
        change eLpNorm' (fun ω ↦ a * D₁ ω + b * D₂ ω) (2 * q) μ ≤ _
        dsimp only [N]
        rw [← restriction_eLpNorm'_const_mul hm₁ a hrpos,
          ← restriction_eLpNorm'_const_mul hm₂ b hrpos]
        exact eLpNorm'_add_le (aemeasurable_const.mul hm₁).aestronglyMeasurable
          (aemeasurable_const.mul hm₂).aestronglyMeasurable hr
      _ ≤ _ := ht'.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hroot hC₁.le).trans_eq (by ring)))
  have hEm (l : ℤ) (hl : l ∈ S) : AEMeasurable (E l j) μ :=
    (hE l j (by have := (Finset.mem_Ioc.mp hl).2; omega)).1
  have hSm : AEMeasurable (fun ω ↦ ∑ l ∈ S, w l * E l j ω) μ :=
    Finset.aemeasurable_fun_sum _ fun l hl ↦ aemeasurable_const.mul (hEm l hl)
  have hS : N (fun ω ↦ ∑ l ∈ S, w l * E l j ω) ≤ 2 * B := by
    calc
      _ ≤ ∑ l ∈ S, N (fun ω ↦ w l * E l j ω) := by
        have hsum : (fun ω ↦ ∑ l ∈ S, w l * E l j ω) = ∑ l ∈ S, (fun ω ↦ w l * E l j ω) := by
          funext ω
          rw [Finset.sum_apply]
        rw [hsum]
        exact eLpNorm'_sum_le (μ := μ) (s := S) (f := fun l ω ↦ w l * E l j ω)
          (fun l hl ↦ (aemeasurable_const.mul (hEm l hl)).aestronglyMeasurable) hr
      _ ≤ ∑ l ∈ S, w l * B := by
        apply Finset.sum_le_sum
        intro l hl
        dsimp only [N]
        rw [restriction_eLpNorm'_const_mul (hEm l hl) _ hrpos]
        exact mul_le_mul_right (hE l j (by have := (Finset.mem_Ioc.mp hl).2; omega)).2 _
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply (fun h ↦ mul_le_mul_left h B)
        change (∑ l ∈ S, ENNReal.ofReal ((3 : ℝ) ^ (-(l - i)))) ≤ 2
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (restriction_weight_sum i (j - 1))
  have hX : restrictionErrorSum M z i j = fun ω ↦
      T ω + E i i ω + ∑ l ∈ S, w l * E l j ω := by
    rw [hEii]
    rfl
  change N (restrictionErrorSum M z i j) ≤ _
  rw [hX]
  refine (eLpNorm'_add_le (hTm.add (hE i i le_rfl).1).aestronglyMeasurable
    hSm.aestronglyMeasurable hr).trans ?_
  refine (add_le_add (eLpNorm'_add_le hTm.aestronglyMeasurable
    (hE i i le_rfl).1.aestronglyMeasurable hr) le_rfl).trans ?_
  refine (add_le_add (add_le_add hT (hE i i le_rfl).2) hS).trans_eq ?_
  dsimp only [B]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end AZCondensed
