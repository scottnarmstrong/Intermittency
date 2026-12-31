module

public import AZCondensed.Homogenization.Inputs.CutoffObservables
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.MeasureTheory.Function.EssSup
import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import AZCondensed.Homogenization.Inputs.CenteredShells
import AZCondensed.Homogenization.Inputs.CenteredShellNorms
import AZCondensed.Homogenization.Inputs.CutoffMoments
import AZCondensed.Homogenization.Inputs.FluxCutoff
import AZCondensed.Homogenization.Inputs.PerturbationEstimates
import AZCondensed.Homogenization.Inputs.SmallCutoff
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Prelim.LocalCube.Parameters
import Algsuperdiff.Section5.Support.SmallGammaRpow
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Support.ErrorAtoms

/-! # The homogenization error above the observation scale -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

section

-- The norms below are the formulas in the MatrixNorms draft.
variable (e_atom_perturb :
    let matrixFieldLInf {d : ℕ} (Q : Set (Vec d)) (K : CoeffField d) :=
      essSup (fun x ↦ ENNReal.ofReal (matrixOperatorNorm (K x))) (volume.restrict Q)
    let matrixDerivativeLInf {d : ℕ} (Q : Set (Vec d))
        (D : Vec d → ShellField.MatrixDerivative d) :=
      essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x))) (volume.restrict Q)
    let matrixSecondDerivativeLInf {d : ℕ} (Q : Set (Vec d))
        (D : Vec d → ShellField.MatrixSecondDerivative d) :=
      essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (D x)))
        (volume.restrict Q)
    ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (m : ℤ) (a : CoeffField d) (ν σ J : ℝ),
      0 < ν → 0 < σ → 64 ≤ J →
      IsUniformlyElliptic (cube z m) a →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
    ∀ (H : CoeffField d) (D : Vec d → ShellField.MatrixDerivative d)
      (DD : Vec d → ShellField.MatrixSecondDerivative d),
      (∀ᵐ x ∂volume.restrict (cube z m), matTranspose (H x) = -H x) →
      MemLp H ⊤ (volume.restrict (cube z m)) →
      MemLp D ⊤ (volume.restrict (cube z m)) →
      MemLp DD ⊤ (volume.restrict (cube z m)) →
      (∀ i j l, HasWeakPartialDerivOn (cube z m) l (fun x ↦ H x i j)
        (fun x ↦ D x (basisVec l) i j)) →
      (∀ i j l r, HasWeakPartialDerivOn (cube z m) r (fun x ↦ D x (basisVec l) i j)
        (fun x ↦ DD x (basisVec r) (basisVec l) i j)) →
      let t := ENNReal.ofReal (homogenizationError z m (1 / J) a σ) +
        ENNReal.ofReal σ⁻¹ * (matrixFieldLInf (cube z m) H +
          ENNReal.ofReal ((3 : ℝ) ^ m) * matrixDerivativeLInf (cube z m) D +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * matrixSecondDerivativeLInf (cube z m) DD)
      ENNReal.ofReal (homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ) ≤
        ENNReal.ofReal C * t * (1 + t) ^ (2 : ℕ))

include e_atom_perturb

private theorem cutoff_perturbation_pointwise (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) :
    ∃ P : ℝ, 0 < P ∧ ∀ (M : ABKModel d) (z : Vec d) (m L : ℤ), m < L →
    let Ω := ℤ → ShellField d
    let Q := cube z m
    let H : Ω → CoeffField d := fun ω x ↦ finiteShellIncrement ω m L x - coarseShellAverage z m L ω
    let g : Ω → ShellField d := fun ω ↦ shellIncrement ω m L
    let f₀ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
      (matrixOperatorNorm (H ω x))) (volume.restrict Q)
    let f₁ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixDerivativeNorm ((g ω).deriv x))) (volume.restrict Q)
    let f₂ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
      (ShellField.matrixSecondDerivativeNorm ((g ω).secondDeriv x))) (volume.restrict Q)
    let σ := sigmaBar M m
    let E₀ : Ω → ℝ := fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω) σ
    let E := fun ω ↦ homogenizationError z m (1 / 16)
      (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω) σ
    let t (ω : Ω) := ENNReal.ofReal (E₀ ω) +
      ENNReal.ofReal σ⁻¹ * (f₀ ω + ENNReal.ofReal ((3 : ℝ) ^ m) * f₁ ω +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * f₂ ω)
    ∀ᵐ ω ∂M.P.toMeasure,
      ENNReal.ofReal (E ω) ≤ ENNReal.ofReal P * t ω * (1 + t ω) ^ (2 : ℕ) := by
  obtain ⟨P, hP, hpert⟩ := e_atom_perturb d hd
  refine ⟨P, hP, ?_⟩
  intro M z m L hmL Ω Q H g f₀ f₁ f₂ σ E₀ E t
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  have hpt : ∀ᵐ ω ∂M.P.toMeasure,
      ENNReal.ofReal (E ω) ≤ ENNReal.ofReal P * t ω * (1 + t ω) ^ (2 : ℕ) := by
    filter_upwards [ae_lowerTailGood M] with ω hω
    have hfield : (fun x ↦ coeffField M.nu m ω x + H ω x) =
        fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω := by
      funext x
      have h := Algsuperdiff.Section4.Support.coefficientCutoff_sub_coefficientCutoff
        M L m ⟨ω, hω⟩ x
      rw [cutoff_sub_cutoff_eq_finiteShellIncrement _ hmL.le] at h
      simp only [H, coeffField, dite_eq_left hω]
      rw [← h]
      abel
    have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (Model.cube_isDomain z m).2.1
    have hsym : ∀ᵐ x ∂volume.restrict Q, symmPart (coeffField M.nu m ω x) =
        M.nu • (1 : Mat d) := Filter.Eventually.of_forall fun x ↦ by
      simp only [coeffField, dite_eq_left hω, symmPart_coefficientCutoff]
    have hskew : ∀ᵐ x ∂volume.restrict Q, matTranspose (H ω x) = -H ω x := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcskew : (coarseShellAverage z m L ω).transpose = -coarseShellAverage z m L ω := by
        ext i j
        have hentries : (fun y : Vec d ↦ finiteShellIncrement ω m L y j i) =
            fun y ↦ -finiteShellIncrement ω m L y i j := by
          funext y
          exact congrFun (congrFun (finiteShellIncrement_skew ω m L y) i) j
        simp only [coarseShellAverage, min_eq_left hmL.le, Matrix.transpose_apply, volumeAverageMat,
          volumeAverage, Matrix.neg_apply, hentries, integral_neg, mul_neg]
      change (finiteShellIncrement ω m L x - coarseShellAverage z m L ω).transpose =
        -(finiteShellIncrement ω m L x - coarseShellAverage z m L ω)
      rw [Matrix.transpose_sub, finiteShellIncrement_skew, hcskew]
      abel
    obtain ⟨hH, hD, hDD, hwD, hwDD⟩ := centered_shell_weak_derivs z m L ω
    have h := hpert z m (coeffField M.nu m ω) M.nu σ J M.nu_pos hσ
      (by exact_mod_cast hJ) ha hsym (H ω) (g ω).deriv (g ω).secondDeriv hskew hH hD hDD hwD hwDD
    rw [hfield] at h
    exact h
  exact hpt

/-- Equation (3.17) (large cutoff). The centered large-shell correction preserves the homogenization
error moment bound, using the deterministic skew perturbation estimate. -/
theorem large_cutoff_error_moment_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    {cstar : ℝ} (hc : 0 < cstar) (hcmax : cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), m < L → 1 ≤ q → q ≤ 3 * γ⁻¹ →
      let E := fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω) (sigmaBar M m)
      AEMeasurable E M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨P, hP, hpert⟩ := cutoff_perturbation_pointwise e_atom_perturb d hd J hJ
  obtain ⟨A, α, hA, hα, hα4, hmatch⟩ := matching_cutoff_error_moment d J hJ hc
  obtain ⟨B, β, hB, hβ, _, hshell⟩ := centered_shell_derivatives_moment d hd hc hcmax
  let C := max 1 (4 * P * (A + B + 9 * (A + B) ^ 3) * Real.sqrt 3)
  refine ⟨C, min α β, le_max_left _ _, lt_min hα hβ, (min_le_left _ _).trans hα4, ?_⟩
  intro γ hγ hγδ M hM hI z m L q hmL hq hqγ E
  let Ω := ℤ → ShellField d
  let Q := cube z m
  let H : Ω → CoeffField d := fun ω x ↦ finiteShellIncrement ω m L x - coarseShellAverage z m L ω
  let g : Ω → ShellField d := fun ω ↦ shellIncrement ω m L
  let f₀ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
    (matrixOperatorNorm (H ω x))) (volume.restrict Q)
  let f₁ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
    (ShellField.matrixDerivativeNorm ((g ω).deriv x))) (volume.restrict Q)
  let f₂ : Ω → ℝ≥0∞ := fun ω ↦ essSup (fun x ↦ ENNReal.ofReal
    (ShellField.matrixSecondDerivativeNorm ((g ω).secondDeriv x))) (volume.restrict Q)
  let w := ENNReal.ofReal ((3 : ℝ) ^ m)
  let v := ENNReal.ofReal ((3 : ℝ) ^ (2 * m))
  let σ := sigmaBar M m
  let E₀ : Ω → ℝ := fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω) σ
  let t (ω : Ω) := ENNReal.ofReal (E₀ ω) +
    ENNReal.ofReal σ⁻¹ * (f₀ ω + w * f₁ ω + v * f₂ ω)
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  have hf₀ : Measurable f₀ := measurable_centered_shell_value_sup z m L hmL.le
  have hf₁ : Measurable f₁ := measurable_centered_shell_derivative_sup z m L
  have hf₂ : Measurable f₂ := measurable_centered_shell_secondDerivative_sup z m L
  let p := 3 * q
  have hp : 1 ≤ p := by dsimp [p]; linarith only [hq]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpγ : p ≤ 9 * γ⁻¹ := by dsimp [p]; linarith only [hqγ]
  have h₀ := hmatch γ hγ (hγδ.trans (min_le_left _ _)) M hM z m p hp hpγ
  have hV : Measurable (fun ω : Ω ↦ f₀ ω + w * f₁ ω + v * f₂ ω) :=
    (hf₀.add (measurable_const.mul hf₁)).add (measurable_const.mul hf₂)
  have ht : AEMeasurable t M.P.toMeasure :=
    (ENNReal.measurable_ofReal.comp_aemeasurable h₀.1).add
      (measurable_const.mul hV).aemeasurable
  have hN : ENNReal.ofReal (σ⁻¹) *
      ((∫⁻ ω, f₀ ω ^ p ∂M.P.toMeasure) ^ (1 / p) +
        w * (∫⁻ ω, f₁ ω ^ p ∂M.P.toMeasure) ^ (1 / p) +
        v * (∫⁻ ω, f₂ ω ^ p ∂M.P.toMeasure) ^ (1 / p)) ≤
      ENNReal.ofReal (B * Real.sqrt (p * γ)) :=
    hshell γ hγ (hγδ.trans (min_le_right _ _)) M hM hI z m L p hmL hp
  have hT : (∫⁻ ω, t ω ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
      ENNReal.ofReal ((A + B) * Real.sqrt (p * γ)) := by
    have hstep := cutoff_sum_moment (μ := M.P.toMeasure) (f := fun ω ↦ ENNReal.ofReal (E₀ ω))
      (ENNReal.measurable_ofReal.comp_aemeasurable h₀.1) hf₀.aemeasurable hf₁.aemeasurable hf₂.aemeasurable
      (c := ENNReal.ofReal (σ⁻¹)) (w := w) (v := v)
      ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hp
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine hstep.trans (add_le_add ?_ hN)
    exact h₀.2
  have hpt : ∀ᵐ ω ∂M.P.toMeasure,
      ENNReal.ofReal (E ω) ≤ ENNReal.ofReal P * t ω * (1 + t ω) ^ (2 : ℕ) :=
    hpert M z m L hmL
  refine ⟨aemeasurable_centered_cutoff_error M z m L hmL.le (by norm_num), ?_⟩
  have hq0 := zero_lt_one.trans_le hq
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae
    (hpt.mono fun _ h ↦ ENNReal.rpow_le_rpow h hq0.le)) (by positivity)).trans ?_
  refine (perturbation_cubic_moment ht hq ENNReal.ofReal_ne_top).trans ?_
  have hS0 : 0 ≤ (A + B) * Real.sqrt (p * γ) := by positivity
  refine (mul_le_mul' le_rfl (add_le_add hT (pow_le_pow_left' hT 3))).trans ?_
  rw [← ENNReal.ofReal_pow hS0, ← ENNReal.ofReal_add hS0 (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpγ9 : p * γ ≤ 9 := by
    have hpγ' := mul_le_mul_of_nonneg_right hpγ hγ.le
    calc
      p * γ ≤ (9 * γ⁻¹) * γ := hpγ'
      _ = 9 := by rw [mul_assoc, inv_mul_cancel₀ hγ.ne', mul_one]
  have hcube : ((A + B) * Real.sqrt (p * γ)) ^ 3 ≤
      9 * (A + B) ^ 3 * Real.sqrt (p * γ) := by
    rw [mul_pow, pow_succ (Real.sqrt (p * γ)), Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hpγ9
      (show 0 ≤ (A + B) ^ 3 * Real.sqrt (p * γ) by positivity)]
  calc
    _ ≤ 4 * P * (((A + B) * Real.sqrt (p * γ)) + 9 * (A + B) ^ 3 * Real.sqrt (p * γ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hcube) (by positivity)
    _ = (4 * P * (A + B + 9 * (A + B) ^ 3) * Real.sqrt 3) * Real.sqrt (q * γ) := by
      rw [show p * γ = 3 * (q * γ) by dsimp [p]; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

private theorem centered_cutoff_error_moment_of_separation (d : ℕ) (hd : 2 ≤ d)
    (J : ℕ) (hJ : 64 ≤ J)
    (hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    {cstar : ℝ} (hc : 0 < cstar) (hcmax : cstar ≤ 3 / 2) :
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
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) := by
  obtain ⟨A, α, hA, hα, hα4, hlarge⟩ :=
    large_cutoff_error_moment_of_inputs e_atom_perturb d hd J hJ hc hcmax
  obtain ⟨B, β, hB, hβ, _, hsmall⟩ := small_cutoff_error_moment d hd J hJ hsep hc
  refine ⟨max A B, min α β, hA.trans (le_max_left _ _), lt_min hα hβ,
    (min_le_left _ _).trans hα4, ?_⟩
  intro γ hγ hγδ M hM hI z m L q hq hqγ
  by_cases hmL : m < L
  · simp only [min_eq_left hmL.le, max_eq_right (sub_nonpos.mpr hmL.le),
      Int.cast_zero, neg_zero, zero_div, Real.rpow_zero]
    obtain ⟨hF, h⟩ := hlarge γ hγ (hγδ.trans (min_le_left _ _)) M hM hI z m L q hmL hq hqγ
    refine ⟨hF, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg γ)))
  · have hLm : L ≤ m := le_of_not_gt hmL
    have hzero (ω : ℤ → ShellField d) : coarseShellAverage z m L ω = 0 := by
      ext i j
      simp [coarseShellAverage, min_eq_right hLm, volumeAverageMat, volumeAverage]
    simp only [hzero, sub_zero, min_eq_right hLm, max_eq_left (sub_nonneg.mpr hLm), Int.cast_sub]
    obtain ⟨hF, h⟩ := hsmall γ hγ (hγδ.trans (min_le_right _ _)) M hM z m L q hLm hq hqγ
    refine ⟨hF, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (by positivity)

/-- Equation (3.17).
The centered cutoff moment estimate in both scale regimes, conditional on skew perturbation. -/
theorem homogenization_centered_cutoff_moment_le_of_inputs (d : ℕ) (hd : 2 ≤ d) :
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
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) := by
  obtain ⟨J, hJ, hsep, _⟩ := Prelim.exists_homogenization_scale_separation d
  exact ⟨J, hJ, fun _ hc hcmax ↦
    centered_cutoff_error_moment_of_separation e_atom_perturb d hd J hJ hsep hc hcmax⟩

/-- Proposition 3.3. The homogenization inputs conditional on the skew perturbation estimate. -/
theorem homogenization_inputs_of_inputs (d : ℕ) (hd : 2 ≤ d) :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) ∧
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  obtain ⟨J, hJ, hsep, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨J, hJ, fun cstar hc ↦ ?_⟩
  obtain ⟨A, α, hA, hα, hα4, hfirst⟩ := matching_cutoff_error_moment d J hJ hc.1
  obtain ⟨B, β, hB, hβ, _, hsecond⟩ :=
    centered_cutoff_error_moment_of_separation e_atom_perturb d hd J hJ hsep hc.1 hc.2
  obtain ⟨_, _, hscalar⟩ := sigmaBar_approximation d hd
  obtain ⟨D, δ, hD, hδ, _, hthird⟩ := hscalar cstar hc.1 hc.2
  let C := max A (max B D)
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  have hB' : B ≤ C := (le_max_left B D).trans (le_max_right A _)
  have hD' : D ≤ C := (le_max_right B D).trans (le_max_right A _)
  obtain ⟨ε, hε, hlog⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := C) (q := 1) (eps := 1 / 4) (by linarith only [hC]) (by norm_num) (by norm_num)
  refine ⟨C, min (min α β) (min δ ε), hC, lt_min (lt_min hα hβ) (lt_min hδ hε),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hα4, ?_⟩
  intro γ hγ hγ0 M hM hI z m L q hq hqγ
  have hα' := hγ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ' := hγ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ' := hγ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε' := hγ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqγ' : q ≤ 9 * γ⁻¹ := hqγ.trans (by linarith only [inv_pos.mpr hγ])
  obtain ⟨h₁m, h₁⟩ := hfirst γ hγ hα' M hM z m q hq hqγ'
  obtain ⟨h₂m, h₂⟩ := hsecond γ hγ hβ' M hM hI z m L q hq hqγ
  obtain ⟨h₃, _, h₄⟩ := hthird γ hγ hδ' M hM hI m
  have hl := hlog γ hγ hε'
  change C * (Real.sqrt γ * |Real.log γ| ^ (1 : ℝ)) ≤ 1 / 4 at hl
  rw [Real.rpow_one, ← mul_assoc] at hl
  exact ⟨h₁m, h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.sqrt_nonneg _))), h₂m,
    h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB' (Real.sqrt_nonneg _)) (by positivity))),
    h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD'
      (Real.sqrt_nonneg _)) (abs_nonneg _)), hl, h₄⟩

end

end AZCondensed
