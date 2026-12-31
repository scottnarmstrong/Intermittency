module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Composite.BlockGauges

/-! # The expansion load gauge of the actual upper shell band -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Provider.BadEvents
open Homogenization MeasureTheory Interfaces.Blocksetup Blocks CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

private theorem omission_essSup_le_derivative_sup {d : ℕ} (z : Vec d) (r : ℝ) (hr : 0 < r)
    {f : Vec d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    let Q := openCube z r
    let B := ⨆ x : Q, f x.1
    0 ≤ B ∧ eLpNorm f ∞ (volume.restrict Q) ≤ ENNReal.ofReal B := by
  intro Q B
  have hc : IsCompact (closure Q) := by
    change IsCompact (closure (openCube z r))
    rw [Classical.closure_openCube_eq_supClosedBall _ hr]
    exact isCompact_closedBall _ _
  have hb : BddAbove (Set.range fun x : Q => f x.1) :=
    (hc.image hf).bddAbove.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, subset_closure x.2, rfl⟩)
  have he : Q = Metric.ball z (r / 2) := Classical.openCube_eq_supBall z hr
  have hz : z ∈ Q := he.symm ▸ Metric.mem_ball_self (half_pos hr)
  refine ⟨(hn z).trans (le_ciSup hb ⟨z, hz⟩), ?_⟩
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem (he ▸ measurableSet_ball)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
  exact le_ciSup hb ⟨x, hx⟩

/-- The normalized gauge built with the essential spatial suprema is
bounded by the upper shell derivative size in the block moment estimate. -/
theorem omission_shell_load_gauge {d : ℕ} (j : ℤ) (z : Vec d)
    {σ : ℝ} (hσ : 0 < σ) (S : ShellField d) :
    forcingHolderGauge j σ (openCube z ((3 : ℝ) ^ j)) S ≤
      ENNReal.ofReal (blockDerivativeSize j z (ShellField.scale σ⁻¹ S)) := by
  let Q := openCube z ((3 : ℝ) ^ j)
  let c := σ⁻¹
  let T := ShellField.scale c S
  let f := fun x => ShellField.matrixDerivativeNorm (S.deriv x)
  let g := fun x => ShellField.matrixSecondDerivativeNorm (S.secondDeriv x)
  have hc : 0 ≤ c := inv_nonneg.mpr hσ.le
  have hD (R : ShellField d) : fderiv ℝ (R : Vec d → Mat d) = R.deriv :=
    funext fun x => (R.hasFDerivAt x).fderiv
  have hE (R : ShellField d) : fderiv ℝ (R.deriv : Vec d → ShellField.MatrixDerivative d) = R.secondDeriv :=
    funext fun x => (R.deriv_hasFDerivAt x).fderiv
  have hf := omission_essSup_le_derivative_sup z ((3 : ℝ) ^ j) (by positivity)
    (ShellField.matrixDerivativeNorm_continuous.comp S.deriv.continuous)
    (fun x => ShellField.matrixDerivativeNorm_nonneg (S.deriv x))
  have hg := omission_essSup_le_derivative_sup z ((3 : ℝ) ^ j) (by positivity)
    (ShellField.matrixSecondDerivativeNorm_continuous.comp S.secondDeriv.continuous)
    (fun x => ShellField.matrixSecondDerivativeNorm_nonneg (S.secondDeriv x))
  unfold forcingHolderGauge blockDerivativeSize
  change _ ≤ ENNReal.ofReal ((3 : ℝ) ^ j *
    (⨆ x : Q, ShellField.matrixDerivativeNorm (fderiv ℝ (T : Vec d → Mat d) x.1)) +
    (3 : ℝ) ^ (2 * j) *
      (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ (T : Vec d → Mat d)) x.1)))
  rw [hD S, hD T]
  erw [hE S, hE T]
  have hscale : (3 : ℝ) ^ j * (⨆ x : Q, ShellField.matrixDerivativeNorm (T.deriv x.1)) +
      (3 : ℝ) ^ (2 * j) * (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (T.secondDeriv x.1)) =
      c * ((3 : ℝ) ^ j * (⨆ x : Q, f x.1) + (3 : ℝ) ^ (2 * j) * (⨆ x : Q, g x.1)) := by
    simp only [T, ShellField.scale_deriv, ShellField.scale_secondDeriv,
      matrixDerivativeNorm_smul_of_nonneg hc, matrixSecondDerivativeNorm_smul_of_nonneg hc,
      ← Real.mul_iSup_of_nonneg hc, f, g]
    ring
  change ENNReal.ofReal c *
    (ENNReal.ofReal ((3 : ℝ) ^ j) * eLpNorm f ∞ (volume.restrict Q) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * j)) * eLpNorm g ∞ (volume.restrict Q)) ≤ _
  have hf₀ : 0 ≤ (⨆ x : Q, f x.1) := hf.1
  have hg₀ : 0 ≤ (⨆ x : Q, g x.1) := hg.1
  have hf' : eLpNorm f ∞ (volume.restrict Q) ≤ ENNReal.ofReal (⨆ x : Q, f x.1) := hf.2
  have hg' : eLpNorm g ∞ (volume.restrict Q) ≤ ENNReal.ofReal (⨆ x : Q, g x.1) := hg.2
  rw [hscale, ENNReal.ofReal_mul hc, ENNReal.ofReal_add (mul_nonneg (by positivity) hf₀)
    (mul_nonneg (by positivity) hg₀), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right hf' _) (mul_le_mul_right hg' _)) _

/-- For either orientation the large-box forcing gauge is bounded by the
same normalized upper-band derivative observable. -/
theorem omission_upper_shell_load_gauge {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h h₀ j : ℤ)
    (adjoint : Bool) (ω : ShellSequence d) :
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B : Vec d → Mat d := normalizedUpperBlock P hP ν m h h₀ ω
    let H : Vec d → Mat d := fun x => (if adjoint then -1 else 1 : ℝ) • finiteShellIncrement ω (m + h₀) (m + h) x
    ContDiff ℝ 2 H ∧ (∀ x, (H x).transpose = -H x) ∧
      forcingHolderGauge j σ (openCube (0 : Vec d) ((3 : ℝ) ^ j)) H ≤
        ENNReal.ofReal (blockDerivativeSize j 0 B) := by
  intro σ B H
  let S := ShellField.sum (Finset.Ioc (m + h₀) (m + h)) ω
  let T := ShellField.scale σ⁻¹ S
  let U := if adjoint then ShellField.negate S else S
  have hs : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hS (x : Vec d) : S x = finiteShellIncrement ω (m + h₀) (m + h) x := by
    rw [finiteShellIncrement_eq_sum]
    rfl
  have hH : H = (U : Vec d → Mat d) := by
    funext x
    change (if adjoint then -1 else 1 : ℝ) • finiteShellIncrement ω (m + h₀) (m + h) x = U x
    rw [← hS]
    cases adjoint <;> simp [U, ShellField.negate_apply]
  have hB : B = (T : Vec d → Mat d) := by
    funext x
    change σ⁻¹ • finiteShellIncrement ω (m + h₀) (m + h) x = T x
    rw [← hS, ShellField.scale_apply]
  refine ⟨hH.symm ▸ U.contDiff_two, fun x => hH.symm ▸ U.skew x, ?_⟩
  rw [hH, hB]
  apply (omission_shell_load_gauge j 0 hs U).trans
  cases adjoint
  · exact le_rfl
  have hne : ShellField.scale σ⁻¹ U = ShellField.negate T := by
    apply ShellField.ext
    intro x
    change ShellField.scale σ⁻¹ (ShellField.negate S) x = ShellField.negate (ShellField.scale σ⁻¹ S) x
    rw [ShellField.scale_apply, ShellField.negate_apply, ShellField.negate_apply, ShellField.scale_apply,
      smul_neg]
  rw [hne]
  apply le_of_eq
  congr 1
  have hb : cubeBasePoint (originCube d j) = 0 := by
    ext i
    simp [cubeBasePoint, originCube]
  have hj : (originCube d j).scale = j := rfl
  simpa only [hb, hj] using Composite.composite_blockDerivativeSize_negate (originCube d j) T

end SpontaneousStochasticity.Omit
