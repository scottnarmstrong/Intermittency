module

public import SpontaneousStochasticity.LocalBlock.ForcedCellError
public import SpontaneousStochasticity.LocalBlock.GoodCutoffData
import all SpontaneousStochasticity.Holderlocal.SignedIndex
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # The forced Dirichlet error under the raw child ellipticity test -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch02 (TriadicCoeffFamily)
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem localBlock_modernLower_comparison {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) :
    (Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      (800 * Real.exp 4) * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1) a)⁻¹ := by
  have ht : (0 : ℝ) < 1 / 32 := by norm_num
  have hts : (1 / 32 : ℝ) < 1 / 4 := by norm_num
  have hq : (1 : ℝ) ≤ 2 := by norm_num
  have hmono : (Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤
      (Book.Ch02.lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ :=
    (inv_le_inv₀ (Book.Ch02.lambdaSq_finite_pos Q a (ht.trans hts) hq)
      (Book.Ch02.lambdaSq_finite_pos Q a ht hq)).2 (Book.Ch02.lambdaSq_finite_mono Q a ht hts hq)
  have he := Book.Ch02.lambdaSqFinite_inv_le_change_exponent Q a (s := 1 / 32) (p := 1) (q := 2)
    ht (by norm_num) le_rfl hq
  refine hmono.trans (he.trans_eq ?_)
  rw [show (2 : ℝ) / 2 - 2 / 1 = -1 by norm_num]
  change (25 * Real.exp 4) * ((1 / 32 : ℝ) ^ (-1 : ℝ)) * _ = _
  rw [Real.rpow_neg_one, one_div, inv_inv]
  ring

private theorem localBlock_legacyLower_comparison {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (A : CoeffField d)
    (he : Internal.Ch02.BookCh02.pointwiseCoeffField (Book.Ch02.cubeDomain Q) (a.coeffOn Q)
      =ᵐ[volume.restrict (cubeSet Q)] A) :
    (Homogenization.lambdaSq Q (1 / 4) (.finite 2) A)⁻¹ ≤
      d * ((800 * Real.exp 4) * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1) a)⁻¹) := by
  let a₀ := Internal.Ch02.BookCh02.pointwiseCoeffField (Book.Ch02.cubeDomain Q) (a.coeffOn Q)
  have heq : Homogenization.lambdaSq Q (1 / 4) (.finite 2) a₀ =
      Homogenization.lambdaSq Q (1 / 4) (.finite 2) A :=
    Holderlocal.holderlocal_legacy_lower_congr he
  rw [← heq]
  exact (Book.Ch02.old_lambdaSq_two_inv_le_dim_mul_pointwiseCoeffField Q a
    (s := 1 / 4) (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (localBlock_modernLower_comparison Q a) (Nat.cast_nonneg d))

/-- The good cutoff test controls the lower ellipticity index used by the zero-trace forcing
estimate. -/
theorem localBlock_cutoff_legacyLower_le {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
    (m j : ℤ) (z : Vec d) (b : Bool) (T : ℝ) :
    let Q := originCube d j
    let U := openCube z ((3 : ℝ) ^ j)
    let σ := effectiveDiffusivity P hP m ν
    let A : CoeffField d := fun y => ν.1 • (1 : Mat d) +
      (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
    letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1
      (CutoffRegularity.localDepth_isCompact_closure j z)
    ω.1 ∈ localBlock_goodEllipticitySet U j z le_rfl m ν σ T →
    σ.1 * (Homogenization.lambdaSq Q (1 / 4) (.finite 2) (fun x => A (x + z)))⁻¹ ≤ (d * (800 * Real.exp 4)) * T := by
  intro Q U σ A h
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  let ω' := Gauge.cutoffSampleOfOmegaReg hγ
    (Gauge.translateOmegaReg z (if b then Gauge.negateOmegaReg ω else ω))
  let a := coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) m ω'
  let a₀ := Internal.Ch02.BookCh02.pointwiseCoeffField (Book.Ch02.cubeDomain Q) (a.coeffOn Q)
  have he : a₀ =ᵐ[volume.restrict (cubeSet Q)] fun x => A (x + z) := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    refine (Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (Book.Ch02.cubeDomain Q) (a.coeffOn Q)).trans ?_
    apply Filter.Eventually.of_forall
    intro x
    have hh := (localBlock_cutoffFamily_coeffOn hP hγ ν ω m j z b (x + z)).1
    rwa [add_sub_cancel_right] at hh
  have hold := localBlock_legacyLower_comparison Q a (fun x => A (x + z)) he
  have hl := (localBlock_goodEllipticity_cutoff hP hγ U j z le_rfl m ν ω T h b).2
  rw [div_eq_mul_inv] at hl
  calc
    _ ≤ σ.1 * (d * ((800 * Real.exp 4) * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1) a)⁻¹)) :=
      mul_le_mul_of_nonneg_left hold σ.2.le
    _ = (d * (800 * Real.exp 4)) * (σ.1 * (Book.Ch02.lambdaSq Q (1 / 32) (.finite 1) a)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end SpontaneousStochasticity.LocalBlock
