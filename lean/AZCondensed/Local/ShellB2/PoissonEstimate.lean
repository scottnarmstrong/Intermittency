module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Prelim.Fractional.Besov
public import Algsuperdiff.Section4.Support.Dirichlet
public import Mathlib.MeasureTheory.Function.EssSup
public import AZCondensed.Local.OneCube.Partition
import AZCondensed.Local.ShellB.Poisson
import AZCondensed.Local.ShellB.Forcing
import AZCondensed.Local.ShellB.Residual
import AZCondensed.Local.OneCube.HarmonicFlux
import AZCondensed.Maximal.Elementary2.AffineInputs
import Algsuperdiff.Section5.Support.CubeCarrier
import AZCondensed.Local.ShellB2.PartitionInputs
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Prelim.Necas3.SkewPoisson
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Mathlib.Analysis.Calculus.Rademacher

/-! Skew correction, forcing and residual bounds in the local comparison. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem skew_cell_budget_eq (z : Vec d) (k L : ℤ) (hLk : L ≤ k) (F : Vec d → Vec d) :
    Necas.poissonBesovBudget z k L F =
      ((∑ᶠ i ∈ cellIndex d L k, ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) / 2))) *
        Prelim.besovNegNorm (1 / 4) (z + (3 : ℝ) ^ L • fun j ↦ (i j : ℝ)) L F ^ (2 : ℕ)) /
        (cellIndex d L k).ncard) ^ (1 / 2 : ℝ) := by
  classical
  have hset : cellIndex d L k = (latticeCubeFinset d L k : Set (Fin d → ℤ)) := by
    ext j
    exact (mem_latticeCubeFinset_iff hLk j).symm
  have hpow : ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) ^ (2 : ℕ) =
      ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) / 2))) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
    congr 2
    push_cast
    ring
  have hdepth : descendantsAtDepth (originCube d k) (k - L).toNat =
      descendantsAtScale (originCube d k) L :=
    (descendantsAtScale_eq_descendantsAtDepth (originCube d k) hLk).symm
  unfold Necas.poissonBesovBudget descendantsENNAverage
  rw [hdepth, descendantsAtScale_originCube_eq_image hLk,
    Finset.card_image_of_injective _ (latticeCube_injective _),
    Finset.sum_image (fun _ _ _ _ h ↦ latticeCube_injective _ h),
    hset, finsum_mem_coe_finset, Set.ncard_coe_finset]
  rw [div_eq_mul_inv, mul_comm ((↑(latticeCubeFinset d L k).card : ℝ≥0∞)⁻¹)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hshift : triadicCubeShift (latticeCube L i) + z =
      z + (3 : ℝ) ^ L • fun j ↦ (i j : ℝ) := by
    ext j
    change (i j : ℝ) * (3 : ℝ) ^ L + z j = z j + (3 : ℝ) ^ L * (i j : ℝ)
    ring
  rw [hshift, mul_pow]
  simpa only [div_eq_mul_inv] using congrArg (· * Prelim.besovNegNorm (1 / 4)
      (z + (3 : ℝ) ^ L • fun j ↦ (i j : ℝ)) L F ^ (2 : ℕ)) hpow

private def coordinateProjection (i j : Fin d) : Mat d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.proj i : Mat d →L[ℝ] (Fin d → ℝ))

private theorem skew_derivative_norm_le (K : CoeffField d) (x : Vec d)
    (hx : DifferentiableAt ℝ K x) :
    ‖Necas.skewMatrixDerivative K x‖ ≤
      (∑ i : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) i‖) *
        ShellField.matrixDerivativeNorm (fderiv ℝ K x) := by
  have hentry (i j k : Fin d) :
      lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i) = (fderiv ℝ K x (basisVec i)) j k := by
    let P := coordinateProjection j k
    have hd : HasFDerivAt (fun y ↦ K y j k) (P.comp (fderiv ℝ K x)) x :=
      P.hasFDerivAt.comp x hx.hasFDerivAt
    rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
    rfl
  simp only [Necas.skewMatrixDerivative, hentry]
  let T (i : Fin d) : HilbertVec d →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (fderiv ℝ K x (basisVec i)))
  change ‖∑ i, T i‖ ≤ _
  refine (norm_sum_le Finset.univ T).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only [T]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _
    (Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.vecNorm_basisVec_le_one i)

section

variable (d J : ℕ) [NeZero d]

private theorem skew_poisson_with_cell_norms :
  let matrixFieldLInf (Q : Set (Vec d)) (K : CoeffField d) : ℝ≥0∞ :=
    essSup (fun x ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (K x))) (volume.restrict Q)
  let matrixDerivativeLInf (Q : Set (Vec d)) (D : Vec d → ShellField.MatrixDerivative d) : ℝ≥0∞ :=
    essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x))) (volume.restrict Q)
  ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (k L : ℤ), L ≤ k →
    ∀ (F : VectorL2 (cube z k)) (v : H10Function (cube z k)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube z k)
        v.toH1Function (fun x ↦ -F x) →
    ∀ (K : CoeffField d),
      (∃ c : NNReal, LipschitzOnWith c K (cube z k)) →
      (∀ x ∈ cube z k, matTranspose (K x) = -K x) →
    ∀ (w : H10Function (cube z k)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube z k)
        w.toH1Function (fun x ↦ -matVecMul (K x) (v.grad x)) →
      let Q := cube z k
      let B := ((∑ᶠ i ∈ cellIndex d L k,
        ENNReal.ofReal ((3 : ℝ) ^ (-((L : ℝ) / 2))) *
        Prelim.besovNegNorm (1 / 4) (z + (3 : ℝ) ^ L • fun j ↦ (i j : ℝ)) L F ^ (2 : ℕ)) /
        (cellIndex d L k).ncard) ^ (1 / 2 : ℝ)
      Prelim.fracFullNorm L Q w.grad ≤
        ENNReal.ofReal C * (matrixFieldLInf Q K +
          ENNReal.ofReal ((3 : ℝ) ^ L) * matrixDerivativeLInf Q (fderiv ℝ K)) * B := by
  intro matrixFieldLInf matrixDerivativeLInf
  obtain ⟨C, hC, HC⟩ := Necas.exists_fracFullNorm_skew_poisson_le d
  let D := 1 + ∑ i : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) i‖
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro z k L hL F v hv K hlip hskew w hw Q B
  obtain ⟨c, hLc⟩ := hlip
  let μ := volume.restrict Q
  have hQ : IsOpen Q := (Model.cube_isDomain z k).1
  have hcoord (i j : Fin d) : ∃ c' : ℝ≥0, LipschitzOnWith c' (fun y ↦ K y i j) Q := by
    have hr : LipschitzWith 1 (fun P : Mat d ↦ P i) := LipschitzWith.eval i
    have hc' : LipschitzWith 1 (fun r : Fin d → ℝ ↦ r j) := LipschitzWith.eval j
    exact ⟨c, by
      simpa only [one_mul, Function.comp_def] using
        hc'.comp_lipschitzOnWith (hr.comp_lipschitzOnWith hLc)⟩
  have hone (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := Matrix.one_mulVec ξ
  have h := HC z k L hL F v (Lp.memLp F)
    (fun ψ ↦ by simpa only [hone, vecDot_neg_left, integral_neg, neg_neg] using hv ψ)
    K hcoord hskew w (fun ψ ↦ by
      simpa only [hone, vecDot_neg_left, integral_neg, neg_neg] using hw ψ)
  rw [skew_cell_budget_eq z k L hL F] at h
  let V := eLpNormEssSup (fun y ↦ Book.Ch02.matrixOperatorNorm (K y)) μ
  let E := eLpNormEssSup (fun y ↦ ‖Necas.skewMatrixDerivative K y‖) μ
  have hV : V = matrixFieldLInf Q K := by
    simp only [V, μ, eLpNormEssSup, matrixFieldLInf, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)]
  have hE : E ≤ ENNReal.ofReal D * matrixDerivativeLInf Q (fderiv ℝ K) := by
    simp only [E, eLpNormEssSup, matrixDerivativeLInf, ← ofReal_norm, Real.norm_eq_abs]
    rw [essSup_eq_sInf]
    apply sInf_le
    simp only [Set.mem_ofPred_eq, ← not_le]
    rw [← ae_iff]
    filter_upwards [hLc.ae_differentiableWithinAt (μ := volume) hQ.measurableSet,
      ae_restrict_mem hQ.measurableSet,
      ENNReal.ae_le_essSup (μ := μ)
        (fun y ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ K y)))] with y hy hyQ hbound
    have hdiff := hy.differentiableAt (hQ.mem_nhds hyQ)
    have hnorm := (skew_derivative_norm_le K y hdiff).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (ShellField.matrixDerivativeNorm_nonneg _))
    simpa only [abs_of_nonneg (norm_nonneg (Necas.skewMatrixDerivative K y))] using
      (ENNReal.ofReal_le_ofReal hnorm).trans
        ((ENNReal.ofReal_mul hD.le).trans_le (mul_le_mul' le_rfl hbound))
  refine h.trans (mul_le_mul' ?_ le_rfl)
  change ENNReal.ofReal (C * (V.toReal + (3 : ℝ) ^ L * E.toReal)) ≤ _
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ L), ENNReal.ofReal_mul hC.le]
  rw [mul_assoc (ENNReal.ofReal C)]
  apply mul_le_mul' le_rfl
  have hVD : ENNReal.ofReal V.toReal ≤ ENNReal.ofReal D * matrixFieldLInf Q K := by
    rw [← hV]
    exact ENNReal.ofReal_toReal_le.trans (le_mul_of_one_le_left' (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hD₁))
  calc
    _ ≤ ENNReal.ofReal D * matrixFieldLInf Q K +
        ENNReal.ofReal ((3 : ℝ) ^ L) * (ENNReal.ofReal D * matrixDerivativeLInf Q (fderiv ℝ K)) :=
      add_le_add hVD (mul_le_mul' le_rfl (ENNReal.ofReal_toReal_le.trans hE))
    _ = _ := by ring

private theorem flux_response_on_cube (z : Vec d) (n : ℤ) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z n) a) (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d))
    (b : CoeffField d) (hb : b = a ∨ b = fun x ↦ matTranspose (a x))
    (f : AHarmonicFunction b (cube z n)) :
    vecNormSq (volumeAverageVec (cube z n) (fun x ↦
      matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
      2 * σ * ν * homogenizationAtom (cube z n) a σ *
        volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)) :=
  Maximal.affine_flux_response_bound
    ⟨cube z n, Algsuperdiff.Section5.Support.isOpenBoundedConvexDomain_cubeSetAt z n,
      (Model.cube_isDomain z n).2.2⟩ a ha ν σ hν hσ hs b hb f

variable (e_local_fresh_perturbation :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ), L < i → i ≤ m →
    ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    ∀ j ∈ cellIndex d L q.2,
      let y := q.1 + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)
      let E := homogenizationError y L (1 / 16) (coeffField M.nu m ω) (sigmaBar M L)
      E = homogenizationError y L (1 / 16)
        (fun y ↦ coeffField M.nu L ω y + ShellField.sum (Finset.Ioc L m) ω y) (sigmaBar M L) ∧
      ENNReal.ofReal E ≤ (C : ℝ≥0∞) * Z * (1 + Z) ^ (2 : ℕ))


include e_local_fresh_perturbation in
/-- Equation (7.19). The mixed fractional norm of the Poisson correction gradient is bounded by the
fresh derivative norm times the cell-error and gradient-size factors. -/
theorem fresh_correction_gradient_bound_of_inputs :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let q := freshComparisonWindow z x m i
      let Q := cube q.1 q.2
      let φ := freshComparisonCorrection M z x m i L hx ω η
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      let σ := ENNReal.ofReal (sigmaBar M L)
      σ⁻¹ * Prelim.fracFullNorm L Q (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) ≤
        (C : ℝ≥0∞) * κ * Z * (1 + Z) ^ (2 : ℕ) * X := by
  exact fresh_poisson_gradient_norm_le_of_inputs d J (skew_poisson_with_cell_norms d)
    (harmonic_flux_besov_bound_of_inputs d (flux_response_on_cube d) Maximal.affine_homogenization_error_hasSum)
    e_local_fresh_perturbation

variable (e_local_fresh_b_split :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let φ := freshComparisonCorrection M z x m i L hx ω η
    let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    let σ := ENNReal.ofReal (sigmaBar M L)
    let g := freshComparisonForcing M z x m i L hx ω η
    let K := ShellField.sum (Finset.Ioc L m) ω
    σ⁻¹ * Prelim.fracFullNorm L (cube x i) (fun y ↦ g y - matVecMul (K y) ξ) ≤
      (C : ℝ≥0∞) * κ * Z + C * (σ⁻¹ * Prelim.fracFullNorm L Q
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))))

include e_local_fresh_perturbation e_local_fresh_b_split in
/-- Equation (7.20). The split bound and Poisson estimate control the difference between the full
forcing and the slope forcing. -/
theorem fresh_forcing_difference_fracFullNorm_le_of_inputs :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      let σ := ENNReal.ofReal (sigmaBar M L)
      let g := freshComparisonForcing M z x m i L hx ω η
      let K := ShellField.sum (Finset.Ioc L m) ω
      σ⁻¹ * Prelim.fracFullNorm L (cube x i) (fun y ↦ g y - matVecMul (K y) ξ) ≤
        (C : ℝ≥0∞) * κ * Z * (1 + Z) ^ (2 : ℕ) * X := by
  exact fresh_forcing_difference_bound_of_inputs d J e_local_fresh_b_split
    (fresh_correction_gradient_bound_of_inputs d J e_local_fresh_perturbation)

include e_local_fresh_perturbation e_local_fresh_b_split in
/-- Equation (7.22). After normalization, the two forcing terms of the partition comparison are
bounded by the fresh norm times the fourth-degree error factor. -/
theorem fresh_partition_forcing_le_of_inputs (hJ : 64 ≤ J) :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
      let B := ENNReal.ofReal (⨆ j : {j // j ∈ cellIndex d L i},
        homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L))
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      let σ := ENNReal.ofReal (sigmaBar M L)
      let g := freshComparisonForcing M z x m i L hx ω η
      let K := ShellField.sum (Finset.Ioc L m) ω
      let S := cube x i
      σ⁻¹ * (B * (1 + B) * Prelim.fracFullNorm L S g +
        ENNReal.ofReal (vectorNormalizedL2On S (fun y ↦ g y - matVecMul (K y) ξ))) ≤
        (C : ℝ≥0∞) * κ * Z * (1 + Z) ^ (4 : ℕ) * X := by
  exact fresh_combined_forcing_bound_of_inputs d J e_local_fresh_b_split
    (fresh_correction_gradient_bound_of_inputs d J e_local_fresh_perturbation)
    homogenizationError_subcube_bounds hJ

variable (e_one_partition :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)))

include e_local_fresh_perturbation e_local_fresh_b_split e_one_partition in
/-- Equation (7.23). Comparison with the harmonic replacement bounds the deterministic residual by
the coarse leading error and the combined forcing error. -/
theorem fresh_harmonic_residual_le_of_inputs (hJ : 64 ≤ J) :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (_hLi : L < i) (_him : i ≤ m)
      (hx : x ∈ cube z (m - 2)) (_hsub : cube x i ⊆ cube z m)
      (ω : ℤ → ShellField d) (_hω : Cutoff.LowerTailGood ω) (η ξ : Vec d) (_hξ : euclideanNorm ξ = 1)
      (u w : H1Function (cube x i))
      (_hu : u.toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M z m ω η)
      (_hw : w.toFun =ᵐ[volume.restrict (cube x i)]
        shellComparisonRemainder M z m (m - L).toNat ω η ξ),
      let S := cube x i
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      ∃ H : H1Function S, IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S w H ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ w y - H y)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (homogenizationError x i (1 / 16)
            (coeffField M.nu L ω) (sigmaBar M L) * Real.sqrt (M.nu / sigmaBar M L) *
            vectorNormalizedL2On S u.grad) + C * κ * Z * (1 + Z) ^ (4 : ℕ) * X := by
  exact fresh_residual_le_of_inputs d J e_one_partition
    (fresh_partition_pair_admissible_of_inputs d J e_local_fresh_b_split hJ)
    (fresh_partition_forcing_le_of_inputs d J e_local_fresh_perturbation
      e_local_fresh_b_split hJ)

include e_local_fresh_perturbation e_local_fresh_b_split e_one_partition in
/-- Lemma 7.1 (difference defect). Subtract the two comparison equations before applying the
partition estimate. The gradient term is that of the difference, while the two forcing costs add. -/
theorem fresh_difference_harmonic_residual_le_of_inputs (hJ : 64 ≤ J) :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (x : Vec d) (i L : ℤ) (_hLi : L < i)
      (z : Fin 2 → Vec d) (m : Fin 2 → ℤ)
      (_him : ∀ a, i ≤ m a) (hx : ∀ a, x ∈ cube (z a) (m a - 2))
      (_hsub : ∀ a, cube x i ⊆ cube (z a) (m a))
      (ω : ℤ → ShellField d) (_hω : Cutoff.LowerTailGood ω) (η : Fin 2 → Vec d) (ξ : Vec d)
      (_hξ : euclideanNorm ξ = 1) (u w : Fin 2 → H1Function (cube x i))
      (_hu : ∀ a, (u a).toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M (z a) (m a) ω (η a))
      (_hw : ∀ a, (w a).toFun =ᵐ[volume.restrict (cube x i)]
        shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a) ξ),
      let S := cube x i
      let κ := fun a ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z a) L (m a) ω)
      let Z := fun a ↦ ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ)
      let X := fun a ↦ ENNReal.ofReal (freshComparisonGradientSize M (z a) x (m a) i L ω (η a))
      ∃ H : H1Function S, IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S (w 0 - w 1) H ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ (w 0 - w 1) y - H y)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (homogenizationError x i (1 / 16)
            (coeffField M.nu L ω) (sigmaBar M L) * Real.sqrt (M.nu / sigmaBar M L) *
            vectorNormalizedL2On S (u 0 - u 1).grad) +
          C * (κ 0 * Z 0 * (1 + Z 0) ^ (4 : ℕ) * X 0 + κ 1 * Z 1 * (1 + Z 1) ^ (4 : ℕ) * X 1) := by
  exact fresh_difference_residual_le_of_inputs d J e_one_partition
    (fresh_partition_pair_admissible_of_inputs d J e_local_fresh_b_split hJ)
    (fresh_partition_forcing_le_of_inputs d J e_local_fresh_perturbation
      e_local_fresh_b_split hJ)

end

end AZCondensed.Local
