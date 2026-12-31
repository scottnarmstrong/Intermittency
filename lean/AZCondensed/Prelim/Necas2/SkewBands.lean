module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import AZCondensed.Prelim.Necas2.SharpHessian
import AZCondensed.Prelim.Necas2.SkewConvergence
import AZCondensed.Prelim.Necas.SineBands
import AZCondensed.Prelim.Dirichlet.SkewDivergence
import AZCondensed.Prelim.Dirichlet.PoissonEnergy
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Analysis.Calculus.Rademacher
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalComparisonBridges
import Homogenization.PDE.DirichletRHS

/-! # Skew-forced Dirichlet Poisson equations for the frequency bands. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound
open DivergenceFormProcess.Form
open scoped ENNReal NNReal InnerProductSpace Topology Matrix.Norms.Elementwise

namespace AZCondensed.Necas

variable {d : ℕ} {U : Set (Vec d)}

/-- The induced Euclidean derivative of a Lipschitz matrix field, as a map
from a direction to a matrix acting on Euclidean vectors. Coordinate line
derivatives represent the weak derivatives almost everywhere on open sets. -/
@[expose] noncomputable def skewMatrixDerivative (K : Vec d → Mat d) (x : Vec d) :
    HilbertVec d →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
  ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (fun j k ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)))

private theorem skew_memLp_top (hU : IsOpenBoundedConvexDomain U)
    {f : Vec d → ℝ} {M : ℝ≥0} (hf : LipschitzOnWith M f U) :
    MemLp f ⊤ (volumeMeasureOn U) ∧
      ∀ i, MemLp (fun x ↦ lineDeriv ℝ f x (basisVec i)) ⊤ (volumeMeasureOn U) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hm : MemLp g ⊤ (volumeMeasureOn U) := by
    refine memLp_top_of_bound hg.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  refine ⟨MemLp.ae_eq ((ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx ↦ (he hx).symm) hm, ?_⟩
  intro i
  refine MemLp.ae_eq ?_ ((hg.memLp_lineDeriv (μ := volume) (basisVec i)).restrict U)
  filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
  exact (show f =ᶠ[𝓝 x] g from Filter.mem_of_superset (hU.isOpen.mem_nhds hx) he).lineDeriv_eq.symm

private theorem skew_derivative_entry_le (K : Vec d → Mat d) (x : Vec d) (i j k : Fin d) :
    |lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)| ≤ ‖skewMatrixDerivative K x‖ := by
  let e : HilbertVec d := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have happly : skewMatrixDerivative K x e =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (fun j k ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)) := by
    classical
    rw [skewMatrixDerivative, sum_apply]
    simp [ContinuousLinearMap.smulRight_apply, e, EuclideanSpace.proj, PiLp.proj_apply,
      Finset.sum_ite_eq']
  have h := (skewMatrixDerivative K x).le_opNorm e
  rw [happly, he, mul_one] at h
  exact (abs_entry_le_matrixOperatorNorm _ j k).trans h

private theorem skew_matrixCLM_expansion (A : Mat d) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A =
      ∑ j : Fin d, ∑ k : Fin d, A j k • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (Matrix.single j k 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_smul]
  congr 1
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

private theorem skew_matrixCLM_memLp (K : Vec d → Mat d) {p : ℝ≥0∞}
    (hK : ∀ j k, MemLp (fun x ↦ K x j k) p (volumeMeasureOn U)) :
    MemLp (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (K x)) p (volumeMeasureOn U) := by
  let f (j k : Fin d) (x : Vec d) : HilbertVec d →L[ℝ] HilbertVec d :=
    K x j k • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.single j k 1)
  rw [show (fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (K x)) =
    (fun x ↦ ∑ j : Fin d, ∑ k : Fin d, f j k x) from funext fun x ↦ skew_matrixCLM_expansion (K x)]
  refine memLp_finsetSum (f := fun j x ↦ ∑ k : Fin d, f j k x) Finset.univ fun j _ ↦
    memLp_finsetSum (f := f j) Finset.univ fun k _ ↦ ?_
  let T : ℝ →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (Matrix.single j k 1))
  exact T.comp_memLp' (hK j k)

private theorem skew_ae_norm_bound {E : Type*} [SeminormedAddCommGroup E]
    {f : Vec d → E} (hf : eLpNorm f ⊤ (volumeMeasureOn U) ≠ ∞) :
    ∀ᵐ x ∂volumeMeasureOn U, ‖f x‖ ≤ (eLpNorm f ⊤ (volumeMeasureOn U)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volumeMeasureOn U)] with x hx
  rw [← ofReal_norm, ← eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hf)] at hx
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).2 hx

private theorem skew_derivative_finite (K : Vec d → Mat d)
    (hD : ∀ i j k, MemLp (fun x ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)) ⊤ (volumeMeasureOn U)) :
    eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖) (volumeMeasureOn U) ≠ ∞ := by
  let G (i : Fin d) (x : Vec d) : HilbertVec d →L[ℝ] HilbertVec d :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (fun j k ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i))
  have hm (i : Fin d) : MemLp (G i) ⊤ (volumeMeasureOn U) :=
    skew_matrixCLM_memLp _ (hD i)
  let B (i : Fin d) := (eLpNorm (G i) ⊤ (volumeMeasureOn U)).toReal
  have hb : ∀ᵐ x ∂volumeMeasureOn U, ∀ i, ‖G i x‖ ≤ B i :=
    ae_all_iff.2 fun i ↦ skew_ae_norm_bound (hm i).eLpNorm_ne_top
  refine (eLpNormEssSup_lt_top_of_ae_bound
    (C := ∑ i : Fin d, ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * B i) ?_).ne
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (skewMatrixDerivative K x)), skewMatrixDerivative]
  change ‖∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (G i x)‖ ≤ _
  refine (norm_sum_le Finset.univ (fun i : Fin d ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (G i x))).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

private theorem skew_divergence_norm (K : Vec d → Mat d) (x : Vec d) :
    euclideanNorm (fun j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)) ≤
      (d : ℝ)^2 * ‖skewMatrixDerivative K x‖ := by
  let B := ‖skewMatrixDerivative K x‖
  let D : Vec d := fun j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)
  have hcoord (j : Fin d) : |D j| ≤ (d : ℝ) * B := calc
    _ ≤ ∑ i : Fin d, |lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ ↦ skew_derivative_entry_le K x i i j
    _ = _ := by simp
  have hsq : vecNormSq D ≤ (d : ℝ) * ((d : ℝ) * B)^2 := by
    unfold vecNormSq vecDot
    calc
      _ ≤ ∑ _j : Fin d, ((d : ℝ) * B)^2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = _ := by simp
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (by positivity)).mp
  rw [euclideanNorm_sq]
  refine hsq.trans ?_
  have hd : (d : ℝ) ≤ (d : ℝ)^2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
  calc
    _ ≤ (d : ℝ)^2 * ((d : ℝ) * B)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = _ := by ring

private theorem skew_L2_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Vec d → E} {g : Vec d → F} (hf : MemLp f 2 (volumeMeasureOn U))
    (hg : MemLp g 2 (volumeMeasureOn U)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂volumeMeasureOn U, ‖f x‖ ≤ M * ‖g x‖) :
    ‖hf.toLp f‖ ≤ M * ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable h 2)

private theorem skew_energyL2 (hvol : 0 < (volume U).toReal)
    (w : H10Function U) (F : Vec d → Vec d) (hF : MemVectorL2 U F)
    (hw : ∀ t : H10Function U,
      (∫ x in U, vecDot (w.grad x) (t.grad x)) = ∫ x in U, vecDot (F x) (t.grad x)) :
    ‖w.toH1Function.gradToHilbertVectorL2‖ ≤ ‖toHilbertVectorL2OfVecField hF‖ := by
  have hn {g : Vec d → Vec d} (hg : MemVectorL2 U g) :
      Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (g x))) =
        Real.sqrt (volume U).toReal⁻¹ * ‖toHilbertVectorL2OfVecField hg‖ := by
    unfold volumeAverage vecNormSq
    rw [← inner_toHilbertVectorL2OfVecField_eq_integral hg hg, real_inner_self_eq_norm_sq,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have he := (AZCondensed.Prelim.poisson_energy w F hF hw).2.2
  rw [hn w.toH1Function.grad_memVectorL2, hn hF] at he
  exact le_of_mul_le_mul_left he (Real.sqrt_pos.2 (inv_pos.2 hvol))

private theorem skew_hessian_norm {w : H1Function U} (H : HasWeakHessianOn U w) :
    Integrable (fun x ↦ matrixOperatorNorm (fun i j ↦ H.hess i j x) ^ 2)
      (volumeMeasureOn U) ∧
    (∫ x in U, matrixOperatorNorm (fun i j ↦ H.hess i j x) ^ 2) ≤
      ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 := by
  let A : Vec d → Mat d := fun x i j ↦ H.hess i j x
  have hA := (skew_matrixCLM_memLp A (fun i j ↦ H.hess_memL2 i j)).norm
  have hI : Integrable (fun x ↦ matrixOperatorNorm (A x) ^ 2) (volumeMeasureOn U) :=
    hA.integrable_sq
  refine ⟨hI, ?_⟩
  have hF : Integrable (fun x ↦ ∑ i, ∑ j, H.hess i j x ^ 2) (volumeMeasureOn U) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (H.hess_memL2 i j).integrable_sq
  have hpt (x : Vec d) : matrixOperatorNorm (A x) ^ 2 ≤ ∑ i, ∑ j, H.hess i j x ^ 2 := by
    have h := pow_le_pow_left₀ (matrixOperatorNorm_nonneg (A x))
      (matrixOperatorNorm_le_matrixFrobeniusNorm (A x)) 2
    rw [matrixFrobeniusNorm, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _)] at h
    exact h
  refine (integral_mono hI hF hpt).trans_eq ?_
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, HasWeakHessianOn.hessCoordToScalarL2,
        Homogenization.toScalarL2, inner_toLp_eq_integral_mul]
      simp only [pow_two]
    · intro j _
      exact (H.hess_memL2 i j).integrable_sq
  · intro i _
    exact integrable_finsetSum _ fun j _ ↦ (H.hess_memL2 i j).integrable_sq

private theorem skew_band_estimates {a : Vec d} {T : ℝ} [NeZero d] (hT : 0 < T)
    (hvol : 0 < (volume (axisCube a T)).toReal)
    (K : Vec d → Mat d)
    (hK : ∀ i j, ∃ M : ℝ≥0, LipschitzOnWith M (fun x ↦ K x i j) (axisCube a T))
    (hs : ∀ x ∈ axisCube a T, matTranspose (K x) = -K x)
    (hkm : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn (axisCube a T)))
    (hdm : ∀ i j k, MemLp (fun x ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)) ⊤
      (volumeMeasureOn (axisCube a T)))
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volumeMeasureOn (axisCube a T), matrixOperatorNorm (K x) ≤ M)
    (hdb : ∀ᵐ x ∂volumeMeasureOn (axisCube a T), ‖skewMatrixDerivative K x‖ ≤ B)
    (v w : H10Function (axisCube a T))
    (hw : ∀ t : H10Function (axisCube a T),
      (∫ x in axisCube a T, vecDot (w.grad x) (t.grad x)) =
        ∫ x in axisCube a T, vecDot (matVecMul (K x) (v.grad x)) (t.grad x)) :
    let D := fun x j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)
    let f := fun x ↦ -vecDot (D x) (v.grad x)
    ‖w.toH1Function.gradToHilbertVectorL2‖ ≤ M * ‖v.toH1Function.gradToHilbertVectorL2‖ ∧
    ‖w.toH1Function.gradToHilbertVectorL2‖ ≤ (d : ℝ)^2 * B * ‖v.toH1Function.toScalarL2‖ ∧
    ∃ (hf : MemScalarL2 (axisCube a T) f) (H : HasWeakHessianOn (axisCube a T) w.toH1Function),
      WeakPoissonEquationOn (axisCube a T) w.toH1Function f ∧
      Integrable (fun x ↦ matrixOperatorNorm (fun i j ↦ H.hess i j x) ^ 2)
        (volumeMeasureOn (axisCube a T)) ∧
      Real.sqrt (∫ x in axisCube a T, matrixOperatorNorm (fun i j ↦ H.hess i j x) ^ 2) ≤
        ‖Homogenization.toScalarL2 hf‖ ∧
      ‖Homogenization.toScalarL2 hf‖ ≤ (d : ℝ)^2 * B * ‖v.toH1Function.gradToHilbertVectorL2‖ := by
  let U := axisCube a T
  have hU := isOpenBoundedConvexDomain_axisCube a T
  have hUne : U.Nonempty := by
    refine ⟨fun i ↦ a i + T / 2, ?_⟩
    simp only [U, axisCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
    intro i
    constructor <;> linarith
  let D := fun x j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)
  let Dh : Fin d → Vec d → Mat d := fun i x j k ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i)
  let f := fun x ↦ -vecDot (D x) (v.grad x)
  let G := fun x ↦ v.toFun x • D x
  have hf : MemScalarL2 U f :=
    (memScalarL2_vecDot_matWeakDiv (Dh := Dh) hdm v.toH1Function.grad_memL2).neg
  have hG : MemVectorL2 U G := MemLp.of_eval fun j ↦
    (v.toH1Function.memL2.fun_mul (r := 2) (memLp_finsetSum _ fun i _ ↦ hdm i i j))
  have hdb' : ∀ᵐ x ∂volumeMeasureOn U, euclideanNorm (D x) ≤ (d : ℝ)^2 * B := by
    filter_upwards [hdb] with x hx
    exact (skew_divergence_norm K x).trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  have hGbound : ‖toHilbertVectorL2OfVecField hG‖ ≤ (d : ℝ)^2 * B * ‖v.toH1Function.toScalarL2‖ := by
    apply skew_L2_norm_le (memHilbertVectorL2_hilbertifyVecField hG) v.toH1Function.memL2 (by positivity)
    filter_upwards [hdb'] with x hx
    change ‖HilbertVec.ofVec (v.toFun x • D x)‖ ≤ _ * ‖v.toFun x‖
    rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hfbound : ‖Homogenization.toScalarL2 hf‖ ≤ (d : ℝ)^2 * B * ‖v.toH1Function.gradToHilbertVectorL2‖ := by
    apply skew_L2_norm_le hf (memHilbertVectorL2_hilbertifyVecField v.toH1Function.grad_memVectorL2) (by positivity)
    filter_upwards [hdb'] with x hx
    change ‖-vecDot (D x) (v.grad x)‖ ≤ _ * ‖HilbertVec.ofVec (v.grad x)‖
    rw [norm_neg, Real.norm_eq_abs, ← euclideanNorm_eq_norm_ofVec]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) hB) (euclideanNorm_nonneg _))).mp
    rw [sq_abs, mul_pow, euclideanNorm_sq]
    refine (sq_vecDot_le_vecNormSq_mul_vecNormSq _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (vecNormSq_nonneg _)
    rw [← euclideanNorm_sq]
    exact pow_le_pow_left₀ (euclideanNorm_nonneg _) hx 2
  have htest (χ : Vec d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
      (hc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :=
    AZCondensed.Prelim.skew_divergence hU hUne K hK hs v.toH1Function 0 χ hχ hc hχU
  have hp : WeakPoissonEquationOn U w.toH1Function f := by
    intro χ hχ hc hχU
    let t := H10Function.ofContDiff hU.isOpen hχ hc hχU
    have ht := hw t
    change (∫ x in U, vecDot (w.grad x) (euclideanGradient χ x)) =
      ∫ x in U, vecDot (matVecMul (K x) (v.grad x)) (euclideanGradient χ x) at ht
    rw [ht]
    simp_rw [vecDot_comm (matVecMul _ _) (euclideanGradient _ _)]
    rw [(htest χ hχ hc hχU).1, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp [f, D]; ring
  have htestG : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ U → (∫ x in U, vecDot (G x) (euclideanGradient χ x)) = ∫ x in U, f x * χ x := by
    intro χ hχ hc hχU
    have he := (htest χ hχ hc hχU).2
    rw [← integral_neg] at he
    simpa only [G, vecDot_smul_left, sub_zero, f, neg_mul, mul_comm (χ _)] using he.symm
  have heG := h10WeakEquationOn_of_contDiff_tests hU.isOpen hG hf htestG
  have hewG (t : H10Function U) : (∫ x in U, vecDot (w.grad x) (t.grad x)) =
      ∫ x in U, vecDot (G x) (t.grad x) := (hp.h10 hU.isOpen hf t).trans (heG t).symm
  have hKflux := memVectorL2_skew_flux hkm v.toH1Function.grad_memVectorL2
  refine ⟨(skew_energyL2 hvol w _ hKflux hw).trans (norm_skew_flux_le hkm _ hM hb),
    (skew_energyL2 hvol w _ hG hewG).trans hGbound, ?_⟩
  obtain ⟨H, hH⟩ := exists_weakHessian_axisCube hT w hf hp
  obtain ⟨hi, hle⟩ := skew_hessian_norm H
  refine ⟨hf, H, hp, hi, ?_, hfbound⟩
  calc
    _ ≤ Real.sqrt (∫ x in U, f x ^ 2) := Real.sqrt_le_sqrt (hle.trans hH)
    _ = _ := by
      have hnorm : ‖Homogenization.toScalarL2 hf‖ ^ 2 = ∫ x in U, f x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Homogenization.toScalarL2, inner_toLp_eq_integral_mul]
        simp only [pow_two]
      rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- Lemma 3.2 (skew bands). The skew-forced Poisson solutions sum in the zero-trace Sobolev graph.
Their gradients obey the top-band energy estimate and the lower-band divergence estimate. The
Hessian estimate is valid on every band. All the L² quantities use unnormalized volume, which
cancels on both sides of each of the paper's inequalities. The estimates hold for any convergent H¹₀
decomposition, in particular the Dirichlet sine bands. -/
theorem exists_skew_poisson_band_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (K : Vec d → Mat d),
        (∀ i j, ∃ M : ℝ≥0, LipschitzOnWith M (fun x ↦ K x i j) (cube z k)) →
        (∀ x ∈ cube z k, matTranspose (K x) = -K x) →
        ∀ (v w : H10Function (cube z k))
          (V W : {j : ℤ // j ≤ L} → H10Function (cube z k)),
          HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (V j)) (ZeroTraceSobolev.ofH10Function v) →
          (∀ t : H10Function (cube z k),
            (∫ x in cube z k, vecDot (w.grad x) (t.grad x)) =
              ∫ x in cube z k, vecDot (matVecMul (K x) (v.grad x)) (t.grad x)) →
          (∀ j (t : H10Function (cube z k)),
            (∫ x in cube z k, vecDot ((W j).grad x) (t.grad x)) =
              ∫ x in cube z k, vecDot (matVecMul (K x) ((V j).grad x)) (t.grad x)) →
          let M := eLpNormEssSup (fun x ↦ matrixOperatorNorm (K x)) (volumeMeasureOn (cube z k))
          let B := eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖) (volumeMeasureOn (cube z k))
          let D := fun x j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)
          M ≠ ∞ ∧ B ≠ ∞ ∧
          HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (W j)) (ZeroTraceSobolev.ofH10Function w) ∧
          ∀ j : {j : ℤ // j ≤ L},
            let f := fun x ↦ -vecDot (D x) ((V j).grad x)
            (j.1 = L → ‖(W j).toH1Function.gradToHilbertVectorL2‖ ≤
              M.toReal * ‖(V j).toH1Function.gradToHilbertVectorL2‖) ∧
            (j.1 < L → ‖(W j).toH1Function.gradToHilbertVectorL2‖ ≤
              C * B.toReal * ‖(V j).toH1Function.toScalarL2‖) ∧
            ∃ (hf : MemScalarL2 (cube z k) f)
              (H : HasWeakHessianOn (cube z k) (W j).toH1Function),
              WeakPoissonEquationOn (cube z k) (W j).toH1Function f ∧
              Integrable (fun x ↦ matrixOperatorNorm (fun i l ↦ H.hess i l x) ^ 2)
                (volumeMeasureOn (cube z k)) ∧
              Real.sqrt (∫ x in cube z k, matrixOperatorNorm (fun i l ↦ H.hess i l x) ^ 2) ≤
                ‖Homogenization.toScalarL2 hf‖ ∧
              ‖Homogenization.toScalarL2 hf‖ ≤ C * B.toReal * ‖(V j).toH1Function.gradToHilbertVectorL2‖ := by
  refine ⟨(d : ℝ)^2, pow_pos (Nat.cast_pos.2 (NeZero.pos d)) 2, ?_⟩
  intro z k L _hL
  rw [AZCondensed.Prelim.cube_eq_axisCube]
  intro K hK hs v w V W hV hw hW
  let a : Vec d := fun i ↦ z i - (3 : ℝ)^k / 2
  let T : ℝ := (3 : ℝ)^k
  let U := axisCube a T
  have hT : 0 < T := by positivity
  have hvol : 0 < (volume U).toReal := by
    rw [← show cube z k = U from AZCondensed.Prelim.cube_eq_axisCube z k,
      AZCondensed.Prelim.volume_cube_toReal]
    positivity
  have hU := isOpenBoundedConvexDomain_axisCube a T
  have hkm (i j : Fin d) : MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U) :=
    (skew_memLp_top hU (hK i j).choose_spec).1
  have hdm (i j k : Fin d) : MemLp (fun x ↦ lineDeriv ℝ (fun y ↦ K y j k) x (basisVec i))
      ⊤ (volumeMeasureOn U) := (skew_memLp_top hU (hK j k).choose_spec).2 i
  let M := eLpNormEssSup (fun x ↦ matrixOperatorNorm (K x)) (volumeMeasureOn U)
  let B := eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖) (volumeMeasureOn U)
  have hmo : MemLp (fun x ↦ matrixOperatorNorm (K x)) ⊤ (volumeMeasureOn U) :=
    (skew_matrixCLM_memLp K hkm).norm
  have hM : M ≠ ∞ := (eLpNormEssSup_le_eLpNorm_top.trans_lt hmo.eLpNorm_lt_top).ne
  have hB : B ≠ ∞ := skew_derivative_finite K hdm
  have hb : ∀ᵐ x ∂volumeMeasureOn U, matrixOperatorNorm (K x) ≤ M.toReal := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ matrixOperatorNorm (K x))
      (volumeMeasureOn U)] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (matrixOperatorNorm_nonneg _)] at hx
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hM).2 hx |>.trans_eq'
      (ENNReal.toReal_ofReal (matrixOperatorNorm_nonneg _))
  have hdb : ∀ᵐ x ∂volumeMeasureOn U, ‖skewMatrixDerivative K x‖ ≤ B.toReal := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖)
      (volumeMeasureOn U)] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (skewMatrixDerivative K x))] at hx
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hB).2 hx |>.trans_eq'
      (ENNReal.toReal_ofReal (norm_nonneg _))
  refine ⟨hM, hB, hasSum_skew_poisson hU K hkm hs ENNReal.toReal_nonneg hb v w V W hV hw hW, ?_⟩
  intro j
  obtain ⟨h1, h2, h3⟩ := skew_band_estimates hT hvol K hK hs hkm hdm M.toReal B.toReal
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hb hdb (V j) (W j) (hW j)
  exact ⟨fun _ ↦ h1, fun _ ↦ h2, h3⟩

end AZCondensed.Necas
