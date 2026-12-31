module

public import AZCondensed.Local.ShellB.Independence
public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.L2Ambient
import AZCondensed.Local.ShellA.NormSplit
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Fractional.Interpolation
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! The mixed norm of the full forcing on a comparison cube. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (norm_le_vecNorm)
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private noncomputable def shellB_actionCoord (ξ : Vec d) (i : Fin d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ matVecMul A ξ i
      map_add' := fun A B ↦ congrFun (Matrix.add_mulVec A B ξ) i
      map_smul' := fun c A ↦ congrFun (Matrix.smul_mulVec c A ξ) i }

private theorem shellB_cube_l2_le (x : Vec d) (i : ℤ)
    {f : Vec d → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ cube x i, |f y| ≤ c) : normalizedL2On (cube x i) f ≤ c := by
  let U := cube x i
  have hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := Model.cube_isDomain x i
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have h' : MemLp f 2 (volume.restrict U) :=
    MemLp.of_bound hf.aestronglyMeasurable c
      (ae_restrict_of_forall_mem hU.1.measurableSet fun y hy ↦ by
        simpa only [Real.norm_eq_abs] using h y hy)
  refine (normalizedL2On_mono_of_abs_le hU.1.measurableSet h'.integrable_sq
    (integrable_const (c ^ 2)) h).trans_eq ?_
  have hpos : 0 < (volume U).toReal := by
    change 0 < (volume (cube x i)).toReal
    rw [Prelim.volume_cube_toReal]
    positivity
  rw [normalizedL2On_const_of_toReal_pos hpos, abs_of_nonneg hc]

private theorem shellB_stream_term_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z x : Vec d) (m i L : ℤ), L ≤ i →
      cube x i ⊆ cube z m →
      ∀ (K : ShellField d) (ξ : Vec d), euclideanNorm ξ = 1 →
      let f := fun y ↦ matVecMul (K y) ξ
      MemVectorL2 (cube x i) f ∧
        Prelim.fracFullNorm L (cube x i) f ≤ ENNReal.ofReal
          (C * (localCubeControl m (ShellField.translate z K) +
            (3 : ℝ) ^ L * localCubeDerivNorm m (ShellField.translate z K))) := by
  obtain ⟨D, hD, HD⟩ := Prelim.fracFullNorm_le_h1 d
  let C := D * (1 + (d : ℝ) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro z x m i L hLi hsub K ξ hξ f
  let U := cube x i
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_cubeSetAt x i
  have hfSmooth (a : Fin d) : ContDiff ℝ 1 (fun y ↦ f y a) :=
    (shellB_actionCoord ξ a).contDiff.comp (K.contDiff_two.of_le (by norm_num))
  let G (a : Fin d) : H1Function U := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hfSmooth a)
  have he (y : Vec d) (a : Fin d) : G a y = f y a := rfl
  have hJ (y : Vec d) (a b : Fin d) :
      (G a).grad y b = matVecMul (ShellField.deriv K y (basisVec b)) ξ a := by
    change fderiv ℝ ((shellB_actionCoord ξ a) ∘ (K : Vec d → Mat d)) y (basisVec b) = _
    rw [((shellB_actionCoord ξ a).hasFDerivAt.comp y (K.hasFDerivAt y)).fderiv]
    rfl
  have hEuclidean (v : Vec d) : euclideanNorm v = vecNorm v :=
    (euclideanNorm_eq_norm_ofVec v).trans rfl
  have hξ' : vecNorm ξ = 1 := (hEuclidean ξ).symm.trans hξ
  let V := localCubeControl m (ShellField.translate z K)
  let A := localCubeDerivNorm m (ShellField.translate z K)
  have hV : 0 ≤ V := localCubeControl_nonneg _ _
  have hA : 0 ≤ A := localCubeDerivNorm_nonneg _ _
  have hfpt (y : Vec d) (hy : y ∈ U) : euclideanNorm (f y) ≤ V := by
    have hy' : y - z ∈ openCubeSet (originCube d m) := (mem_cubeSetAt_iff).1 (hsub hy)
    have h := Algsuperdiff.Section4.Provider.Annular.matrixOperatorNorm_le_localCubeControl_cubeSet
      m (ShellField.translate z K) (openCubeSet_subset_cubeSet _ hy')
    rw [ShellField.translate_apply, sub_add_cancel] at h
    rw [hEuclidean]
    change vecNorm (matVecMul (K y) ξ) ≤ V
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans (by rwa [hξ', mul_one])
  have hgpt (y : Vec d) (hy : y ∈ U) (a b : Fin d) : |(G a).grad y b| ≤ A := by
    rw [hJ]
    have hcoord (v : Vec d) : |v a| ≤ vecNorm v :=
      (norm_le_pi_norm v a).trans (norm_le_vecNorm v)
    refine (hcoord _).trans ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans ?_)
    rw [hξ', mul_one]
    refine (matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm _ _).trans ?_
    have hb : vecNorm (basisVec b) ≤ 1 := by
      rw [Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecNorm_eq_sqrt_vecNormSq,
        vecNormSq_basisVec, Real.sqrt_one]
    have hA' := matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z m K (hsub hy)
    exact (mul_le_mul_of_nonneg_left hb (ShellField.matrixDerivativeNorm_nonneg _)).trans
      (by rwa [mul_one])
  let J (y : Vec d) : Mat d := fun a ↦ (G a).grad y
  have hJpt (y : Vec d) (hy : y ∈ U) : matrixFrobeniusMagnitude (J y) ≤ (d : ℝ) ^ 2 * A := by
    refine (matrixFrobeniusMagnitude_le_sum_abs _).trans ?_
    calc
      _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, A :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hgpt y hy a b
      _ = _ := by simp [pow_two, mul_assoc]
  have hVec : Continuous (fun y ↦ euclideanNorm (f y)) := by
    simp only [euclideanNorm_eq_norm_ofVec]
    exact ((HilbertVec.ofVecL d).continuous.comp (continuous_pi fun a ↦ (hfSmooth a).continuous)).norm
  have hJac : Continuous (fun y ↦ matrixFrobeniusMagnitude (J y)) := by
    unfold matrixFrobeniusMagnitude
    apply Continuous.sqrt
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
    have h := (hfSmooth a).continuous_fderiv (by simp)
    exact (h.clm_apply continuous_const).pow 2
  have hv := shellB_cube_l2_le x i hVec hV (fun y hy ↦ by
    rw [abs_of_nonneg (euclideanNorm_nonneg _)]; exact hfpt y hy)
  have hg := shellB_cube_l2_le x i hJac (by positivity : 0 ≤ (d : ℝ) ^ 2 * A) (fun y hy ↦ by
    rw [abs_of_nonneg (matrixFrobeniusMagnitude_nonneg _)]; exact hJpt y hy)
  refine ⟨(memLp_pi_iff).2 fun a ↦ (G a).memL2, ?_⟩
  have H := HD x L L i le_rfl hLi G
  simp only [sub_self, zero_div, Real.rpow_zero, mul_one, he] at H
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [C]
  have hd : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
  nlinarith only [hv, hg, hD.le, hV, hA, hd,
    mul_nonneg (by positivity : 0 ≤ D * (3 : ℝ) ^ L) hA,
    mul_nonneg (mul_nonneg hD.le hd) hV,
    mul_nonneg hD.le (sub_nonneg.mpr hv),
    mul_nonneg (by positivity : 0 ≤ D * (3 : ℝ) ^ L) (sub_nonneg.mpr hg)]

/-- Equation (7.21). The slope forcing has mixed norm controlled by the fresh derivative norm.
Adding the forcing difference gives the bound for the full forcing. -/
theorem fresh_full_forcing_norm_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
      L ≤ i → cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d) (ξ : Vec d), euclideanNorm ξ = 1 →
      ∀ g : Vec d → Vec d, MemVectorL2 (cube x i) g →
      let K := ShellField.sum (Finset.Ioc L m) ω
      let S := cube x i
      let σ := ENNReal.ofReal (sigmaBar M L)
      σ⁻¹ * Prelim.fracFullNorm L S g ≤
        ENNReal.ofReal (C * freshShellDerivativeNorm M z L m ω) +
          σ⁻¹ * Prelim.fracFullNorm L S (fun y ↦ g y - matVecMul (K y) ξ) := by
  obtain ⟨C, hC, HC⟩ := shellB_stream_term_le d
  refine ⟨C, hC, ?_⟩
  intro M z x m i L hLi hsub ω ξ hξ g hgL2 K S σ
  let f := fun y ↦ matVecMul (K y) ξ
  have hf := HC z x m i L hLi hsub K ξ hξ
  have hf' : MemVectorL2 S f := hf.1
  have hSdom := Model.cube_isDomain x i
  have hS : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (hSdom.1.measure_pos volume hSdom.2.2).ne' hSdom.2.1.measure_lt_top.ne
  have h := fracFullNorm_add_restrict_le L (show S ⊆ S from le_rfl) hS hS f (g - f) hf' (hgL2.sub hf')
  rw [div_self hS.ne', Real.sqrt_one, ENNReal.ofReal_one, one_mul] at h
  rw [show f + (g - f) = g by abel] at h
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul' le_rfl hf.2).trans ?_
  let K' := ShellField.translate z K
  have hs : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  rw [show σ = ENNReal.ofReal (sigmaBar M L) from rfl,
    ← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  apply ENNReal.ofReal_le_ofReal
  have hnon : 0 ≤ (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m K' :=
    mul_nonneg (by positivity) (localCubeSecondDerivNorm_nonneg _ _)
  unfold freshShellDerivativeNorm
  rw [mul_left_comm (sigmaBar M L)⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnon)
    (inv_nonneg.mpr hs.le)) hC.le

end AZCondensed.Local
