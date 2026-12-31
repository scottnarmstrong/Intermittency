module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Homogenization.Ambient.Euclidean
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.Translation
public import Homogenization.Multiscale.CubeAverage
import AnomalousScaling.Prelim.Shared.ScalarPoisson
import AnomalousScaling.Block.Potential.Hessian
import AnomalousScaling.Block.Potential.Pairing
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Deterministic.CoarseCaccioppoli.SingleCubeToRaw.HarmonicScalarControls
import Homogenization.Geometry.TriadicPartition
import Homogenization.Sobolev.Foundations.CubePoisson.AnalyticInput
import Homogenization.Sobolev.H1.Translation
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The fresh potential estimate

The finite pairing bound is applied to each matrix entry and each coordinate
of the gradient of the Dirichlet dual test. The sharp Hessian estimate bounds
the Sobolev norm of these tests by the normalized `L²` norm of the potential.
-/

public section

open MeasureTheory MeasureTheory.Measure Homogenization Homogenization.Book.Ch02 Real
open scoped ENNReal

namespace AnomalousScaling.Block.Potential

private theorem abs_entry_le {d : ℕ} (A : Mat d) (i j : Fin d) :
    |A i j| ≤ matrixNorm A := by
  rw [matrixNorm_eq_matrixOperatorNorm]
  exact abs_entry_le_matrixOperatorNorm A i j

private theorem shellDepth_sum {d : ℕ} (Q : TriadicCube d) (A : Vec d → Mat d)
    {k : ℤ} (hk : k ≤ Q.scale) :
    (∑ j ∈ Finset.range (Q.scale - k).toNat, (3 : ℝ) ^ (Q.scale - (j : ℤ)) *
      √(descendantsAverage Q (j + 1) (fun R => matrixNorm (cubeAverageMat R A) ^ 2))) =
    3 * ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
      √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
        ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R A) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => Q.scale - (j : ℤ) - 1) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [Finset.mem_Ico]
    omega
  · intro j _ j' _ he
    omega
  · intro l hl
    have := Finset.mem_Ico.mp hl
    refine ⟨(Q.scale - l - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hle : Q.scale - (j : ℤ) - 1 ≤ Q.scale := by omega
    rw [descendantsAtScale_eq_descendantsAtDepth Q hle]
    have hn : (Q.scale - (Q.scale - (j : ℤ) - 1)).toNat = j + 1 := by omega
    rw [hn, descendantsAverage, ← mul_assoc, ← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 2
    omega

private theorem shell_component_bound {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (φ : H10Function (openCubeSet Q)) (A : Vec d → Mat d)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j)
      (volume.restrict (openCubeSet Q)))
    (hb : ∀ x ∈ openCubeSet Q, matrixNorm (A x) ≤ M)
    {f : Vec d → ℝ} (hf : MemScalarL2 (openCubeSet Q) f)
    (hφ : WeakPoissonEquationOn (openCubeSet Q) φ.toH1Function f)
    (k : ℤ) (hk : k ≤ Q.scale) (i j : Fin d) :
    MemLp (fun x => A x i j) 2 (normalizedCubeMeasure Q) ∧
    |cubeAverage Q (fun x => A x i j * φ.toH1Function.grad x i)| ≤
      3 * (cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 f) *
        ((3 : ℝ) ^ k * M +
          ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
            √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
              ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R A) ^ 2)) := by
  let μ := normalizedCubeMeasure Q
  have haMeas : AEStronglyMeasurable (fun x => A x i j) μ := by
    apply (hA i j).mono_ac
    change ENNReal.ofReal ((cubeVolume Q)⁻¹) • cubeMeasure Q ≪ _
    rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    exact Measure.smul_absolutelyContinuous
  have haBound : ∀ᵐ x ∂μ, ‖A x i j‖ ≤ M := by
    change ∀ᵐ x ∂μ, |A x i j| ≤ M
    apply ae_smul_measure
    rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    exact (ae_restrict_iff' (isOpen_openCubeSet Q).measurableSet).2
      (Filter.Eventually.of_forall fun x hx => (abs_entry_le (A x) i j).trans (hb x hx))
  have haLp : MemLp (fun x => A x i j) 2 μ :=
    MemLp.of_bound haMeas M haBound
  have haNorm : cubeLpNorm Q 2 (fun x => A x i j) ≤ M := by
    have h := eLpNorm_le_of_ae_bound (p := 2) haMeas haBound
    have hμ : μ Set.univ = 1 := normalizedCubeMeasure_apply_univ Q
    rw [hμ, ENNReal.one_rpow, one_mul] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hM)
  refine ⟨haLp, ?_⟩
  let B : ℝ := (3 : ℝ) ^ k * M +
    ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
      √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
        ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R A) ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 f
  have hC : 0 ≤ C :=
    mul_nonneg (cubeBesovW12EmbeddingConstant_nonneg d) (cubeLpNorm_nonneg Q 2 f)
  obtain ⟨u, hu, hu0, hgrad⟩ := exists_poisson_gradient_tests Q φ hf hφ i
  have h := abs_cubeAverage_mul_le_multiscale Q u hu0 _ haLp (Q.scale - k).toNat
  have hh : (fun x => A x i j * u x) = fun x => A x i j * φ.toH1Function.grad x i :=
    funext fun x => congrArg (fun t => A x i j * t) (congrFun hu x)
  rw [hh] at h
  refine h.trans ?_
  have hsum (r : ℕ) :
      √(cubeBesovCircDepthAverage Q 2 (fun x => A x i j) r) ≤
        √(descendantsAverage Q r (fun R => matrixNorm (cubeAverageMat R A) ^ 2)) := by
    apply Real.sqrt_le_sqrt
    unfold cubeBesovCircDepthAverage
    apply descendantsAverage_le_descendantsAverage
    intro R _
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    change |cubeAverageMat R A i j| ^ (2 : ℝ) ≤ _
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le (cubeAverageMat R A) i j) 2
  have hscale : Q.scale - ((Q.scale - k).toNat : ℤ) = k := by omega
  have hcost :
      (3 : ℝ) ^ (Q.scale - ((Q.scale - k).toNat : ℤ)) * cubeLpNorm Q 2 (fun x => A x i j) +
        ∑ r ∈ Finset.range (Q.scale - k).toNat, (3 : ℝ) ^ (Q.scale - (r : ℤ)) *
          √(cubeBesovCircDepthAverage Q 2 (fun x => A x i j) (r + 1)) ≤ 3 * B := by
    rw [hscale]
    refine (add_le_add (mul_le_mul_of_nonneg_left haNorm (by positivity))
      (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hsum (r + 1))
        (by positivity))).trans ?_
    rw [shellDepth_sum Q A hk]
    dsimp [B]
    linarith only [mul_nonneg (show 0 ≤ (3 : ℝ) ^ k by positivity) hM]
  calc
    _ ≤ C * (3 * B) := mul_le_mul
      (mul_le_mul_of_nonneg_left hgrad (cubeBesovW12EmbeddingConstant_nonneg d)) hcost
      (add_nonneg (mul_nonneg (by positivity) (cubeLpNorm_nonneg Q 2 _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))) hC
    _ = 3 * C * B := by ring

private theorem integral_shell_bound {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (φ : H10Function (openCubeSet Q)) (A : Vec d → Mat d)
    (ξ : Vec d) (hξ : euclideanNorm ξ = 1)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j)
      (volume.restrict (openCubeSet Q)))
    (hb : ∀ x ∈ openCubeSet Q, matrixNorm (A x) ≤ M)
    {f : Vec d → ℝ} (hf : MemScalarL2 (openCubeSet Q) f)
    (hφ : WeakPoissonEquationOn (openCubeSet Q) φ.toH1Function f)
    (k : ℤ) (hk : k ≤ Q.scale) :
    |∫ x in openCubeSet Q, vecDot (matVecMul (A x) ξ) (φ.toH1Function.grad x)| ≤
      cubeVolume Q *
        (3 * (d : ℝ) ^ 2 * cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 f) *
        ((3 : ℝ) ^ k * M +
          ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
            √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
              ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R A) ^ 2)) := by
  let B : ℝ := (3 : ℝ) ^ k * M +
    ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
      √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
        ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R A) ^ 2)
  let C := cubeBesovW12EmbeddingConstant d * cubeLpNorm Q 2 f
  have hξ' (j : Fin d) : |ξ j| ≤ 1 := by
    rw [← hξ, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.abs_apply_le_norm (HilbertVec.ofVec ξ) j
  have hpair := shell_component_bound Q φ A M hM hA hb hf hφ k hk
  have hInt (i j : Fin d) :
      IntegrableOn (fun x => ξ j * (A x i j * φ.toH1Function.grad x i)) (openCubeSet Q) volume :=
    ((memL2On_openCubeSet_of_memLp_normalizedCubeMeasure Q (hpair i j).1).integrable_mul
      (φ.toH1Function.grad_memL2 i)).const_mul _
  have hid :
      (∫ x in openCubeSet Q, vecDot (matVecMul (A x) ξ) (φ.toH1Function.grad x)) =
        ∑ i, ∑ j, ξ j * (cubeVolume Q *
          cubeAverage Q (fun x => A x i j * φ.toH1Function.grad x i)) := by
    simp_rw [← setIntegral_openCubeSet_eq_cubeVolume_mul_cubeAverage, ← integral_const_mul]
    have hinner (i : Fin d) :=
      integral_finsetSum Finset.univ (fun j _ => hInt i j)
    simp_rw [← hinner]
    rw [← integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hInt i j))]
    congr 1
    funext x
    simp only [vecDot, matVecMul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hid]
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, cubeVolume Q * (3 * C * B) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (cubeVolume_pos Q).le]
      exact (mul_le_of_le_one_left (mul_nonneg (cubeVolume_pos Q).le (abs_nonneg _))
        (hξ' j)).trans (mul_le_mul_of_nonneg_left (hpair i j).2 (cubeVolume_pos Q).le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d : ℝ) * ((d : ℝ) * (cubeVolume Q * (3 * C * B))) = _
      dsimp [C, B]
      ring

private theorem cube_potential_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (L₀ : ℤ) (σ : ℝ) (hσ : 0 < σ) (ξ : Vec d) (hξ : euclideanNorm ξ = 1)
    (J : ℤ → Vec d → Mat d) (M : ℤ → ℝ)
    (hJ : ∀ k ∈ Finset.Ioc L₀ Q.scale, ∀ i j,
      AEStronglyMeasurable (fun x => J k x i j) (volume.restrict (openCubeSet Q)))
    (hM : ∀ k ∈ Finset.Ioc L₀ Q.scale, 0 ≤ M k)
    (hb : ∀ k ∈ Finset.Ioc L₀ Q.scale, ∀ x ∈ openCubeSet Q, matrixNorm (J k x) ≤ M k)
    (ψ : H10Function (openCubeSet Q))
    (hψ : ∀ w : H10Function (openCubeSet Q),
      (∫ x in openCubeSet Q, vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad x)) =
        -σ⁻¹ * ∑ k ∈ Finset.Ioc L₀ Q.scale,
          ∫ x in openCubeSet Q, vecDot (matVecMul (J k x) ξ) (w.toH1Function.grad x)) :
    cubeLpNorm Q 2 ψ.toH1Function.toFun ≤
      (3 * (d : ℝ) ^ 2 * cubeBesovW12EmbeddingConstant d) / σ *
        ∑ k ∈ Finset.Ioc L₀ Q.scale, ((3 : ℝ) ^ k * M k +
          ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
            √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
              ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R (J k)) ^ 2)) := by
  let f := ψ.toH1Function.toFun
  have hf : MemScalarL2 (openCubeSet Q) f := ψ.toH1Function.memL2
  obtain ⟨φ, hφ⟩ :=
    exists_h10_scalar_poisson (isOpenBoundedConvexDomain_openCubeSet Q) hf
  have hw : WeakPoissonEquationOn (openCubeSet Q) φ.toH1Function f := by
    intro w hws hwc hwt
    exact hφ (H10Function.ofContDiff (isOpen_openCubeSet Q) hws hwc hwt)
  have he := hφ ψ
  simp_rw [vecDot_comm (φ.toH1Function.grad _) (ψ.toH1Function.grad _)] at he
  rw [hψ φ] at he
  have hs := setIntegral_openCubeSet_sq_eq_cubeVolume_mul_cubeLpNorm_two_rpow Q f
    (memLp_normalizedCubeMeasure_of_memL2On_openCubeSet Q hf)
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hs
  change _ = (∫ x in openCubeSet Q, f x * f x) at he
  rw [hs] at he
  let N := cubeLpNorm Q 2 f
  let C := 3 * (d : ℝ) ^ 2 * cubeBesovW12EmbeddingConstant d
  let B (k : ℤ) := (3 : ℝ) ^ k * M k +
    ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ l *
      √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
        ∑ R ∈ descendantsAtScale Q l, matrixNorm (cubeAverageMat R (J k)) ^ 2)
  change N ≤ C / σ * ∑ k ∈ Finset.Ioc L₀ Q.scale, B k
  have hN : 0 ≤ N := cubeLpNorm_nonneg Q 2 f
  rcases hN.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (div_nonneg
      (mul_nonneg (by positivity) (cubeBesovW12EmbeddingConstant_nonneg d)) hσ.le)
      (Finset.sum_nonneg fun k hk => add_nonneg (mul_nonneg (by positivity) (hM k hk))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  have hb₁ : cubeVolume Q * N ^ 2 ≤
      σ⁻¹ * ∑ k ∈ Finset.Ioc L₀ Q.scale, cubeVolume Q * (C * N) * B k := calc
    _ = |-σ⁻¹ * ∑ k ∈ Finset.Ioc L₀ Q.scale,
          ∫ x in openCubeSet Q, vecDot (matVecMul (J k x) ξ) (φ.toH1Function.grad x)| := by
        rw [he, abs_of_nonneg (mul_nonneg (cubeVolume_pos Q).le (sq_nonneg N))]
    _ ≤ _ := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hσ)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hσ.le)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k hk => ?_)
      exact integral_shell_bound Q φ (J k) ξ hξ (M k) (hM k hk) (hJ k hk) (hb k hk)
        hf hw k (Finset.mem_Ioc.mp hk).2
  rw [← Finset.mul_sum] at hb₁
  have hcancel : cubeVolume Q * N * N ≤
      cubeVolume Q * N * (C / σ * ∑ k ∈ Finset.Ioc L₀ Q.scale, B k) := by
    convert hb₁ using 1 <;> ring
  exact (mul_le_mul_iff_right₀ (mul_pos (cubeVolume_pos Q) hpos)).1 hcancel

/-- AZ (e.blk.potential), on the translate `V` of a triadic cube `Q`.
The integration is on the physical cube and the averages of translated
subcubes are written in the coordinates of `Q`. -/
theorem fresh_potential_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : TriadicCube d) (z : Vec d) (L₀ : ℤ) (σ : ℝ), 0 < σ →
      ∀ (ξ : Vec d), euclideanNorm ξ = 1 →
      ∀ (J : ℤ → Vec d → Mat d),
      let V := translateSet z (openCubeSet Q)
      (∀ k ∈ Finset.Ioc L₀ Q.scale, ∀ i j,
        AEStronglyMeasurable (fun x => J k x i j) (volume.restrict V)) →
      (∀ k ∈ Finset.Ioc L₀ Q.scale, BddAbove ((fun x => matrixNorm (J k x)) '' V)) →
      ∀ (ψ : H10Function V),
      (∀ w : H10Function V,
        (∫ x in V, vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad x)) =
          -σ⁻¹ * ∑ k ∈ Finset.Ioc L₀ Q.scale,
            ∫ x in V, vecDot (matVecMul (J k x) ξ) (w.toH1Function.grad x)) →
      (3 : ℝ) ^ (-Q.scale) * √((cubeVolume Q)⁻¹ * ∫ x in V, (ψ.toH1Function x) ^ 2) ≤
        C / σ * ∑ k ∈ Finset.Ioc L₀ Q.scale,
          ((3 : ℝ) ^ (k - Q.scale) * sSup ((fun x => matrixNorm (J k x)) '' V) +
            ∑ l ∈ Finset.Ico k Q.scale, (3 : ℝ) ^ (l - Q.scale) *
              √(((descendantsAtScale Q l).card : ℝ)⁻¹ *
                ∑ R ∈ descendantsAtScale Q l,
                  matrixNorm (cubeAverageMat R (fun x => J k (x + z))) ^ 2)) := by
  let C := 3 * (d : ℝ) ^ 2 * cubeBesovW12EmbeddingConstant d
  have hC : 0 ≤ C := mul_nonneg (by positivity) (cubeBesovW12EmbeddingConstant_nonneg d)
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  intro Q z L₀ σ hσ ξ hξ J V hJ hb ψ hψ
  let ψ₀ := ψ.untranslate z
  let J₀ (k : ℤ) (x : Vec d) := J k (x + z)
  let M (k : ℤ) := sSup ((fun x => matrixNorm (J k x)) '' V)
  have hz (x : Vec d) (hx : x ∈ openCubeSet Q) : x + z ∈ V := ⟨x, hx, rfl⟩
  have hM k hk (x : Vec d) (hx : x ∈ V) :
      matrixNorm (J k x) ≤ M k :=
    le_csSup (hb k hk) ⟨x, hx, rfl⟩
  have hM₀ k (hk : k ∈ Finset.Ioc L₀ Q.scale) : 0 ≤ M k := by
    obtain ⟨x, hx⟩ := Book.Ch02.openCubeSet_nonempty Q
    exact (matrixNorm_nonneg _).trans (hM k hk _ (hz x hx))
  have hψ₀ (w : H10Function (openCubeSet Q)) :
      (∫ x in openCubeSet Q, vecDot (ψ₀.toH1Function.grad x) (w.toH1Function.grad x)) =
        -σ⁻¹ * ∑ k ∈ Finset.Ioc L₀ Q.scale,
          ∫ x in openCubeSet Q, vecDot (matVecMul (J₀ k x) ξ) (w.toH1Function.grad x) := by
    have hw := hψ (w.translate z)
    simp only [H10Function.translate_toH1Function, H1Function.translate_grad] at hw
    simp only [ψ₀, J₀, H10Function.untranslate_toH1Function, H1Function.untranslate_grad]
    have hleft :
        (∫ x in openCubeSet Q, vecDot (ψ.toH1Function.grad (x + z)) (w.toH1Function.grad x)) =
          ∫ x in V, vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad (x - z)) := by
      simpa only [add_sub_cancel_right] using
        setIntegral_comp_addRight_translateSet z (openCubeSet Q)
          (fun x => vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad (x - z)))
    rw [hleft, hw]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    simpa only [add_sub_cancel_right] using
      setIntegral_comp_addRight_translateSet z (openCubeSet Q)
        (fun x => vecDot (matVecMul (J k x) ξ) (w.toH1Function.grad (x - z)))
  have h := cube_potential_le Q L₀ σ hσ ξ hξ J₀ M
    (fun k hk i j => (hJ k hk i j).comp_measurePreserving
      (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q))) hM₀
    (fun k hk x hx => hM k hk _ (hz x hx)) ψ₀ hψ₀
  have hf := memLp_normalizedCubeMeasure_of_memL2On_openCubeSet Q ψ₀.toH1Function.memL2
  have hs := setIntegral_openCubeSet_sq_eq_cubeVolume_mul_cubeLpNorm_two_rpow Q _ hf
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hs
  have hnorm :
      √((cubeVolume Q)⁻¹ * ∫ x in V, (ψ.toH1Function x) ^ 2) =
        cubeLpNorm Q 2 ψ₀.toH1Function.toFun := by
    have ht := setIntegral_comp_addRight_translateSet z (openCubeSet Q)
      (fun x => (ψ.toH1Function x) ^ 2)
    rw [← ht]
    change √((cubeVolume Q)⁻¹ * ∫ x in openCubeSet Q, (ψ₀.toH1Function x) ^ 2) = _
    simp only [pow_two]
    rw [hs, ← mul_assoc, inv_mul_cancel₀ (cubeVolume_pos Q).ne', one_mul,
      Real.sqrt_sq (cubeLpNorm_nonneg Q 2 _)]
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show C ≤ C + 1 by linarith only) hσ.le)
    (Finset.sum_nonneg fun k hk => add_nonneg (mul_nonneg (by positivity) (hM₀ k hk))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))))
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show -Q.scale + k = k - Q.scale by omega]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [show -Q.scale + l = l - Q.scale by omega]

end AnomalousScaling.Block.Potential
