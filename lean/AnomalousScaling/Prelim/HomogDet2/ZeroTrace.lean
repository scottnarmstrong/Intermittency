module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm
import AnomalousScaling.Prelim.Shared.ScalarPoisson
import AnomalousScaling.Prelim.Shared.SineH2
import Homogenization.Book.Ch01.Theorems.PositiveBesovLocalize
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.ZeroTraceValue
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.HessianGradientH1

/-!
# The zero-boundary estimates of ABK26, Appendix C

AZ cites (C.7), the fractional Nečas inequality, only with `L²` on the left
(`05-preliminaries.tex:433`, `12-local-stability.tex:216`), and (C.8)
(`12-local-stability.tex:220`, `13-first-order.tex:164`). Both are proved on rotated cubes.

There is no AZ dual norm: as in the comparison estimates `exists_comparison_rotCube` and
`exists_fluxComparison_rotCube`, a bound `‖∇w‖_{W̲^{-s,2}(Q)} ≤ B` is the family of inequalities
`|⨍_Q ∇w·ψ| ≤ B ‖ψ‖_{W̲^{s,2}(Q)}`. The proof of (C.7) tests with `ψ = ∇φ`, where `-Δφ = w`
in `H¹₀`, and uses `‖∇²φ‖ ≤ ‖w‖` and the embedding `H¹ ⊆ H^s` below (also the step of
`13:142`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg normalizedL2On_sq)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- `[F]_{B^{-s}_{2,2}(□_l)} ≤ (1 - 3^{-2s})^{-1/2} 3^{sl} ‖F‖_{L̲²(□_l)}`. -/
theorem besovNegSeminorm_sq_le_average {s : ℝ} (hs : 0 < s) (l : ℤ) {F : Vec d → Vec d}
    (hF : MemVectorL2 (openCubeSet (originCube d l)) F) :
    besovNegSeminorm s 1 0 l F ^ 2 ≤ ENNReal.ofReal ((1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ *
      (3 : ℝ) ^ (2 * s * l) *
        volumeAverage (openCubeSet (originCube d l)) fun y ↦ vecNormSq (F y)) := by
  set Q := originCube d l
  set q : ℝ := (3 : ℝ) ^ (-(2 * s)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set V := volumeAverage (openCubeSet Q) fun y ↦ vecNormSq (F y) with hV
  have havg : cubeAverage Q (fun y ↦ vecNormSq (F y)) = V := by
    rw [hV, cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hV0 : 0 ≤ V :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
  have hmem : MemLp F 2 (normalizedCubeMeasure Q) :=
    memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
      unfold MemVectorL2 volumeMeasureOn at hF ⊢
      rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])
  rw [besovNegSeminorm_sq_eq_tsum_depthAverage]
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ))) *
      ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage Q F n) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (2 * s * l) * V * q ^ n) := by
    intro n
    have hw : (3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ)) = (3 : ℝ) ^ (2 * s * l) * q ^ n := by
      rw [hq, ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _), hw]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg three_pos.le _)) (pow_nonneg hq0.le _))
    rw [← havg]
    exact cubeBesovNegativeVectorDepthAverage_le_cubeAverage_vecNormSq_of_memLp Q F n hmem
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  have h0 : 0 ≤ (3 : ℝ) ^ (2 * s * l) * V := mul_nonneg (Real.rpow_nonneg three_pos.le _) hV0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg h0 (pow_nonneg hq0.le _))
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hq0.le hq1]
  congr 1
  ring

/-- `H¹ ⊆ H^t`: `𝔥_t(u;Q) ≤ C 3^{(1-t)l} ‖∇u‖_{L̲²(Q)}` for `t ≤ 1/2`, on `Q = □_l`. The scalar
`𝔥_t(u;Q)` is `fracSeminorm` of the field `u e₀`. -/
theorem exists_fracSeminorm_le_l2_grad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∀ u : H1Function (openCubeSet (originCube d l)),
        fracSeminorm t (openCubeSet (originCube d l)) (fun y ↦ Pi.single 0 (u.toFun y)) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((1 - t) * l) *
            Real.sqrt (volumeAverage (openCubeSet (originCube d l))
              fun y ↦ vecNormSq (u.grad y))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_fracSeminorm_le_besovNegSeminorm_grad d
    (t := 1 / 2) (σ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := exists_fracSeminorm_le_of_index_le d
  set K : ℝ := (1 - (3 : ℝ) ^ (-(2 * (1 / 4 : ℝ))))⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  refine ⟨C₂ * C₁ * Real.sqrt K, mul_pos (mul_pos hC₂ hC₁) (Real.sqrt_pos.2 hK0),
    fun l t ht ht2 u ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ : rotCube (1 : Mat d) 0 l = openCubeSet (originCube d l) := by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id, cube_zero_eq]
  set V := volumeAverage (openCubeSet (originCube d l)) fun y ↦ vecNormSq (u.grad y) with hV
  have hV0 : 0 ≤ V :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
  have hopen : IsOpen (rotCube (1 : Mat d) 0 l) := (rotCube_isDomain h1 0 l).1
  set u' : H1Function (rotCube (1 : Mat d) 0 l) := u.restrict hopen hQ.le with hu'
  have hbes : besovNegSeminorm (1 - 3 / 4) 1 0 l u.grad ≤
      ENNReal.ofReal (Real.sqrt K * (3 : ℝ) ^ ((1 / 4 : ℝ) * l) * Real.sqrt V) := by
    have h := besovNegSeminorm_sq_le_average (s := 1 / 4) (by norm_num) l u.grad_memVectorL2
    rw [← hK, ← hV] at h
    rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt hK0.le,
      Real.sq_sqrt hV0, ← Real.rpow_mul_natCast three_pos.le]
    congr 4
    push_cast
    ring
  have hhalf := H₁ 1 h1 0 l u'
  have hlow := H₂ 1 h1 0 l (1 / 2) t ht2 (by linarith) (fun y ↦ Pi.single 0 (u.toFun y))
  change fracSeminorm (1 / 2) (rotCube 1 0 l) (fun y ↦ Pi.single 0 (u.toFun y)) ≤
    ENNReal.ofReal (C₁ * (3 : ℝ) ^ ((3 / 4 - 1 / 2 : ℝ) * l)) *
      besovNegSeminorm (1 - 3 / 4) 1 0 l u.grad at hhalf
  rw [hQ] at hhalf hlow
  refine hlow.trans ((mul_le_mul_right (hhalf.trans (mul_le_mul_right hbes _)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : (3 : ℝ) ^ ((1 / 2 - t) * l) * (3 : ℝ) ^ ((3 / 4 - 1 / 2 : ℝ) * l) *
      (3 : ℝ) ^ ((1 / 4 : ℝ) * l) = (3 : ℝ) ^ ((1 - t) * l) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 1
    ring
  rw [← h3]
  ring

/-- The `H²` data of the Dirichlet problem `-Δφ = w` on `□_l`: the field `ψ = ∇φ` satisfies
`⨍ w² = ⨍ ∇w·ψ` and `‖ψ‖_{W̲^{s,2}} ≤ C 3^{(1-s)l} ‖w‖_{L̲²}`. -/
private theorem exists_testField_origin (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (s : ℝ), 0 < s → s ≤ 1 / 2 →
      ∀ w : H10Function (openCubeSet (originCube d l)),
      ∃ ψ : Vec d → Vec d, MemVectorL2 (openCubeSet (originCube d l)) ψ ∧
        fracSeminorm s (openCubeSet (originCube d l)) ψ ≠ ∞ ∧
        volumeAverage (openCubeSet (originCube d l)) (fun y ↦ w.toH1Function.toFun y ^ 2) =
          volumeAverage (openCubeSet (originCube d l))
            (fun y ↦ vecDot (w.toH1Function.grad y) (ψ y)) ∧
        fracFullNorm s l (openCubeSet (originCube d l)) ψ ≤ C * (3 : ℝ) ^ ((1 - s) * l) *
          normalizedL2On (openCubeSet (originCube d l)) w.toH1Function.toFun := by
  obtain ⟨CM, hCM, HM⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  obtain ⟨CH, hCH, HH⟩ := exists_fracSeminorm_le_l2_grad d
  set K : ℝ := (1 - (3 : ℝ) ^ (-(2 * (1 / 2 : ℝ))))⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  set CP : ℝ := CM * 2 * Real.sqrt K with hCP
  have hCP0 : 0 < CP := mul_pos (mul_pos hCM two_pos) (Real.sqrt_pos.2 hK0)
  refine ⟨CP + CH, by positivity, fun l ↦ ?_⟩
  set U := openCubeSet (originCube d l) with hU
  intro s hs hs2 w
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ : rotCube (1 : Mat d) 0 l = U := by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id, cube_zero_eq]
  have hUo : IsOpen U := isOpen_openCubeSet _
  have hV : (volume U).toReal = cubeVolume (originCube d l) := volume_openCubeSet_toReal _
  have hVpos : 0 < (volume U).toReal := hV ▸ cubeVolume_pos _
  set f : Vec d → ℝ := w.toH1Function.toFun with hf
  have hfL2 : MemScalarL2 U f := w.toH1Function.memL2
  -- the Dirichlet problem
  obtain ⟨φ, hφ⟩ := AnomalousScaling.Block.Potential.exists_h10_scalar_poisson
    (isOpenBoundedConvexDomain_openCubeSet _) hfL2
  have hpoisson : WeakPoissonEquationOn U φ.toH1Function f := by
    intro η hη hηc hηs
    exact hφ (H10Function.ofContDiff hUo hη hηc hηs)
  have hSine := AnomalousScaling.SineH2.sineH2_poisson_cube (d := d) 0 l
  rw [zero_vadd, ← hU] at hSine
  obtain ⟨⟨H, hH⟩, hmean⟩ := hSine φ hfL2 hpoisson
  set F : ℝ := volumeAverage U fun y ↦ f y ^ 2 with hF
  have hF0 : 0 ≤ F :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ sq_nonneg _)
  -- a measurable representative of `∇φ`
  have hae : ∀ i, ∃ g : Vec d → ℝ, Measurable g ∧
      (fun y ↦ φ.toH1Function.grad y i) =ᵐ[volume.restrict U] g := fun i ↦ by
    obtain ⟨g, hg, h⟩ := (φ.toH1Function.grad_memL2 i).aestronglyMeasurable
    exact ⟨g, hg.measurable, h⟩
  choose g hgm hg using hae
  set ψ : Vec d → Vec d := fun y i ↦ g i y with hψ
  have hψae : ψ =ᵐ[volume.restrict U] φ.toH1Function.grad := by
    filter_upwards [ae_all_iff.2 hg] with y hy
    funext i
    exact (hy i).symm
  have hψL2 : MemVectorL2 U ψ := MemLp.ae_eq hψae.symm φ.toH1Function.grad_memVectorL2
  -- the components of `∇φ` are in `H¹`
  set V : Fin d → ℝ := fun i ↦
    volumeAverage U fun y ↦ vecNormSq ((H.gradCoordH1Function i).grad y) with hVi
  have hV0 : ∀ i, 0 ≤ V i := fun i ↦
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ vecNormSq_nonneg _)
  have hVsum : ∑ i, V i ≤ F := by
    have hterm : ∀ i, V i = (volume U).toReal⁻¹ * ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 := by
      intro i
      refine congrArg ((volume U).toReal⁻¹ * ·) ?_
      change ∫ y in U, ∑ j, H.hess i j y * H.hess i j y = _
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change _ = ‖toScalarL2 (H.hess_memL2 i j)‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_toScalarL2 (H.hess_memL2 i j)] with y hy
        rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
      · intro j _
        simpa only [sq] using (H.hess_memL2 i j).integrable_sq
    simp only [hterm]
    rw [← Finset.mul_sum, hF, volumeAverage]
    exact mul_le_mul_of_nonneg_left hH (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hL2 : ∀ i, volumeAverage U (fun y ↦ g i y ^ 2) ≤ (CP * (3 : ℝ) ^ l) ^ 2 * V i := by
    intro i
    set u := H.gradCoordH1Function i with hu
    set u' : H1Function (rotCube (1 : Mat d) 0 l) :=
      u.restrict (rotCube_isDomain h1 0 l).1 hQ.le with hu'
    have h := HM 1 h1 0 l (1 / 2) (by norm_num) (by norm_num) u'
    change ENNReal.ofReal (cubeOscillation (rotCube 1 0 l) l u.toFun) ≤
      ENNReal.ofReal (CM * (1 / 2)⁻¹ * (3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * l)) *
        besovNegSeminorm (1 - 1 / 2) 1 0 l u.grad at h
    rw [hQ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    have hmean0 : volumeAverage U u.toFun = 0 := by
      change (volume U).toReal⁻¹ * ∫ y in U, φ.toH1Function.grad y i = 0
      rw [hmean i, mul_zero]
    have hbes : besovNegSeminorm (1 / 2) 1 0 l u.grad ≤
        ENNReal.ofReal (Real.sqrt K * (3 : ℝ) ^ ((1 / 2 : ℝ) * l) * Real.sqrt (V i)) := by
      have hb := besovNegSeminorm_sq_le_average (s := 1 / 2) (by norm_num) l u.grad_memVectorL2
      rw [← hK] at hb
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hb.trans_eq ?_)
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt hK0.le,
        Real.sq_sqrt (hV0 i), ← Real.rpow_mul_natCast three_pos.le]
      congr 4
      push_cast
      ring
    have h' := h.trans (mul_le_mul_right hbes _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    have hosc : cubeOscillation U l u.toFun = (3 : ℝ) ^ (-l) * normalizedL2On U u.toFun := by
      rw [cubeOscillation, hmean0]
      simp only [sub_zero]
    have h3 : (3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * l) * (3 : ℝ) ^ ((1 / 2 : ℝ) * l) = 1 := by
      rw [← Real.rpow_add three_pos, show (1 / 2 - 1 : ℝ) * l + 1 / 2 * l = 0 by ring,
        Real.rpow_zero]
    have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
    have hN : normalizedL2On U u.toFun ≤ CP * (3 : ℝ) ^ l * Real.sqrt (V i) := by
      rw [hosc, zpow_neg, inv_mul_le_iff₀ h3l] at h'
      refine h'.trans_eq ?_
      rw [hCP]
      linear_combination ((3 : ℝ) ^ l * CM * 2 * Real.sqrt K * Real.sqrt (V i)) * h3
    have hsq := pow_le_pow_left₀ (normalizedL2On_nonneg _ _) hN 2
    rw [normalizedL2On_sq, mul_pow, Real.sq_sqrt (hV0 i)] at hsq
    refine le_of_eq_of_le (congrArg ((volume U).toReal⁻¹ * ·) (integral_congr_ae ?_)) hsq
    filter_upwards [hg i] with y hy
    change g i y ^ 2 = φ.toH1Function.grad y i ^ 2
    rw [hy]
  -- the two parts of the norm of `ψ`
  have hψsq : volumeAverage U (fun y ↦ vecNormSq (ψ y)) ≤ (CP * (3 : ℝ) ^ l) ^ 2 * F := by
    have hsplit : volumeAverage U (fun y ↦ vecNormSq (ψ y)) =
        ∑ i, volumeAverage U (fun y ↦ g i y ^ 2) := by
      unfold volumeAverage
      rw [← Finset.mul_sum, ← integral_finsetSum]
      · simp only [vecNormSq, vecDot, hψ, sq]
      · intro i _
        exact ((φ.toH1Function.grad_memL2 i).ae_eq (hg i)).integrable_sq
    rw [hsplit]
    refine (Finset.sum_le_sum fun i _ ↦ hL2 i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hVsum (sq_nonneg _)
  set M : ℝ := CH * (3 : ℝ) ^ ((1 - s) * l) with hM
  have hM0 : 0 ≤ M := mul_nonneg hCH.le (Real.rpow_nonneg three_pos.le _)
  have hfr : fracSeminorm s U ψ ≤ ENNReal.ofReal (M * Real.sqrt F) := by
    have hcomp : ∀ i, fracSeminorm s U (fun y ↦ Pi.single 0 (g i y)) ^ 2 ≤
        ENNReal.ofReal (M ^ 2 * V i) := by
      intro i
      have h := HH l s hs hs2 (H.gradCoordH1Function i)
      have hcongr : fracSeminorm s U (fun y ↦ Pi.single 0 ((H.gradCoordH1Function i).toFun y)) =
          fracSeminorm s U (fun y ↦ Pi.single 0 (g i y)) := by
        unfold fracSeminorm
        refine congrArg (fun r ↦ (_ * r) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
        filter_upwards [hg i] with y hy
        refine lintegral_congr_ae ?_
        filter_upwards [hg i] with z hz
        rw [show (H.gradCoordH1Function i).toFun y = g i y from hy,
          show (H.gradCoordH1Function i).toFun z = g i z from hz]
      refine (pow_le_pow_left₀ zero_le ((le_of_eq hcongr.symm).trans h) 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (hV0 i)]
    set e : ℝ := (d : ℝ) + 2 * s with he
    set k : Vec d → Vec d → ℝ≥0∞ := fun y z ↦
      ENNReal.ofReal (Homogenization.Book.Ch02.vecNorm (y - z)) ^ (-e) with hk
    have hkm : Measurable fun p : Vec d × Vec d ↦ k p.1 p.2 := by
      have hn : Continuous fun v : Vec d ↦ Homogenization.Book.Ch02.vecNorm v := by
        have h : (fun v : Vec d ↦ Homogenization.Book.Ch02.vecNorm v) =
            fun v ↦ Real.sqrt (∑ i, v i * v i) := funext fun v ↦ by
          rw [← Real.sqrt_sq (Homogenization.Book.Ch02.vecNorm_nonneg v),
            Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
          rfl
        rw [h]
        fun_prop
      exact ((hn.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).pow_const _
    set G : Fin d → Vec d × Vec d → ℝ≥0∞ := fun i p ↦
      ENNReal.ofReal ((g i p.1 - g i p.2) ^ 2) * k p.1 p.2 with hG
    have hGm : ∀ i, Measurable (G i) := fun i ↦
      ((((hgm i).comp measurable_fst).sub ((hgm i).comp measurable_snd)).pow_const 2
        ).ennreal_ofReal.mul hkm
    have hsq : ∀ h : Vec d → Vec d, fracSeminorm s U h ^ 2 = (volume U)⁻¹ *
        ∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (vecNormSq (h y - h z)) * k y z := fun h ↦ by
      rw [fracSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [hk, he]
    have hsingle : ∀ a b : ℝ, vecNormSq ((Pi.single 0 a : Vec d) - Pi.single 0 b) =
        (a - b) ^ 2 := fun a b ↦ by
      rw [← Pi.single_sub, vecNormSq, vecDot, Finset.sum_eq_single 0
        (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp), Pi.single_eq_same, sq]
    have hsplit : fracSeminorm s U ψ ^ 2 =
        ∑ i, fracSeminorm s U (fun y ↦ Pi.single 0 (g i y)) ^ 2 := by
      simp only [hsq, hsingle]
      rw [← Finset.mul_sum]
      congr 1
      have hsum : ∀ y z, ENNReal.ofReal (vecNormSq (ψ y - ψ z)) * k y z = ∑ i, G i (y, z) := by
        intro y z
        have h : vecNormSq (ψ y - ψ z) = ∑ i, (g i y - g i z) ^ 2 := by
          unfold vecNormSq vecDot
          exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
        rw [h, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _, Finset.sum_mul]
      simp only [hsum]
      change ∫⁻ y in U, ∫⁻ z in U, ∑ i, G i (y, z) = ∑ i, ∫⁻ y in U, ∫⁻ z in U, G i (y, z)
      rw [← lintegral_finsetSum _ fun i _ ↦ (hGm i).lintegral_prod_right']
      refine lintegral_congr fun y ↦ ?_
      exact lintegral_finsetSum _ fun i _ ↦ (hGm i).comp measurable_prodMk_left
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hsplit]
    refine (Finset.sum_le_sum fun i _ ↦ hcomp i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hV0 i),
      ← ENNReal.ofReal_pow (mul_nonneg hM0 (Real.sqrt_nonneg _)), mul_pow M, Real.sq_sqrt hF0,
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVsum (sq_nonneg _))
  refine ⟨ψ, hψL2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfr, ?_, ?_⟩
  · -- test the equation with `w`
    have h := hφ w
    have hff : ∫ y in U, f y ^ 2 = ∫ y in U, vecDot (w.toH1Function.grad y) (ψ y) := by
      calc ∫ y in U, f y ^ 2 = ∫ y in U, f y * w.toH1Function y := by
            simp only [sq]
            rfl
        _ = ∫ y in U, vecDot (φ.toH1Function.grad y) (w.toH1Function.grad y) := h.symm
        _ = _ := integral_congr_ae (hψae.mono fun y hy ↦ by
              simp only [hy, vecDot_comm])
    exact congrArg ((volume U).toReal⁻¹ * ·) hff
  · have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
    have hnorm : normalizedL2On U f = Real.sqrt F := rfl
    have h1' : (3 : ℝ) ^ (-(s * l)) * Real.sqrt (volumeAverage U fun y ↦ vecNormSq (ψ y)) ≤
        CP * (3 : ℝ) ^ ((1 - s) * l) * Real.sqrt F := by
      have h := Real.sqrt_le_sqrt hψsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hCP0.le h3l.le)] at h
      have h3 : (3 : ℝ) ^ ((1 - s) * l) = (3 : ℝ) ^ (-(s * l)) * (3 : ℝ) ^ l := by
        rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
        congr 1
        ring
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg three_pos.le _)).trans_eq ?_
      rw [h3]
      ring
    have h2' : (fracSeminorm s U ψ).toReal ≤ M * Real.sqrt F :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (Real.sqrt_nonneg _)) hfr
    rw [fracFullNorm, hnorm]
    refine (add_le_add h1' h2').trans_eq ?_
    rw [hM]
    ring

/-- ABK26 (C.7) with `L²` on the left, on `Q = R(x + □_l)`: for `w ∈ H¹₀(Q)` and `s ≤ 1/2`,
`3^{-l} ‖w‖_{L̲²(Q)} ≤ C 3^{-sl} ‖∇w‖_{W̲^{-s,2}(Q)}`. Here `B` is any bound of the dual norm. -/
theorem exists_l2_le_dualPairing_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s ≤ 1 / 2 →
      ∀ (w : H10Function (rotCube R x l)) (B : ℝ), 0 ≤ B →
        (∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R x l) ψ →
          fracSeminorm s (rotCube R x l) ψ ≠ ∞ →
          |volumeAverage (rotCube R x l) (fun y ↦ vecDot (w.toH1Function.grad y) (ψ y))| ≤
            B * fracFullNorm s l (rotCube R x l) ψ) →
        (3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) w.toH1Function.toFun ≤
          C * (3 : ℝ) ^ (-(s * l)) * B := by
  obtain ⟨C, hC, H⟩ := exists_testField_origin d
  refine ⟨C, hC, fun R hR x l s hs hs2 w B hB hdual ↦ ?_⟩
  set w' := H10Function.rigidPull hR x l w with hw'
  have hfun : w'.toH1Function.toFun = fun y ↦ w.toH1Function.toFun (matVecMul R (y + x)) :=
    funext fun y ↦ by
      rw [hw', H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun]
  have hgrad : w'.toH1Function.grad = rigidPullVec R x w.toH1Function.grad :=
    funext fun y ↦ by
      rw [hw', H10Function.rigidPull_toH1Function, H1Function.rigidPull_grad]
  obtain ⟨ψ₀, hψ₀, hfin₀, htest, hnorm⟩ := H l s hs hs2 w'
  set ψ : Vec d → Vec d := fun z ↦ matVecMul R (ψ₀ (matVecMul (matTranspose R) z - x)) with hψ
  have hpull : rigidPullVec R x ψ = ψ₀ := by
    funext y
    change matVecMul (matTranspose R) (matVecMul R (ψ₀ (matVecMul (matTranspose R)
      (matVecMul R (y + x)) - x))) = ψ₀ y
    rw [matVecMul_transpose_matVecMul hR, matVecMul_transpose_matVecMul hR, add_sub_cancel_right]
  have hmp := measurePreserving_rigid hR x l
  have hψL2 : MemVectorL2 (rotCube R x l) ψ := by
    have hinv : MeasurePreserving (fun z ↦ matVecMul (matTranspose R) z - x)
        (volume.restrict (rotCube R x l)) (volume.restrict (openCubeSet (originCube d l))) := by
      have hc : Continuous fun z : Vec d ↦ matVecMul (matTranspose R) z - x :=
        ((Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional).sub continuous_const
      refine ⟨hc.measurable, ?_⟩
      rw [← hmp.map_eq, Measure.map_map hc.measurable hmp.measurable]
      have hid : (fun z ↦ matVecMul (matTranspose R) z - x) ∘
          (fun y ↦ matVecMul R (y + x)) = id := funext fun y ↦ by
        change matVecMul (matTranspose R) (matVecMul R (y + x)) - x = y
        rw [matVecMul_transpose_matVecMul hR, add_sub_cancel_right]
      rw [hid, Measure.map_id]
    have h := hψ₀.comp_measurePreserving hinv
    exact (Matrix.mulVecLin R).toContinuousLinearMap.comp_memLp' h
  have h0 := fracSeminorm_rigidPullVec hR s x 0 l ψ
  rw [add_zero, cube_zero_eq, hpull] at h0
  have hfin : fracSeminorm s (rotCube R x l) ψ ≠ ∞ := h0 ▸ hfin₀
  have hfull : fracFullNorm s l (rotCube R x l) ψ =
      fracFullNorm s l (openCubeSet (originCube d l)) ψ₀ := by
    have h := fracFullNorm_rigidPullVec hR s x 0 l ψ
    rw [add_zero, cube_zero_eq, hpull] at h
    exact h.symm
  have hpair : volumeAverage (rotCube R x l) (fun y ↦ vecDot (w.toH1Function.grad y) (ψ y)) =
      volumeAverage (openCubeSet (originCube d l))
        (fun y ↦ vecDot (w'.toH1Function.grad y) (ψ₀ y)) := by
    have h := volumeAverage_dot_rigidPullVec hR x 0 l w.toH1Function.grad ψ
    rw [add_zero, cube_zero_eq, hpull, ← hgrad] at h
    exact h.symm
  have hN : normalizedL2On (openCubeSet (originCube d l)) w'.toH1Function.toFun =
      normalizedL2On (rotCube R x l) w.toH1Function.toFun := by
    have h := volumeAverage_comp_rigid hR x (rotCube R x l) fun z ↦ w.toH1Function.toFun z ^ 2
    have hpre := preimage_rigid_rotCube hR x 0 l
    rw [add_zero, cube_zero_eq] at hpre
    rw [hpre] at h
    rw [normalizedL2On, normalizedL2On, hfun, h]
  set N := normalizedL2On (rotCube R x l) w.toH1Function.toFun with hNdef
  have hN0 : 0 ≤ N := normalizedL2On_nonneg _ _
  have hsq : N ^ 2 ≤ B * (C * (3 : ℝ) ^ ((1 - s) * l) * N) := by
    have h1 := hdual ψ hψL2 hfin
    rw [hpair, ← htest, ← normalizedL2On_sq, hN, hfull, abs_of_nonneg (sq_nonneg _)] at h1
    rw [hN] at hnorm
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm hB)
  have hle : N ≤ C * (3 : ℝ) ^ ((1 - s) * l) * B := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h]
      positivity
    · refine le_of_mul_le_mul_right ?_ h
      rw [← sq]
      exact hsq.trans_eq (by ring)
  have h3 : (3 : ℝ) ^ (-l) * (3 : ℝ) ^ ((1 - s) * l) = (3 : ℝ) ^ (-(s * l)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left hle (zpow_nonneg zero_le_three _)).trans_eq ?_
  rw [← h3]
  ring

/-- ABK26 (C.8) on `Q = R(x + □_l)` for all `0 < θ < 1`, with the dependence on `1 - θ`: for
`w ∈ H¹₀(Q)`, `3^{-l} ‖w‖_{L̲²(Q)} ≤ C (1 - 3^{-(1-θ)})^{-1/2} 3^{-θl} [∇w]_{B^{-θ}_{2,2}(Q)}`. -/
theorem exists_l2_le_besovNegSeminorm_rotCube_of_lt_one (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (θ : ℝ), 0 < θ → θ < 1 → ∀ w : H10Function (rotCube R x l),
        ENNReal.ofReal ((3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) w.toH1Function.toFun) ≤
          ENNReal.ofReal (C * Real.sqrt ((1 - (3 : ℝ) ^ (-(1 - θ)))⁻¹) * (3 : ℝ) ^ (-(θ * l))) *
            besovNegSeminorm θ R x l w.toH1Function.grad := by
  set K₀ : ℝ := (d : ℝ) * Homogenization.Legacy.cubeNeumannW22CalderonZygmundConstant d *
      (3 : ℝ) ^ ((d : ℝ) + 1) * (d : ℝ) + 2 * (3 : ℝ) ^ ((d : ℝ) + 1) with hK₀
  refine ⟨|K₀| + 1, by positivity, fun R hR x l θ hθ hθ1 w ↦ ?_⟩
  set G₀ : ℝ := Real.sqrt ((1 - (3 : ℝ) ^ (-(1 - θ)))⁻¹) with hG₀
  have hG0 : 0 < G₀ := Real.sqrt_pos.2 (inv_pos.2 (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))))
  rcases eq_or_ne (besovNegSeminorm θ R x l w.toH1Function.grad) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (mul_pos (by positivity)
        (Real.rpow_pos_of_pos three_pos _))).ne'
  set B := (besovNegSeminorm θ R x l w.toH1Function.grad).toReal with hB
  set w' := H10Function.rigidPull hR x l w with hw'
  have hfun : w'.toH1Function.toFun = fun y ↦ w.toH1Function.toFun (matVecMul R (y + x)) :=
    funext fun y ↦ by
      rw [hw', H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun]
  have hgrad : w'.toH1Function.grad = rigidPullVec R x w.toH1Function.grad :=
    funext fun y ↦ by
      rw [hw', H10Function.rigidPull_toH1Function, H1Function.rigidPull_grad]
  let Q : TriadicCube d := originCube d l
  have h :=
    Homogenization.Book.Ch03.cubeBesovScaleWeight_one_mul_cubeLpNorm_h10_le_grad_negativeBesovTwo
    Q (t := θ / 2) w'.toCubeSet (by linarith) (by linarith)
  rw [show 2 * (θ / 2) = θ by ring, ← hK₀] at h
  have hCfun : (fun y ↦ w'.toCubeSet.toH1Function.toFun y) = w'.toH1Function.toFun := by
    simp
  have hCgrad : (fun y ↦ w'.toCubeSet.toH1Function.grad y) = w'.toH1Function.grad := by
    simp
  rw [hCfun, hCgrad] at h
  have hpartial : cubeBesovNegativeVectorSeminormTwo Q θ w'.toH1Function.grad ≤
      (3 : ℝ) ^ (-(θ * l)) * B := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    have h := ofReal_partial_le_besovNegSeminorm θ l w'.toH1Function.grad N
    rw [hgrad, besovNegSeminorm_rigidPullVec hR θ x l w.toH1Function.grad_memVectorL2] at h
    have h' := ENNReal.toReal_mono htop h
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg three_pos.le _)
      (show 0 ≤ cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) θ N
        (rigidPullVec R x w.toH1Function.grad) from Real.sqrt_nonneg _)), ← hB, ← hgrad] at h'
    rw [Real.rpow_neg three_pos.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos three_pos _)]
    exact h'
  have hnorm : cubeLpNorm Q 2 w'.toH1Function.toFun =
      normalizedL2On (rotCube R x l) w.toH1Function.toFun := by
    have hmem : MemLp w'.toH1Function.toFun 2 (normalizedCubeMeasure Q) :=
      Homogenization.Book.Ch01.Legacy.memLp_normalizedCubeMeasure_of_memScalarL2_cubeSet Q (by
        have h := w'.toH1Function.memL2
        unfold MemScalarL2 volumeMeasureOn
        rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])
    have h1 : cubeLpNorm Q 2 w'.toH1Function.toFun =
        normalizedL2On (openCubeSet Q) w'.toH1Function.toFun := by
      have havg : ∀ g : Vec d → ℝ, volumeAverage (openCubeSet Q) g = cubeAverage Q g :=
        fun g ↦ by
          rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
            volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      rw [cubeLpNorm, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofReal (by positivity), normalizedL2On, havg,
        cubeAverage_eq_integral_normalizedCubeMeasure, Real.sqrt_eq_rpow]
      norm_num
    rw [h1]
    have h2 := volumeAverage_comp_rigid hR x (rotCube R x l) fun z ↦ w.toH1Function.toFun z ^ 2
    have hpre := preimage_rigid_rotCube hR x 0 l
    rw [add_zero, cube_zero_eq] at hpre
    rw [hpre] at h2
    rw [normalizedL2On, normalizedL2On, hfun, h2]
  have hweight : cubeBesovScaleWeight 1 Q = (3 : ℝ) ^ (-l) := by
    rw [cubeBesovScaleWeight, cubeScaleFactor, Real.rpow_neg_one, zpow_neg]
    rfl
  rw [hweight, hnorm] at h
  have hG : Real.sqrt ((1 - Real.rpow (3 : ℝ) (-2 * (1 / 2 - θ / 2)))⁻¹) = G₀ := by
    rw [hG₀, Real.rpow_eq_pow, show -2 * (1 / 2 - θ / 2) = -(1 - θ) by ring]
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hS0 : 0 ≤ cubeBesovNegativeVectorSeminormTwo Q θ w'.toH1Function.grad :=
    (Real.sqrt_nonneg _).trans (le_csSup
      (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q hθ _
        (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
          have h := w'.toH1Function.grad_memVectorL2
          unfold MemVectorL2 volumeMeasureOn at h ⊢
          rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])))
      (Set.mem_range_self 0))
  rw [← ENNReal.ofReal_toReal htop, ← hB, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have hC : K₀ * Real.sqrt ((1 - Real.rpow (3 : ℝ) (-2 * (1 / 2 - θ / 2)))⁻¹) ≤
      (|K₀| + 1) * G₀ := by
    rw [hG]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      hG0.le
  refine (mul_le_mul hC hpartial hS0 (by positivity)).trans_eq (by ring)

/-- ABK26 (C.8) on `Q = R(x + □_l)`: for `w ∈ H¹₀(Q)` and `θ ≤ 1/2`,
`3^{-l} ‖w‖_{L̲²(Q)} ≤ C 3^{-θl} [∇w]_{B^{-θ}_{2,2}(Q)}`. -/
theorem exists_l2_le_besovNegSeminorm_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (θ : ℝ), 0 < θ → θ ≤ 1 / 2 → ∀ w : H10Function (rotCube R x l),
        ENNReal.ofReal ((3 : ℝ) ^ (-l) * normalizedL2On (rotCube R x l) w.toH1Function.toFun) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (-(θ * l))) *
            besovNegSeminorm θ R x l w.toH1Function.grad := by
  obtain ⟨C, hC, H⟩ := exists_l2_le_besovNegSeminorm_rotCube_of_lt_one d
  have h2 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨C * Real.sqrt ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹),
    mul_pos hC (Real.sqrt_pos.2 (inv_pos.2 (sub_pos.2 h2))), fun R hR x l θ hθ hθ2 w ↦ ?_⟩
  refine (H R hR x l θ hθ (by linarith) w).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
    (Real.rpow_nonneg three_pos.le _)
  have h1 : (3 : ℝ) ^ (-(1 - θ)) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact inv_anti₀ (by linarith) (by linarith)

end AnomalousScaling
