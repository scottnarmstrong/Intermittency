module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Book.Ch03.Definitions
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseBoundaryClause
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingEnvelope
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingL2Interior
import Algsuperdiff.Section4.Provider.ExcessDecay.InteriorGlue
import Algsuperdiff.Section4.Provider.ExcessDecay.ReplacementDatum
import Algsuperdiff.Section4.Provider.ExcessDecay.ReplacementDatumHarmonic

/-!
# Replacing a forced solution by a harmonic function on one cube

ABK26 Lemma 4.10 rests on coarse graining of the flux: on a cube with `𝓔_{s/8,∞,2} ≤ 3`, a
forced solution is close in `L²` to the harmonic function with its boundary values.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.ErrorComparison
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The coarse-graining right-hand side at the exponents `(s, s/4, s)`, when `𝓔_{s/8,∞,2} ≤ 3`
on the cube. -/
private theorem coarseGrainingRHS_le [NeZero d] (Q : TriadicCube d)
    (F : Ch02.TriadicCoeffFamily d) {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4)
    {e : ℝ} (he : Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F
      (scalarMatrix σ) ≤ e) (he3 : e ≤ 3) (g : Vec d → Vec d)
    (u : H1Function (Ch02.cubeDomain Q : Set (Vec d)))
    (hB : 0 ≤ scaleNormalizedPositiveBesovVectorSeminormTwo Q s g) :
    generalCoarseGrainingL2TwoExponentRHS 1 Q F (scalarComparator hσ) s (s / 4) s 0 g u ≤
      200000 * (s ^ (-4 : ℝ) * (Real.sqrt σ * e * h1EnergyNormOnCube Q F u) +
        s ^ (-6 : ℝ) * scaleNormalizedPositiveBesovVectorSeminormTwo Q s g) := by
  set a0 := scalarComparator (d := d) hσ with ha0
  have h8 : 0 < s / 8 := by linarith
  have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have h12 : Ch02.HomogenizationErrorOnCube Q (s / 4) .infinity (.finite 1) F (scalarMatrix σ) ≤
      Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F (scalarMatrix σ) := by
    have h := homogenizationErrorOnCube_one_le_two_half F Q (scalarMatrix σ)
      (s := s / 4) (by linarith)
    rwa [show s / 4 / 2 = s / 8 by ring] at h
  have h0 : 0 ≤ Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F
      (scalarMatrix σ) :=
    (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q F _ (by linarith : 0 < s / 4)).trans h12
  have he0 : 0 ≤ e := h0.trans he
  have hcap := max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F h8 hσ
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h24 : max (σ⁻¹ * Ch02.LambdaSq Q (s / 8) (.finite 2) F)
      (σ * (Ch02.lambdaSq Q (s / 8) (.finite 2) F)⁻¹) ≤ 25 := by
    refine hcap.trans ?_
    have h1 : Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F
        (scalarMatrix σ) ≤ 3 := he.trans he3
    nlinarith only [h1, h0, hsqrt2, Real.sqrt_nonneg 2]
  have hLam0 : 0 ≤ Ch02.LambdaSq Q (s / 8) (.finite 2) F := Ch02.LambdaSq_nonneg _ _ h8 h2adm
  have hlam : 0 < Ch02.lambdaSq Q (s / 8) (.finite 2) F := Ch02.lambdaSq_pos _ _ h8 h2adm
  set Lam := Ch02.LambdaSq Q (s / 8) (.finite 2) F with hLamdef
  set lam := Ch02.lambdaSq Q (s / 8) (.finite 2) F with hlamdef
  have hLam : Lam ≤ 25 * σ := by
    have h := (le_max_left _ _).trans h24
    rwa [inv_mul_eq_div, div_le_iff₀ hσ] at h
  have hlaminv : σ * lam⁻¹ ≤ 25 := (le_max_right _ _).trans h24
  have hP : poincareUpperEllipticityFactor Q F (s / 8) (.finite 2) *
      poincareLowerEllipticityFactor Q F (s / 8) (.finite 2) ≤ 25 := by
    unfold poincareUpperEllipticityFactor poincareLowerEllipticityFactor
    rw [← hLamdef, ← hlamdef]
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le, ← Real.mul_rpow hLam0
      (inv_nonneg.2 hlam.le), ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    have h : Lam * lam⁻¹ ≤ 25 * (σ * lam⁻¹) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hLam (inv_nonneg.2 hlam.le)
    linarith
  have hnorm : constantCoeffMatrixNorm a0 ≤ σ := by
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) a0.matrix‖ ≤ σ
    rw [ha0, scalarComparator_matrix]
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (σ • (1 : Mat d))‖ ≤ σ
    rw [map_smul, map_one, norm_smul, Real.norm_of_nonneg hσ.le]
    exact mul_le_of_le_one_right hσ.le ContinuousLinearMap.norm_id_le
  have hnormH : constantCoeffMatrixNormHalf a0 ≤ Real.sqrt σ := by
    unfold constantCoeffMatrixNormHalf
    rw [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
  have hnorm0 : 0 ≤ constantCoeffMatrixNorm a0 := constantCoeffMatrixNorm_nonneg a0
  have hnormH0 : 0 ≤ constantCoeffMatrixNormHalf a0 := constantCoeffMatrixNormHalf_nonneg a0
  have hL : Real.sqrt σ * poincareLowerEllipticityFactor Q F (s / 8) (.finite 2) ≤ 5 := by
    unfold poincareLowerEllipticityFactor
    rw [← hlamdef]
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hσ.le, Real.sqrt_le_left (by norm_num)]
    linarith
  have hL0 : 0 ≤ poincareLowerEllipticityFactor Q F (s / 8) (.finite 2) :=
    poincareLowerEllipticityFactor_nonneg Q F h8
  have hP0 : 0 ≤ poincareUpperEllipticityFactor Q F (s / 8) (.finite 2) *
      poincareLowerEllipticityFactor Q F (s / 8) (.finite 2) :=
    mul_nonneg (poincareUpperEllipticityFactor_nonneg Q F h8) hL0
  have hD : Ch03.coarseGrainingHomogenizationErrorAtDepth Q F a0 (s / 4) 0 ≤ e := by
    have h1 : Ch02.HomogenizationErrorOnCube Q (s / 4) .infinity (.finite 1) F a0.matrix ≤ e := by
      rw [ha0, scalarComparator_matrix]
      exact h12.trans he
    unfold Ch03.coarseGrainingHomogenizationErrorAtDepth
    rw [descendantsAtDepth_zero]
    exact Ch02.finsetSupReal_le _ (Finset.singleton_nonempty Q) fun R hR ↦ by
      rw [Finset.mem_singleton.1 hR]
      exact h1
  have hD0 : 0 ≤ Ch03.coarseGrainingHomogenizationErrorAtDepth Q F a0 (s / 4) 0 :=
    coarseGrainingHomogenizationErrorAtDepth_nonneg Q F a0 (by linarith) 0
  have hlam1 : constantCoeffMatrixNorm a0 * lam ^ (-1 : ℝ) ≤ 25 := by
    rw [Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_right hnorm (inv_nonneg.2 hlam.le)).trans hlaminv
  have hlam10 : 0 ≤ constantCoeffMatrixNorm a0 * lam ^ (-1 : ℝ) :=
    mul_nonneg hnorm0 (Real.rpow_nonneg hlam.le _)
  have hEn0 : 0 ≤ h1EnergyNormOnCube Q F u := Real.sqrt_nonneg _
  rw [generalCoarseGrainingL2TwoExponentRHS_depth_zero_eq]
  simp only [coarseGrainingEnergyTerm, Real.rpow_eq_pow,
    show s / 4 / 2 = s / 8 by ring, ← hlamdef]
  set En := h1EnergyNormOnCube Q F u
  set B := scaleNormalizedPositiveBesovVectorSeminormTwo Q s g
  set D := Ch03.coarseGrainingHomogenizationErrorAtDepth Q F a0 (s / 4) 0
  set L := poincareLowerEllipticityFactor Q F (s / 8) (.finite 2)
  set P := poincareUpperEllipticityFactor Q F (s / 8) (.finite 2) * L
  have hhalf : ((1 / 2 : ℝ) - s / 4)⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) three_pos]
    linarith
  have hhalf0 : 0 ≤ ((1 / 2 : ℝ) - s / 4)⁻¹ := inv_nonneg.2 (by linarith)
  have h4 : ∀ p : ℝ, 0 ≤ p → p ≤ 3 → (s / 4) ^ (-p) ≤ 64 * s ^ (-p) := fun p hp0 hp ↦ by
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans_eq ?_
    norm_num
  have h52 : (s / 4) ^ (-(5 / 2) : ℝ) ≤ 64 * s ^ (-3 : ℝ) := by
    refine (h4 (5 / 2) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_exponent_ge hs (by linarith) (by norm_num)
  have h3 : (s / 4) ^ (-3 : ℝ) ≤ 64 * s ^ (-3 : ℝ) := h4 3 (by norm_num) le_rfl
  have hE1 : constantCoeffMatrixNormHalf a0 * L * D ≤ 15 := by
    have h1 : constantCoeffMatrixNormHalf a0 * L ≤ 5 :=
      (mul_le_mul_of_nonneg_right hnormH hL0).trans hL
    calc constantCoeffMatrixNormHalf a0 * L * D ≤ 5 * 3 :=
          mul_le_mul h1 (hD.trans he3) hD0 (by norm_num)
      _ = 15 := by norm_num
  have hE10 : 0 ≤ constantCoeffMatrixNormHalf a0 * L * D :=
    mul_nonneg (mul_nonneg hnormH0 hL0) hD0
  have hbr : (s / 4) ^ (-(5 / 2) : ℝ) * (constantCoeffMatrixNormHalf a0 * L * D) +
        (s / 4) ^ (-(5 / 2) : ℝ) * P +
        (s / 4) ^ (-3 : ℝ) * (constantCoeffMatrixNorm a0 * lam ^ (-1 : ℝ)) ≤
      4160 * s ^ (-3 : ℝ) := by
    have h1 := mul_le_mul h52 hE1 hE10 (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.le _))
    have h2 := mul_le_mul h52 hP hP0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.le _))
    have h5 := mul_le_mul h3 hlam1 hlam10 (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.le _))
    linarith
  have hmainE : constantCoeffMatrixNormHalf a0 * D * En ≤ Real.sqrt σ * e * En :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnormH hD hD0 (Real.sqrt_nonneg _)) hEn0
  have hmain0 : 0 ≤ constantCoeffMatrixNormHalf a0 * D * En :=
    mul_nonneg (mul_nonneg hnormH0 hD0) hEn0
  have hs1inv : (s / 4)⁻¹ = 4 * s⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  have hpre : s⁻¹ * ((s / 4)⁻¹) ^ 2 = 16 * s ^ (-3 : ℝ) := by
    rw [hs1inv, Real.rpow_neg hs.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  have hs4' : s ^ (-3 : ℝ) * s⁻¹ = s ^ (-4 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
    norm_num
  have hs6 : s ^ (-3 : ℝ) * s ^ (-3 : ℝ) = s ^ (-6 : ℝ) := by
    rw [← Real.rpow_add hs]
    norm_num
  rw [hpre, hs1inv]
  have hs3 : 0 ≤ s ^ (-3 : ℝ) := Real.rpow_nonneg hs.le _
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  set W := Real.sqrt σ * e * En
  have hW : 0 ≤ W := hmain0.trans hmainE
  have hin : 4 * s⁻¹ * (constantCoeffMatrixNormHalf a0 * D * En) +
        ((s / 4) ^ (-(5 / 2) : ℝ) * (constantCoeffMatrixNormHalf a0 * L * D) +
          (s / 4) ^ (-(5 / 2) : ℝ) * P +
          (s / 4) ^ (-3 : ℝ) * (constantCoeffMatrixNorm a0 * lam ^ (-1 : ℝ))) * B ≤
      4 * s⁻¹ * W + 4160 * s ^ (-3 : ℝ) * B :=
    add_le_add (mul_le_mul_of_nonneg_left hmainE (mul_nonneg (by norm_num) hsinv))
      (mul_le_mul_of_nonneg_right hbr hB)
  have hin0 : 0 ≤ 4 * s⁻¹ * W + 4160 * s ^ (-3 : ℝ) * B :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsinv) hW)
      (mul_nonneg (mul_nonneg (by norm_num) hs3) hB)
  have h16 : 0 ≤ 16 * s ^ (-3 : ℝ) := mul_nonneg (by norm_num) hs3
  refine (mul_le_mul_of_nonneg_left hin (mul_nonneg h16 hhalf0)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf h16) hin0).trans ?_
  have hfin : 16 * s ^ (-3 : ℝ) * 3 * (4 * s⁻¹ * W + 4160 * s ^ (-3 : ℝ) * B) =
      192 * (s ^ (-4 : ℝ) * W) + 199680 * (s ^ (-6 : ℝ) * B) := by
    rw [← hs4', ← hs6]
    ring
  have hA : 0 ≤ s ^ (-4 : ℝ) * W := mul_nonneg (Real.rpow_nonneg hs.le _) hW
  have hB6 : 0 ≤ s ^ (-6 : ℝ) * B := mul_nonneg (Real.rpow_nonneg hs.le _) hB
  rw [hfin]
  linarith only [hA, hB6]

/-- On one cube with `𝓔_{s/8,∞,2} ≤ e ≤ 3`: the distance from a forced solution to the harmonic
function with its boundary values. -/
theorem exists_harmonicReplacement_bound (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : TriadicCube d) (F : Ch02.TriadicCoeffFamily d) (σ : ℝ), 0 < σ →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ (uQ : H1Function (openCubeSet Q)) (gc : Vec d → Vec d),
        Ch03.IsForcedEquation Q F uQ gc → MemVectorL2 (openCubeSet Q) gc →
        ForceBesovRegularity Q s gc → ∀ e : ℝ,
        Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F (scalarMatrix σ) ≤ e →
        e ≤ 3 →
      ∃ v : H1Function (openCubeSet Q), IsWeaklyHarmonicOn (openCubeSet Q) v ∧
        σ * (cubeBesovScaleWeight (1 : ℝ) Q *
            normalizedL2On (openCubeSet Q) (fun y ↦ uQ.toFun y - v.toFun y)) ≤
          K * (s ^ (-4 : ℝ) * (Real.sqrt σ * e * h1EnergyNormOnCube Q F uQ) +
            s ^ (-6 : ℝ) * scaleNormalizedPositiveBesovVectorSeminormTwo Q s gc) := by
  obtain ⟨N, hN⟩ : ∃ N, N = negNormBaseConst d := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P, P = coarseGrainingP2Const d := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ negNormBaseConst_pos d
  have hP20 : 0 < P2 := hP2 ▸ coarseGrainingP2Const_pos d
  obtain ⟨K1, hK1⟩ : ∃ K, K = N * 3 * P2 * 200000 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K, K = 2 * N * Real.sqrt (3 / 2) * Real.sqrt d := ⟨_, rfl⟩
  have hK10 : 0 < K1 := hK1 ▸ by positivity
  have hK20 : 0 ≤ K2 := hK2 ▸ by positivity
  refine ⟨K1 + K2, by linarith,
    fun Q F σ hσ s hs hs4 uQ gc huCG hgcQ hreg e he he3 ↦ ?_⟩
  have hs1 : s ≤ 1 := by linarith
  have h8 : 0 < s / 8 := by linarith
  have he0 : 0 ≤ e := by
    have h := homogenizationErrorOnCube_one_le_two_half F Q (scalarMatrix σ)
      (s := s / 4) (by linarith)
    rw [show s / 4 / 2 = s / 8 by ring] at h
    exact (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q F _
      (by linarith : 0 < s / 4)).trans (h.trans he)
  have hB0 : 0 ≤ scaleNormalizedPositiveBesovVectorSeminormTwo Q s gc :=
    (cubeLpNorm_nonneg _ _ _).trans (cubeLpNorm_fluctuation_le_besovSeminorm Q hreg)
  have h0mem : MemVectorL2 (openCubeSet Q) (fun _ ↦ (0 : Vec d)) :=
    MeasureTheory.memLp_const (0 : Vec d)
  refine ⟨forcedReplacement (scalarComparator hσ) uQ h0mem, fun φ ↦ ?_, ?_⟩
  · have h := isConstantCoeffForcedEquation_forcedReplacement (scalarComparator hσ) uQ h0mem φ
    have hl : ∀ y, vecDot (matVecMul (scalarComparator (d := d) hσ).matrix
          ((forcedReplacement (scalarComparator hσ) uQ h0mem).grad y))
          (φ.toH1Function.grad y) =
        σ * vecDot ((forcedReplacement (scalarComparator hσ) uQ h0mem).grad y)
          (φ.toH1Function.grad y) := fun y ↦ by
      rw [scalarComparator_matrix, matVecMul_scalarMatrix]
      exact smul_dotProduct _ _ _
    have hr : ∀ y, vecDot (0 : Vec d) (φ.toH1Function.grad y) = 0 := fun y ↦ zero_dotProduct _
    simp only [hl, hr, integral_zero, integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hσ.ne'
  have hmain := coarseGraining_scaled_l2_le (j := 0) hσ
    (coarseGrainingDatum F (scalarComparator hσ) huCG hgcQ)
    (replacementDefect (scalarComparator hσ) uQ hgcQ)
    (fun y ↦ replacementDefect_grad F (scalarComparator hσ) huCG hgcQ y)
    (t := s / 2) (r := s / 4) (r₂ := s) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hreg
  have hrhs := coarseGrainingRHS_le Q F hσ hs hs4 he he3 gc uQ hB0
  have hRHSC : generalCoarseGrainingL2TwoExponentRHS P2 Q F (scalarComparator hσ) s (s / 4) s 0
        gc uQ =
      P2 * generalCoarseGrainingL2TwoExponentRHS 1 Q F (scalarComparator hσ) s (s / 4) s 0
        gc uQ := by
    unfold generalCoarseGrainingL2TwoExponentRHS generalCoarseGrainingL2TwoExponentFluxDefectRHS
    ring
  have hsqrtfac : Real.sqrt ((1 - Real.rpow (3 : ℝ) (-2 * ((1 / 2 : ℝ) - s / 2)))⁻¹) ≤ 3 := by
    have h := negNormSqrtFactor_slot_le_three (s := 4 * s / 3) (by linarith)
    rwa [show 3 * (4 * s / 3) / 8 = s / 2 by ring] at h
  rw [show 2 * (s / 2) = s by ring, ← hN, ← hP2, coarseGrainingDatum_u, hRHSC] at hmain
  have hcorr := replacementCorrection_l2_le hσ uQ hgcQ hs hs1 hreg
  rw [← hN, Fintype.card_fin] at hcorr
  have hmem : ∀ w : H1Function (openCubeSet Q), MemLp w.toFun 2 (normalizedCubeMeasure Q) :=
    fun w ↦ memLp_scalar_normalizedCubeMeasure w.memL2
  have htri : cubeLpNorm Q 2 (harmonicCorrector (scalarComparator hσ) uQ).toH1Function.toFun ≤
      cubeLpNorm Q 2 (replacementDefect (scalarComparator hσ) uQ hgcQ).toH1Function.toFun +
        cubeLpNorm Q 2
          (replacementCorrection (scalarComparator hσ) uQ hgcQ).toH1Function.toFun := by
    have hdef : (replacementDefect (scalarComparator hσ) uQ hgcQ).toH1Function.toFun =
        (dirichletCorrector (scalarComparator hσ) uQ hgcQ).toH1Function.toFun :=
      H10Function.toCubeSet_toH1Function_toFun _
    rw [hdef]
    refine cubeLpNorm_two_sub_le Q (fun y ↦ ?_) (hmem _) (hmem _)
    rw [replacementCorrection_toFun]
    ring
  have hnormv : normalizedL2On (openCubeSet Q)
        (fun y ↦ uQ.toFun y - (forcedReplacement (scalarComparator hσ) uQ h0mem).toFun y) =
      cubeLpNorm Q 2 (harmonicCorrector (scalarComparator hσ) uQ).toH1Function.toFun := by
    have hfun : (fun y ↦ uQ.toFun y - (forcedReplacement (scalarComparator hσ) uQ h0mem).toFun y) =
        (harmonicCorrector (scalarComparator hσ) uQ).toH1Function.toFun :=
      funext fun y ↦ (dirichletCorrector_toFun_eq_sub (scalarComparator hσ) uQ h0mem y).symm
    rw [hfun]
    exact normalizedL2On_openCubeSet_eq_cubeLpNorm Q
      (harmonicCorrector (scalarComparator hσ) uQ).toH1Function.memL2
  rw [hnormv]
  have hw10 : 0 ≤ cubeBesovScaleWeight (1 : ℝ) Q := by
    unfold cubeBesovScaleWeight
    exact Real.rpow_nonneg (by rw [cubeScaleFactor]; exact zpow_nonneg three_pos.le _) _
  obtain ⟨w1, hw1⟩ : ∃ w, w = cubeBesovScaleWeight (1 : ℝ) Q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = scaleNormalizedPositiveBesovVectorSeminormTwo Q s gc := ⟨_, rfl⟩
  obtain ⟨En, hEn⟩ : ∃ E, E = h1EnergyNormOnCube Q F uQ := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R, R = generalCoarseGrainingL2TwoExponentRHS 1 Q F (scalarComparator hσ) s
      (s / 4) s 0 gc uQ := ⟨_, rfl⟩
  rw [← hw1] at hmain hcorr hw10 ⊢
  rw [← hB] at hcorr hrhs hB0 ⊢
  rw [← hEn] at hrhs ⊢
  rw [← hR1] at hmain hrhs
  obtain ⟨Ld, hLd⟩ : ∃ L, L = cubeLpNorm Q 2
      (replacementDefect (scalarComparator hσ) uQ hgcQ).toH1Function.toFun := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ L, L = cubeLpNorm Q 2
      (replacementCorrection (scalarComparator hσ) uQ hgcQ).toH1Function.toFun := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = cubeLpNorm Q 2
      (harmonicCorrector (scalarComparator hσ) uQ).toH1Function.toFun := ⟨_, rfl⟩
  rw [show (cubeLpNorm Q 2 fun y ↦ (replacementDefect (scalarComparator hσ) uQ
      hgcQ).toH1Function.toFun y) = Ld from hLd.symm] at hmain
  rw [show (cubeLpNorm Q 2 fun y ↦ (replacementCorrection (scalarComparator hσ) uQ
      hgcQ).toH1Function.toFun y) = Lc from hLc.symm] at hcorr
  rw [← hL, ← hLd, ← hLc] at htri
  rw [← hL]
  have hs4n : 0 ≤ s ^ (-4 : ℝ) := Real.rpow_nonneg hs.le _
  have hs6n : 0 ≤ s ^ (-6 : ℝ) := Real.rpow_nonneg hs.le _
  have hEn0 : 0 ≤ En := hEn ▸ Real.sqrt_nonneg _
  obtain ⟨A, hA⟩ : ∃ A, A = s ^ (-4 : ℝ) * (Real.sqrt σ * e * En) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = s ^ (-6 : ℝ) * B := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg hs4n
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) he0) hEn0)
  have hZ0 : 0 ≤ Z := hZ ▸ mul_nonneg hs6n hB0
  rw [← hA, ← hZ] at hrhs ⊢
  have h1 : σ * (w1 * Ld) ≤ K1 * (A + Z) := by
    have hmid : P2 * R1 ≤ P2 * (200000 * (A + Z)) := mul_le_mul_of_nonneg_left hrhs hP20.le
    have hfac0 : 0 ≤ N * Real.sqrt ((1 - Real.rpow (3 : ℝ) (-2 * ((1 / 2 : ℝ) - s / 2)))⁻¹) :=
      mul_nonneg hN0.le (Real.sqrt_nonneg _)
    refine hmain.trans ((mul_le_mul_of_nonneg_left hmid hfac0).trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtfac hN0.le)
      (mul_nonneg hP20.le (mul_nonneg (by norm_num) (add_nonneg hA0 hZ0)))).trans_eq ?_
    rw [hK1]
    ring
  have h2 : σ * (w1 * Lc) ≤ K2 * Z := by
    refine hcorr.trans ?_
    have hfac := negativeToL2Factor_le_rpow_neg_half hs hs1
    rw [Real.rpow_eq_pow] at hfac
    have hfac' : negativeToL2Factor s ≤ Real.sqrt (3 / 2) * s ^ (-6 : ℝ) :=
      hfac.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac'
      (mul_nonneg zero_le_two hN0.le)) (mul_nonneg (Real.sqrt_nonneg _) hB0)).trans_eq ?_
    rw [hK2, hZ]
    ring
  have hstep : σ * (w1 * L) ≤ σ * (w1 * Ld) + σ * (w1 * Lc) := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hw10) hσ.le
  have hx : 0 ≤ K2 * A := mul_nonneg hK20 hA0
  linear_combination hstep + h1 + h2 + hx

end AnomalousScaling
