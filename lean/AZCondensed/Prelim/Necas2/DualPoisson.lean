module

public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.H1.Definitions
import AZCondensed.Prelim.Dirichlet.PoissonEnergy
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.CenteredCubeHsRegularity
import Homogenization.Book.Ch03.ABK26.FluxComparisonDefinitions
import Homogenization.Sobolev.Foundations.HodgeCubeBridge
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section5.Support.Translation

/-! # The fractional estimate for the dual Dirichlet Poisson solution. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (normalizedL2On normalizedVolumeMeasureOn)
open Algsuperdiff.Section5.Support
open scoped ENNReal Pointwise

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

private theorem dual_pullback_norms (z : Vec d) (k : ℤ)
    (s : FractionalOrder) (g : Vec d → Vec d)
    (G : CenteredCubeEuclideanL2Field d k)
    (hG : G.toField = fun y ↦ g (y + z)) :
    let U := translateSet z (openCubeSet (originCube d k))
    (centeredCubeDomain d k).normalizedEuclideanLpENorm 2 G =
      ENNReal.ofReal (normalizedL2On U (fun x ↦ euclideanNorm (g x))) ∧
    centeredCubeEuclideanHsESeminorm s G = fracSeminorm s.1 U g := by
  let Q := originCube d k
  let V := openCubeSet Q
  have hμ : normalizedCubeMeasure Q = (volume V)⁻¹ • volume.restrict V := by
    have hv : volume V = ENNReal.ofReal (cubeVolume Q) := by
      rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal]
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
      hv, ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]
  have he : ∀ x, G x = g (x + z) := congrFun hG
  have hmp := measurePreserving_addRight_restrict_translateSet z V
  have hemb := (Homeomorph.addRight z).measurableEmbedding
  constructor
  · have hm := G.euclideanMagnitudeMemL2
    rw [centeredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure] at hm
    unfold BoundedMeasurableDomain.normalizedEuclideanLpENorm BoundedMeasurableDomain.normalizedLpENorm
    rw [centeredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
    rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      normalizedL2On, Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight,
      volumeAverage, hμ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div, Real.norm_eq_abs, sq_abs, he]
    rfl
  · have hprod : centeredCubeEuclideanHsProductMeasure d k =
        ((volume V)⁻¹ • volume.restrict V).prod (volume.restrict V) := by
      rw [centeredCubeEuclideanHsProductMeasure_eq_gagliardoCubeMeasure,
        Gagliardo.gagliardoCubeMeasure, hμ, cubeMeasure,
        volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    have hmeas := aemeasurable_centeredCubeEuclideanHsIntegrand s G
    rw [hprod] at hmeas
    rw [centeredCubeEuclideanHsESeminorm, centeredCubeEuclideanHsEnergy, hprod,
      lintegral_prod _ hmeas, lintegral_smul_measure, fracSeminorm,
      volume_translateSet_eq, smul_eq_mul, ← hmp.lintegral_comp_emb hemb,
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    refine congrArg (fun I ↦ ((volume V)⁻¹ * I) ^ (1 / 2 : ℝ)) (lintegral_congr fun x ↦ ?_)
    rw [← hmp.lintegral_comp_emb hemb]
    apply lintegral_congr
    intro y
    unfold centeredCubeEuclideanHsIntegrand
    rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq, he, he, euclideanDist_add_right]
    rcases eq_or_ne x y with rfl | hxy
    · simp [vecNormSq, vecDot]
    have hp : 0 < euclideanDist x y := lt_of_le_of_ne (euclideanDist_nonneg _ _)
      (Ne.symm (fun h ↦ hxy (euclideanDist_eq_zero_iff.1 h)))
    change ENNReal.ofReal (vecNormSq (g (x + z) - g (y + z)) /
      euclideanDist x y ^ ((d : ℝ) + 2 * s.1)) = _
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le,
      ENNReal.ofReal_mul (vecNormSq_nonneg _), ENNReal.ofReal_rpow_of_pos hp]

private theorem dual_poisson_mixed_bound (C : ℝ≥0∞) (L k : ℤ) (hL : L ≤ k)
    (A B X Y : ℝ≥0∞) (he : X ≤ A)
    (hr : ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) * X + Y ≤
      C * (ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) * A + B)) :
    X + ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * Y ≤
      (1 + C) * (A + ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * B) := by
  let a := ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4))
  let b := ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4))
  have hab : b * a ≤ 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have hh : (L : ℝ) ≤ k := by exact_mod_cast hL
      linarith)
  change X + b * Y ≤ (1 + C) * (A + b * B)
  calc
    _ ≤ A + b * (C * (a * A + B)) :=
      add_le_add he (mul_le_mul' le_rfl ((le_self_add (a := Y) (b := a * X) |>.trans_eq (add_comm _ _)).trans hr))
    _ = A + C * ((b * a) * A + b * B) := by ring
    _ ≤ (A + b * B) + C * (A + b * B) := by
      apply add_le_add le_self_add
      apply mul_le_mul' le_rfl
      exact add_le_add (by simpa only [one_mul] using mul_le_mul' hab (le_refl A)) le_rfl
    _ = _ := by rw [add_mul, one_mul]

/-- Lemma 3.2 (dual solution). Dual testing identifies the normalized pairing, and fractional
Dirichlet regularity controls the mixed norm at every shorter scale by the centered datum. -/
theorem exists_dual_poisson_fractional_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v ψ : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.toH1Function.grad x) (w.toH1Function.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.toH1Function.grad x)) →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad x)) =
            ∫ x in cube z k, vecDot (φ x) (w.toH1Function.grad x)) →
        volumeAverage (cube z k) (fun x ↦ vecDot (v.toH1Function.grad x) (φ x)) =
          volumeAverage (cube z k) (fun x ↦ vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x)) ∧
        volumeAverage (cube z k) (fun x ↦ vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x)) =
          volumeAverage (cube z k) (fun x ↦ vecDot (F x) (ψ.toH1Function.grad x)) ∧
        fracFullNorm L (cube z k) ψ.toH1Function.grad ≤ ENNReal.ofReal C *
          fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) ∧
        fracSeminorm (1 / 4) (cube z k) ψ.toH1Function.grad ≠ ∞ := by
  let s : FractionalOrder := ⟨1 / 4, by constructor <;> norm_num⟩
  obtain ⟨C, hC, hreg⟩ := exists_centeredCubeDirichletEuclideanHsFullENormRegularity d s
  refine ⟨1 + C.toReal, by positivity, ?_⟩
  intro z k L hL F φ v ψ _hF hφ hsemi hv hψ
  refine ⟨?_, ?_, ?_⟩
  · unfold volumeAverage
    congr 1
    simpa only [vecDot_comm] using (hψ v).symm
  · unfold volumeAverage
    rw [hv ψ]
  have hQ : cube z k = translateSet z (openCubeSet (originCube d k)) := cubeSetAt_eq_translateSet z k
  revert ψ hφ hsemi hψ
  rw [hQ]
  intro ψ hφ hsemi hψ
  let Q := originCube d k
  let U := translateSet z (openCubeSet Q)
  have hvol : volume U < ∞ := by
    change volume (translateSet z (openCubeSet Q)) < ∞
    rw [volume_translateSet_eq]
    exact volume_openCubeSet_lt_top Q
  have : IsFiniteMeasure (volumeMeasureOn U) := ⟨by simpa [volumeMeasureOn] using hvol⟩
  let g : Vec d → Vec d := fun x ↦ φ x - volumeAverageVec U φ
  have hg : MemVectorL2 U g := hφ.sub (memLp_const _)
  have hψg : ∀ w : H10Function U,
      (∫ x in U, vecDot (ψ.toH1Function.grad x) (w.toH1Function.grad x)) =
        ∫ x in U, vecDot (g x) (w.toH1Function.grad x) := by
    intro w
    rw [integral_vecDot_sub_const_zeroTraceGrad_eq hφ w, hψ w]
  have he := (poisson_energy ψ g hg hψg).2.2
  simp_rw [← euclideanNorm_sq] at he
  change normalizedL2On U (fun x ↦ euclideanNorm (ψ.toH1Function.grad x)) ≤
    normalizedL2On U (fun x ↦ euclideanNorm (g x)) at he
  have hg' := memVectorL2_comp_addRight_of_memVectorL2_translateSet (U := openCubeSet Q)
    (z := z) (show MemVectorL2 U (fun x ↦ -g x) from hg.neg)
  let Gneg : CenteredCubeEuclideanL2Field d k :=
    ⟨fun y ↦ -g (y + z), by
      rw [centeredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
      exact ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg'⟩
  let ψ₀ := H10Function.untranslate z ψ
  let p := centeredCubeGradientEuclideanL2Field ψ₀
  have hp : p.toField = fun y ↦ ψ.toH1Function.grad (y + z) := rfl
  -- The upstream equation is written with the opposite sign.
  have hprob : CubeDirichletDivergenceProblem Q ψ₀ Gneg := by
    intro w
    have h := hψg (w.translate z)
    rw [← (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).integral_comp
      (Homeomorph.addRight z).measurableEmbedding, ← (measurePreserving_addRight_restrict_translateSet z
      (openCubeSet Q)).integral_comp (Homeomorph.addRight z).measurableEmbedding] at h
    simpa [ψ₀, Gneg, vecDot_neg_left, integral_neg, H10Function.untranslate_toH1Function, H1Function.untranslate,
      H10Function.translate_toH1Function, H1Function.translate, Function.comp_def] using h
  have ⟨hp₂, hpₛ⟩ := dual_pullback_norms z k s ψ.toH1Function.grad p hp
  have ⟨hg₂, hgₛ⟩ := dual_pullback_norms z k s (fun y ↦ -g y) Gneg rfl
  simp only [euclideanNorm_neg] at hg₂
  have hn : fracSeminorm s.1 U (fun x ↦ -g x) = fracSeminorm s.1 U g := by
    have hnorm (x y : Vec d) : vecNormSq (-g x - -g y) = vecNormSq (g x - g y) := by
      have h : -g x - -g y = -(g x - g y) := by abel
      rw [h, ← euclideanNorm_sq, ← euclideanNorm_sq, euclideanNorm_neg]
    simp only [fracSeminorm, hnorm]
  rw [hn] at hgₛ
  have hR := hreg k Gneg ψ₀ hprob
  rw [centeredCubeEuclideanHsFullENorm_eq, centeredCubeEuclideanHsFullENorm_eq,
    hp₂, hpₛ, hg₂, hgₛ, exactOverlapRootWeight_originCube_eq_scale_rpow] at hR
  have hscale : (ENNReal.ofReal (centeredCubeScale k)) ^ (-s.1) =
      ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) := by
    rw [ENNReal.ofReal_rpow_of_pos (p := -s.1) (centeredCubeScale_pos k)]
    rw [centeredCubeScale,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 2
    change (k : ℝ) * -(1 / 4) = -(k : ℝ) / 4
    ring
  rw [hscale] at hR
  have hout := dual_poisson_mixed_bound C L k hL _ _ _ _ (ENNReal.ofReal_le_ofReal he) hR
  have hCeq : ENNReal.ofReal (1 + C.toReal) = 1 + C := by
    rw [ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hC.ne]
  refine ⟨?_, ?_⟩
  · rw [fracFullNorm, fracFullNorm, hCeq]
    exact hout
  · have hfin : fracSeminorm s.1 U g < ∞ := by
      change fracSeminorm (1 / 4) U g < ∞
      rw [fracSeminorm_sub_const]
      exact hsemi.lt_top
    exact ((le_self_add (a := fracSeminorm s.1 U ψ.toH1Function.grad) |>.trans_eq (add_comm _ _)).trans_lt
      (hR.trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, hfin⟩)))).ne

end AZCondensed.Necas
