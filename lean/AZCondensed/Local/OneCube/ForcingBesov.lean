module

public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Book.Ch03.Definitions
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.BesovBridge

/-! # The fractional seminorm controls the positive Besov forcing norm

Adapted from `AnomalousScaling/Prelim/HomogDet/Forcing.lean`. The ambient norm comparisons come from
the dependency's Euclidean geometry API.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch03 AZCondensed.Prelim
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

/-- The pointwise comparison of the sup-norm Gagliardo kernel with the Euclidean one. -/
private theorem enorm_gagliardoKernel_sq_le [NeZero d] {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (g : Vec d → Vec d) (x y : Vec d) :
    ‖Gagliardo.gagliardoKernel t 2 g (x, y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 2)) *
        (ENNReal.ofReal (vecNormSq (g x - g y)) *
          ENNReal.ofReal (euclideanNorm (x - y)) ^ (-((d : ℝ) + 2 * t))) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  rcases eq_or_ne x y with rfl | hxy
  · simp [Gagliardo.gagliardoKernel_apply]
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hv : 0 < euclideanNorm (x - y) := hn.trans_le (norm_le_euclideanNorm _)
  set e : ℝ := (d : ℝ) + 2 * t with he
  have he0 : 0 ≤ e := by positivity
  have hker : ‖Gagliardo.gagliardoKernel t 2 g (x, y)‖ ^ 2 =
      ‖x - y‖ ^ (-e) * ‖g x - g y‖ ^ 2 := by
    rw [Gagliardo.gagliardoKernel_apply, dist_eq_norm, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_pow,
      ← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 2
    simp only [Gagliardo.kernelExponent, ENNReal.toReal_ofNat, he]
    push_cast
    ring
  have hpow : ‖x - y‖ ^ (-e) ≤ (d : ℝ) ^ ((d : ℝ) + 2) * euclideanNorm (x - y) ^ (-e) := by
    have h1 : ((d : ℝ) * ‖x - y‖) ^ (-e) ≤ euclideanNorm (x - y) ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos hv (euclideanNorm_le_dimension_mul_norm _) (neg_nonpos.2 he0)
    rw [Real.mul_rpow (Nat.cast_nonneg (α := ℝ) d) (norm_nonneg _)] at h1
    have hse : 0 < (d : ℝ) ^ e := Real.rpow_pos_of_pos (one_pos.trans_le hd) _
    calc ‖x - y‖ ^ (-e)
        = (d : ℝ) ^ e * ((d : ℝ) ^ (-e) * ‖x - y‖ ^ (-e)) := by
          rw [Real.rpow_neg (Nat.cast_nonneg (α := ℝ) d), ← mul_assoc, mul_inv_cancel₀ hse.ne', one_mul]
      _ ≤ (d : ℝ) ^ ((d : ℝ) + 2) * euclideanNorm (x - y) ^ (-e) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hd (by linarith only [ht1, he])) h1
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) _)
              (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) _)
  have hg : ‖g x - g y‖ ^ 2 ≤ vecNormSq (g x - g y) := by
    rw [← euclideanNorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclideanNorm _) 2
  have hreal : ‖Gagliardo.gagliardoKernel t 2 g (x, y)‖ ^ 2 ≤
      (d : ℝ) ^ ((d : ℝ) + 2) * (vecNormSq (g x - g y) * euclideanNorm (x - y) ^ (-e)) := by
    rw [hker]
    refine (mul_le_mul hpow hg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg (α := ℝ) d) _) (Real.rpow_nonneg (euclideanNorm_nonneg _) _))).trans_eq ?_
    ring
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) _),
    ENNReal.ofReal_mul (show 0 ≤ vecNormSq (g x - g y) by
      exact vecNormSq_nonneg _),
    ← ENNReal.ofReal_rpow_of_pos hv] at h
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

/-- The sup-norm Gagliardo seminorm of the cube is at most `C(d) 𝔥_t`. -/
private theorem cubeGagliardoESeminorm_le_fracSeminorm [NeZero d] {Q : TriadicCube d} {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g) :
    Gagliardo.cubeGagliardoESeminorm Q t 2 g ≤
        ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) *
          fracSeminorm t (openCubeSet Q) g ∧
      AEStronglyMeasurable (Gagliardo.gagliardoKernel t 2 g)
        (Gagliardo.gagliardoCubeMeasure Q) := by
  have hrestr : volume.restrict (cubeSet Q) = volume.restrict (openCubeSet Q) :=
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  have hgm : AEStronglyMeasurable g (cubeMeasure Q) := by
    rw [cubeMeasure, hrestr]
    exact hg.aestronglyMeasurable
  have hnm : AEStronglyMeasurable g (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure]
    exact hgm.smul_measure _
  have : IsFiniteMeasure (cubeMeasure Q) :=
    ⟨lt_top_iff_ne_top.2 (cubeMeasure_apply_univ_ne_top Q)⟩
  have hk : AEStronglyMeasurable (Gagliardo.gagliardoKernel t 2 g)
      (Gagliardo.gagliardoCubeMeasure Q) :=
    (measurable_dist.pow_const _).aestronglyMeasurable.smul
      ((hnm.comp_fst (ν := cubeMeasure Q)).sub (hgm.comp_snd (μ := normalizedCubeMeasure Q)))
  refine ⟨?_, hk⟩
  have hvol : volume (openCubeSet Q) = ENNReal.ofReal (cubeVolume Q) := by
    rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal]
  have hnorm : normalizedCubeMeasure Q =
      (volume (openCubeSet Q))⁻¹ • volume.restrict (openCubeSet Q) := by
    rw [normalizedCubeMeasure, cubeMeasure, hrestr, hvol,
      ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]
  rw [Gagliardo.Internal.cubeGagliardoESeminorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hk, ENNReal.toReal_ofNat,
    fracSeminorm, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [Gagliardo.gagliardoCubeMeasure, lintegral_prod _ (hk.enorm.pow_const _), hnorm,
    lintegral_smul_measure, cubeMeasure, hrestr, smul_eq_mul, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y ↦ enorm_gagliardoKernel_sq_le ht ht1 g x y

/-- A forcing `g ∈ H^t` has CoarseGraining's Besov regularity, with
`3^{t l}[g]_{B̲^t_{2,2}} ≤ C(d) 3^{t l} 𝔥_t(g;□_l)`. -/
theorem exists_forceBesov_le_fracSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (t : ℝ), 0 < t → t < 1 → ∀ g : Vec d → Vec d,
      MemVectorL2 (openCubeSet (originCube d l)) g →
      fracSeminorm t (openCubeSet (originCube d l)) g ≠ ∞ →
      ForceBesovRegularity (originCube d l) t g ∧
        scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) t g ≤
          C * (3 : ℝ) ^ (t * l) * (fracSeminorm t (openCubeSet (originCube d l)) g).toReal := by
  set K : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 2)) ^ (1 / 2 : ℝ) with hK
  have hKtop : K ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hC := besovGagliardoConstant_nonneg d
  refine ⟨besovGagliardoConstant d * K.toReal + 1, by positivity, ?_⟩
  intro l t ht ht1 g hg hfin
  set Q := originCube d l with hQ
  obtain ⟨hle, _⟩ := cubeGagliardoESeminorm_le_fracSeminorm (Q := Q) ht ht1.le hg
  have hL2 : MemLp g 2 (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure, cubeMeasure,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hW : Gagliardo.MemWsp Q t 2 g := by
    change eLpNorm _ _ _ < ∞
    rw [← Gagliardo.Internal.cubeGagliardoESeminorm_def]
    exact hle.trans_lt (ENNReal.mul_lt_top hKtop.lt_top hfin.lt_top)
  refine ⟨forceBesovRegularity_of_memWsp Q g ht ht1.le hL2 hW, ?_⟩
  refine (scaleNormalizedPositiveBesovVectorSeminormTwo_le_gagliardo Q g ht ht1.le hL2 hW).trans ?_
  have hw : cubeBesovScaleWeight (-t) Q = (3 : ℝ) ^ (t * l) := by
    rw [cubeBesovScaleWeight, neg_neg, show cubeScaleFactor Q = (3 : ℝ) ^ l from rfl,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hreal : (Gagliardo.cubeGagliardoESeminorm Q t 2 g).toReal ≤
      K.toReal * (fracSeminorm t (openCubeSet Q) g).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKtop hfin) hle
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (t * l) := Real.rpow_pos_of_pos three_pos _
  have hf := ENNReal.toReal_nonneg (a := fracSeminorm t (openCubeSet Q) g)
  rw [hw]
  refine (mul_le_mul_of_nonneg_left hreal (mul_nonneg hC h3.le)).trans ?_
  nlinarith only [mul_nonneg h3.le hf]

/-- Finite Euclidean fractional seminorm gives an (L^2) witness for the
ambient Gagliardo kernel on the product of the restricted volume measures. -/
theorem memLp_gagliardoKernel_of_fracSeminorm_lt_top [NeZero d] {U : Set (Vec d)}
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {g : Vec d → Vec d}
    (hU : volume U ≠ ∞) (hg : MemVectorL2 U g)
    (hfrac : fracSeminorm t U g < ⊤) :
    MemLp (Gagliardo.gagliardoKernel t 2 g) 2
      ((volume.restrict U).prod (volume.restrict U)) := by
  let μ := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hU
  have hm : AEStronglyMeasurable (Gagliardo.gagliardoKernel t 2 g) (μ.prod μ) :=
    (measurable_dist.pow_const _).aestronglyMeasurable.smul
      ((hg.aestronglyMeasurable.comp_fst (ν := μ)).sub
        (hg.aestronglyMeasurable.comp_snd (μ := μ)))
  change eLpNorm (Gagliardo.gagliardoKernel t 2 g) 2 (μ.prod μ) < ⊤
  let K := ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
    ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * t))
  have hk : K ≠ ∞ := by
    intro he
    change ((volume U)⁻¹ * K) ^ (1 / 2 : ℝ) < ⊤ at hfrac
    rw [he, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hU), ENNReal.top_rpow_of_pos (by norm_num)] at hfrac
    exact (lt_irrefl _) hfrac
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat, lintegral_prod _ (hm.enorm.pow_const _)]
  have hbound :
      (∫⁻ x in U, ∫⁻ y in U, ‖Gagliardo.gagliardoKernel t 2 g (x,y)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 2)) * K := by
    dsimp only [K]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (enorm_gagliardoKernel_sq_le ht ht1 g x)
  exact (ENNReal.rpow_le_rpow hbound (by norm_num)).trans_lt
    (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk)))

end AZCondensed.Local.OneCube
