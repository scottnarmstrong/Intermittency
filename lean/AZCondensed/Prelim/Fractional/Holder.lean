module

public import AZCondensed.Prelim.Fractional.Norms
import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoEmbedding
import Algsuperdiff.Section5.Support.DirichletSolvability
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.CoarseGraining.OriginCubeEllipticRecovery.QuadraticMu

/-! # The mixed fractional norm of Hölder forcing

The radial estimate is the one used in the paper. Adapted from
`AnomalousScaling/Prelim/Defs/Seminorms.lean` (the Hölder embedding).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.Section5.Support
open scoped ENNReal Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem holderHalfSup_bound {U : Set (Vec d)} {g : Vec d → Vec d}
    (h : holderHalfSup U g ≠ ∞) {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    euclideanNorm (g x - g y) ≤ (holderHalfSup U g).toReal * (euclideanDist x y) ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hp : 0 < euclideanDist x y := lt_of_le_of_ne (euclideanDist_nonneg _ _)
    (Ne.symm (fun he ↦ hxy (euclideanDist_eq_zero_iff.1 he)))
  have he : ENNReal.ofReal (euclideanNorm (g x - g y) / (euclideanDist x y) ^ (1 / 2 : ℝ)) ≤
      holderHalfSup U g := le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  rw [← ENNReal.ofReal_toReal h, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    div_le_iff₀ (Real.rpow_pos_of_pos hp _)] at he
  exact he

private theorem holderHalfSup_memVectorL2 (x : Vec d) (k : ℤ) (g : Vec d → Vec d)
    (h : holderHalfSup (cube x k) g ≠ ∞) : MemVectorL2 (cube x k) g := by
  let M := (holderHalfSup (cube x k) g).toReal
  apply memVectorL2_of_holderSeminormBoundOn_cubeSetAt (K := M * Real.sqrt d) (alpha := 1 / 2)
    (by positivity) (by norm_num)
  intro y hy z hz
  have hbd := holderHalfSup_bound h hy hz
  refine (norm_le_euclideanNorm _).trans (hbd.trans ?_)
  unfold euclideanDist
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc M * Real.sqrt (euclideanNorm (y - z))
      ≤ M * Real.sqrt (d * ‖y - z‖) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (euclideanNorm_le_dimension_mul_norm _)) ENNReal.toReal_nonneg
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ))]; ring

private theorem holderHalf_l2_center_le (x : Vec d) (k : ℤ) (g : Vec d → Vec d)
    (h : holderHalfSup (cube x k) g ≠ ∞) :
    normalizedL2On (cube x k) (fun y ↦ euclideanNorm (g y - volumeAverageVec (cube x k) g)) ≤
      Real.sqrt d * (3 : ℝ) ^ ((k : ℝ) / 2) * (holderHalfSup (cube x k) g).toReal := by
  let Q := cube x k
  let M := (holderHalfSup Q g).toReal
  have hdom : IsOpenBoundedConvexDomain Q := isOpenBoundedConvexDomain_cubeSetAt x k
  have hQm := hdom.isOpen.measurableSet
  let : IsFiniteMeasure (volumeMeasureOn Q) := hdom.isFiniteMeasure_restrict_volume
  have hvol : (volume Q).toReal ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨(hdom.isOpen.measure_pos volume (cubeSetAt_nonempty x k)).ne', hdom.volume_lt_top.ne⟩
  have hg := holderHalfSup_memVectorL2 x k g h
  have hmean (y : Vec d) : volumeAverageVec Q (fun z ↦ g y - g z) = g y - volumeAverageVec Q g := by
    ext i
    change volumeAverage Q ((fun _ ↦ g y i) - fun z ↦ g z i) = _
    rw [volumeAverage_sub (integrable_const _) ((memScalarL2_coord_of_memVectorL2 hg i).integrable (by norm_num)),
      volumeAverage_const hvol]
    rfl
  have hbd (y z : Vec d) (hy : y ∈ Q) (hz : z ∈ Q) :
      vecNormSq (g y - g z) ≤ M ^ 2 * (d * (3 : ℝ) ^ k) := by
    have hdist : euclideanDist y z ≤ d * (3 : ℝ) ^ k :=
      (euclideanNorm_le_dimension_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_lt_of_mem_cubeSetAt hy hz).le (by positivity))
    rw [← euclideanNorm_sq]
    refine (pow_le_pow_left₀ (euclideanNorm_nonneg _) (holderHalfSup_bound h hy hz) 2).trans ?_
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (euclideanDist_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hdist (sq_nonneg _)
  have hcenter (y : Vec d) (hy : y ∈ Q) :
      vecNormSq (g y - volumeAverageVec Q g) ≤ M ^ 2 * (d * (3 : ℝ) ^ k) := by
    have hdiff : MemVectorL2 Q (fun z ↦ g y - g z) := (memVectorL2_const (U := Q) (g y)).sub hg
    rw [← hmean y]
    refine (vecNormSq_volumeAverage_le_volumeAverage_vecNormSq hQm hvol hdiff).trans ?_
    exact volumeAverage_le_of_le_on hQm (integrableOn_vecDot_of_memVectorL2 hdiff hdiff) hvol
      (fun z hz ↦ hbd y z hy hz)
  have hdiff : MemVectorL2 Q (fun y ↦ g y - volumeAverageVec Q g) := hg.sub (memVectorL2_const _)
  have ha := volumeAverage_le_of_le_on hQm (integrableOn_vecDot_of_memVectorL2 hdiff hdiff) hvol hcenter
  unfold normalizedL2On
  simp_rw [euclideanNorm_sq]
  refine (Real.sqrt_le_sqrt ha).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg,
    Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ)), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  dsimp [Q]
  ring

private theorem holderHalf_frac_le (x : Vec d) (k : ℤ) (g : Vec d → Vec d) [NeZero d]
    (h : holderHalfSup (cube x k) g ≠ ∞) :
    fracSeminorm (1 / 4) (cube x k) g ≤
      ENNReal.ofReal (Real.sqrt (radialKernelConst d ((d : ℝ) - 1 / 2)) *
        (3 : ℝ) ^ ((k : ℝ) / 4) * (holderHalfSup (cube x k) g).toReal) := by
  let Q := cube x k
  let M := (holderHalfSup Q g).toReal
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  let β := (d : ℝ) - 1 / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβd : β < d := by dsimp [β]; linarith
  have hdom : IsOpenBoundedConvexDomain Q := isOpenBoundedConvexDomain_cubeSetAt x k
  have hQm := hdom.isOpen.measurableSet
  have hQ0 : volume Q ≠ 0 := (hdom.isOpen.measure_pos volume (cubeSetAt_nonempty x k)).ne'
  have hQt : volume Q ≠ ∞ := hdom.volume_lt_top.ne
  let R : ℝ := (3 : ℝ) ^ k
  have hR : 0 < R := zpow_pos three_pos _
  have hball (y : Vec d) (hy : y ∈ Q) : Q ⊆ Metric.ball y R := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_sub_lt_of_mem_cubeSetAt hz hy
  have hpt (y z : Vec d) (hy : y ∈ Q) (hz : z ∈ Q) :
      ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (euclideanDist y z) ^ (-((d : ℝ) + 2 * (1 / 4))) ≤
      ENNReal.ofReal (M ^ 2) * ‖y - z‖ₑ ^ (-β) := by
    rcases eq_or_ne y z with rfl | hyz
    · simp [vecNormSq, vecDot]
    have hp : 0 < euclideanDist y z := lt_of_le_of_ne (euclideanDist_nonneg _ _)
      (Ne.symm (fun he ↦ hyz (euclideanDist_eq_zero_iff.1 he)))
    have hsq : vecNormSq (g y - g z) ≤ M ^ 2 * euclideanDist y z := by
      rw [← euclideanNorm_sq]
      refine (pow_le_pow_left₀ (euclideanNorm_nonneg _) (holderHalfSup_bound h hy hz) 2).trans_eq ?_
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp.le]
    calc
      _ ≤ ENNReal.ofReal (M ^ 2 * euclideanDist y z) *
          ENNReal.ofReal (euclideanDist y z) ^ (-((d : ℝ) + 2 * (1 / 4))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hsq) le_rfl
      _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (euclideanDist y z) ^ (-β) := by
        rw [ENNReal.ofReal_mul (sq_nonneg M), mul_assoc]
        congr 1
        conv_lhs => arg 1; rw [← ENNReal.rpow_one (ENNReal.ofReal (euclideanDist y z))]
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top]
        congr 1
        dsimp [β]
        ring
      _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [← ofReal_norm, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (norm_le_euclideanNorm _)) hβ.le)
  let A := radialKernelConst d β
  have hA : 0 ≤ A := (radialKernelConst_pos hβd).le
  have hinner : ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (vecNormSq (g y - g z)) *
      ENNReal.ofReal (euclideanDist y z) ^ (-((d : ℝ) + 2 * (1 / 4))) ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (A * (R ^ d * R ^ (-β))) * volume Q := by
    refine (setLIntegral_mono' hQm fun y hy ↦ ?_).trans_eq (setLIntegral_const _ _)
    refine (setLIntegral_mono' hQm fun z hz ↦ hpt y z hy hz).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_enorm_sub_rpow_neg_le_of_subset_ball (hball y hy) hR hβ hβd)
  have hRpow : R ^ d * R ^ (-β) = ((3 : ℝ) ^ ((k : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]
    have he : (d : ℝ) + -β = 1 / 2 := by dsimp [β]; ring
    rw [he]
    dsimp [R]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  unfold fracSeminorm
  refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hinner) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [mul_comm _ (volume Q), ← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul, hRpow,
    ← ENNReal.ofReal_mul (sq_nonneg M)]
  have he : M ^ 2 * (A * ((3 : ℝ) ^ ((k : ℝ) / 4)) ^ 2) =
      (Real.sqrt A * (3 : ℝ) ^ ((k : ℝ) / 4) * M) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA]
    ring
  rw [he, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by positivity)]

private theorem fracFullNorm_center_congr_ae (L : ℤ) (U : Set (Vec d)) {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') :
    fracFullNorm L U (fun x ↦ g x - volumeAverageVec U g) =
      fracFullNorm L U (fun x ↦ g' x - volumeAverageVec U g') := by
  have hm : volumeAverageVec U g = volumeAverageVec U g' := by
    ext i
    unfold volumeAverageVec volumeAverage
    congr 1
    exact integral_congr_ae (h.mono fun x hx ↦ congrFun hx i)
  rw [fracFullNorm, fracFullNorm, fracSeminorm_sub_const, fracSeminorm_sub_const,
    fracSeminorm_congr_ae _ _ h, hm]
  congr 2
  unfold normalizedL2On volumeAverage
  congr 2
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp; rw [hx])

/-- Equation (3.24). The centred forcing has mixed fractional norm bounded by the scale-weighted
Hölder seminorm, equivalently by the homogenized diffusivity times the forcing budget. -/
theorem fracFullNorm_center_le_holderHalf (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (k : ℤ) (g : Vec d → Vec d) (σ : ℝ),
      0 < σ → holderHalfSeminorm (cube x k) g ≠ ∞ →
      MemVectorL2 (cube x k) g ∧
      fracFullNorm k (cube x k) (fun y ↦ g y - volumeAverageVec (cube x k) g) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((k : ℝ) / 2)) * holderHalfSeminorm (cube x k) g ∧
      ENNReal.ofReal (C * (3 : ℝ) ^ ((k : ℝ) / 2)) * holderHalfSeminorm (cube x k) g =
        ENNReal.ofReal (C * σ) * forcingBudget σ k (cube x k) g := by
  let A := Real.sqrt (radialKernelConst d ((d : ℝ) - 1 / 2))
  let C := Real.sqrt (d : ℝ) + A
  have hC : 0 < C := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))) (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro x k g σ hσ hfin
  let Q := cube x k
  have hrep : ∃ g' : Vec d → Vec d, g' =ᵐ[volume.restrict Q] g ∧ holderHalfSup Q g' ≠ ∞ := by
    by_contra hn
    apply hfin
    unfold holderHalfSeminorm
    apply top_unique
    refine le_iInf₂ fun g' hg' ↦ ?_
    have ht : holderHalfSup Q g' = ∞ := by
      by_contra he
      exact hn ⟨g', hg', he⟩
    rw [ht]
  obtain ⟨g', hg', htop⟩ := hrep
  refine ⟨(holderHalfSup_memVectorL2 x k g' htop).ae_eq hg', ?_, ?_⟩
  · unfold holderHalfSeminorm
    have hpos : 0 < C * (3 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun f hf ↦ ?_
    by_cases ht : holderHalfSup Q f = ∞
    · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    rw [fracFullNorm_center_congr_ae _ _ hf.symm, fracFullNorm, fracSeminorm_sub_const]
    have hl := holderHalf_l2_center_le x k f ht
    have hfrac := holderHalf_frac_le x k f ht
    refine (add_le_add (ENNReal.ofReal_le_ofReal hl) (mul_le_mul' le_rfl hfrac)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp : (3 : ℝ) ^ ((k : ℝ) / 4) * (3 : ℝ) ^ ((k : ℝ) / 4) = (3 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    change _ = C * (3 : ℝ) ^ ((k : ℝ) / 2) * (holderHalfSup Q f).toReal
    dsimp only [C, A]
    rw [← hp]
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  · unfold forcingBudget
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC.le hσ.le)]
    congr 1
    congr 1
    field_simp

end AZCondensed.Prelim
