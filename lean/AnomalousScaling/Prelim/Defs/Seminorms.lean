module

public import AnomalousScaling.Model.Core.Structure
public import AnomalousScaling.Prelim.Defs.Rotation
public import Algsuperdiff.Section4.Support.AffineExcess
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoRadial

/-!
# The seminorms of AZ §5.1

AZ `sections/05-preliminaries.tex:10-19`: the normalized oscillation `M(Q;w)`, the fractional
seminorm `𝔥_s(g;Q)` (ABK26 (C.1)), the negative Besov seminorm (ABK26 (C.4)), the Hölder-`1/2`
seminorm and the embedding `(e.pre.holder)`. All norms are Euclidean, as in AZ.

The excess `E(w,U)` of `05:10` is ABK26's `Algsuperdiff.Section4.Support.affineExcess`, and the
best affine fit `ℓ(w,U)` is a pair satisfying `IsAffineMinimizer` (its slope is
`AnomalousScaling.affineSlope`); neither is redefined here.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section4.Support (normalizedL2On affineExcess affineExcessScaled)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `M(Q;w) = 3^{-l} ‖w - (w)_Q‖_{L̲²(Q)}` for a cube `Q` of scale `l`. -/
@[expose] noncomputable def cubeOscillation (Q : Set (Vec d)) (l : ℤ) (w : Vec d → ℝ) : ℝ :=
  (3 : ℝ) ^ (-l) * normalizedL2On Q fun x ↦ w x - volumeAverage Q w

/-- `𝔥_s(g;U)`, the square root of the average over `x ∈ U` of
`∫_U |g(x) - g(y)|² |x - y|^{-d-2s} dy`. -/
@[expose] noncomputable def fracSeminorm (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ((volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
    ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) ^ (1 / 2 : ℝ)

/-- The negative Besov seminorm of `Q = R(x + □_l)`:
`[F]² = ∑_{k ≤ l} 3^{2sk} ⨍_{Q' ∈ 𝒬_k(Q)} |(F)_{Q'}|²` (here `k = l - n`). -/
@[expose] noncomputable def besovNegSeminorm (s : ℝ) (R : Mat d) (x : Vec d) (l : ℤ)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ))) *
    ((∑ᶠ z ∈ cellIndex d (l - n) l, ENNReal.ofReal (vecNormSq (volumeAverageVec
        (rotCube R (x + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n)) F))) /
      (cellIndex d (l - n) l).ncard)) ^ (1 / 2 : ℝ)

/-- The supremum of the difference quotients `|g(x) - g(y)| / |x - y|^{1/2}` on `U`. -/
@[expose] noncomputable def holderHalfSup (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (vecNorm (g x - g y) / vecNorm (x - y) ^ (1 / 2 : ℝ))

/-- `[g]_{C^{0,1/2}(U)}` of a field defined almost everywhere: the seminorm of its Hölder
representative, infinite if there is none (`05:302`). -/
@[expose] noncomputable def holderHalfSeminorm (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨅ (g' : Vec d → Vec d) (_ : g' =ᵐ[volume.restrict U] g), holderHalfSup U g'

theorem norm_le_vecNorm (v : Vec d) : ‖v‖ ≤ vecNorm v := by
  refine (pi_norm_le_iff_of_nonneg (vecNorm_nonneg v)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (vecNorm_nonneg v)
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, sq]
  exact Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem vecNormSq_le_card_mul_norm_sq (v : Vec d) : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i ↦ by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  calc vecNormSq v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ h i
    _ = d * ‖v‖ ^ 2 := by simp

private theorem vecNorm_le_card_mul_norm [NeZero d] (v : Vec d) : vecNorm v ≤ d * ‖v‖ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  refine (sq_le_sq₀ (vecNorm_nonneg v) (by positivity)).1 ?_
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  refine (vecNormSq_le_card_mul_norm_sq v).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd two_ne_zero) (sq_nonneg _)

/-- The Hölder seminorm increases with the set. -/
theorem holderHalfSeminorm_mono {U V : Set (Vec d)} (h : U ⊆ V) (g : Vec d → Vec d) :
    holderHalfSeminorm U g ≤ holderHalfSeminorm V g :=
  le_iInf₂ fun g' hg' ↦ iInf₂_le_of_le g' (ae_restrict_of_ae_restrict_of_subset h hg') <|
    iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ le_iSup₂_of_le x (h hx) (le_iSup₂_of_le y (h hy) le_rfl)

/-- **`(e.pre.holder)`** (`05:16-19`): for `t ∈ (0, 1/4]`,
`𝔥_t(g;Q) ≤ C(d) 3^{(1/2-t)l} [g]_{C^{0,1/2}(Q)}` on every rotated cube `Q` of scale `l`. -/
theorem fracSeminorm_le_holderHalfSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ (x : Vec d) (l : ℤ) (g : Vec d → Vec d),
        fracSeminorm t (rotCube R x l) g ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((1 / 2 - t) * (l : ℝ))) *
            holderHalfSeminorm (rotCube R x l) g := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hq : 0 < 1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  set A : ℝ := (3 : ℝ) ^ d * 2 ^ d / (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ))) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Real.sqrt (A * (2 * d)), by positivity, fun t ht R hR x l g ↦ ?_⟩
  set Q := rotCube R x l with hQ
  have hQm : MeasurableSet Q := (rotCube_isDomain hR x l).1.measurableSet
  have hQ0 : volume Q ≠ 0 :=
    ((rotCube_isDomain hR x l).1.measure_pos volume (rotCube_isDomain hR x l).2.2).ne'
  have hQt : volume Q ≠ ∞ := (rotCube_isDomain hR x l).2.1.measure_lt_top.ne
  set c : ℝ := Real.sqrt (A * (2 * d)) * (3 : ℝ) ^ ((1 / 2 - t) * (l : ℝ)) with hc
  have hc0 : 0 < c := mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos three_pos _)
  rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun g' hg' ↦ ?_
  by_cases htop : holderHalfSup Q g' = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
    exact le_top
  set M := (holderHalfSup Q g').toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  -- the seminorm is computed with the Hölder representative
  have hcongr : fracSeminorm t Q g = fracSeminorm t Q g' := by
    unfold fracSeminorm
    refine congrArg (fun I ↦ ((volume Q)⁻¹ * I) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
    filter_upwards [hg'] with y hy
    refine lintegral_congr_ae ?_
    filter_upwards [hg'] with z hz
    rw [hy, hz]
  set β : ℝ := d + 2 * t - 1 with hβ
  have hβ0 : 0 < β := by linarith only [hd, ht.1, hβ]
  have hβd : β < d := by linarith only [ht.2, hβ]
  set r : ℝ := 2 * d * (3 : ℝ) ^ l with hr
  have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hr0 : 0 < r := by positivity
  have hball : ∀ y ∈ Q, Q ⊆ Metric.ball y r := by
    rintro y ⟨y', hy', rfl⟩ z ⟨z', hz', rfl⟩
    obtain ⟨y0, hy0, rfl⟩ := hy'
    obtain ⟨z0, hz0, rfl⟩ := hz'
    rw [mem_openCubeSet_originCube_iff] at hy0 hz0
    have hsup : ‖z0 - y0‖ ≤ (3 : ℝ) ^ l := (pi_norm_le_iff_of_nonneg h3l.le).2 fun i ↦ by
      have hy := hy0 i
      have hz := hz0 i
      rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
      constructor <;> linarith only [hy.1, hy.2, hz.1, hz.2]
    have hsub : matVecMul R (x +ᵥ z0) - matVecMul R (x +ᵥ y0) = matVecMul R (z0 - y0) := by
      change R.mulVec (x + z0) - R.mulVec (x + y0) = R.mulVec (z0 - y0)
      rw [← Matrix.mulVec_sub, add_sub_add_left_eq_sub]
    rw [Metric.mem_ball, dist_eq_norm, hsub]
    calc ‖matVecMul R (z0 - y0)‖
        ≤ vecNorm (z0 - y0) :=
          (norm_le_vecNorm _).trans_eq (vecNorm_matVecMul_orthogonal hR _)
      _ ≤ d * ‖z0 - y0‖ := vecNorm_le_card_mul_norm _
      _ ≤ d * (3 : ℝ) ^ l := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ < r := by rw [hr]; nlinarith only [mul_pos (lt_of_lt_of_le one_pos hd) h3l]
  have hpt : ∀ y ∈ Q, ∀ z ∈ Q, ENNReal.ofReal (vecNormSq (g' y - g' z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t)) ≤
      ENNReal.ofReal (M ^ 2) * ‖y - z‖ₑ ^ (-β) := by
    intro y hy z hz
    rcases eq_or_ne y z with rfl | hyz
    · simp [vecNormSq, vecDot]
    have hsup : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    have hpos : 0 < vecNorm (y - z) := hsup.trans_le (norm_le_vecNorm _)
    have h : ENNReal.ofReal (vecNorm (g' y - g' z) / vecNorm (y - z) ^ (1 / 2 : ℝ)) ≤
        holderHalfSup Q g' :=
      le_iSup₂_of_le y hy (le_iSup₂_of_le z hz le_rfl)
    rw [← ENNReal.ofReal_toReal htop, ← hM, ENNReal.ofReal_le_ofReal_iff hM0,
      div_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at h
    have hsq : vecNormSq (g' y - g' z) ≤ M ^ 2 * vecNorm (y - z) := by
      rw [← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
      refine (pow_le_pow_left₀ (vecNorm_nonneg _) h 2).trans_eq ?_
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hpos.le]
    calc ENNReal.ofReal (vecNormSq (g' y - g' z)) *
          ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t))
        ≤ ENNReal.ofReal (M ^ 2 * vecNorm (y - z)) *
          ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsq) le_rfl
      _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (vecNorm (y - z)) ^ (-β) := by
          rw [ENNReal.ofReal_mul (sq_nonneg M), mul_assoc]
          refine congrArg _ ?_
          conv_lhs => arg 1; rw [← ENNReal.rpow_one (ENNReal.ofReal (vecNorm (y - z)))]
          rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
          congr 1
          rw [hβ]
          ring
      _ ≤ ENNReal.ofReal (M ^ 2) * ‖y - z‖ₑ ^ (-β) := by
          refine mul_le_mul' le_rfl ?_
          rw [← ofReal_norm, ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (norm_le_vecNorm _)) hβ0.le)
  set K : ℝ := Algsuperdiff.Section4.Provider.Regularity.radialKernelConst d β *
    (r ^ d * r ^ (-β)) with hK
  have hint : ∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (vecNormSq (g' y - g' z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t)) ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal K * volume Q := by
    refine (setLIntegral_mono' hQm fun y hy ↦ ?_).trans_eq (setLIntegral_const _ _)
    refine (setLIntegral_mono' hQm fun z hz ↦ hpt y hy z hz).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl
      (Algsuperdiff.Section4.Provider.Regularity.lintegral_enorm_sub_rpow_neg_le_of_subset_ball
        (hball y hy) hr0 hβ0 hβd)
  -- uniformity in `t` of the radial constant
  have hKle : K ≤ A * (2 * d) * ((3 : ℝ) ^ ((1 / 2 - t) * (l : ℝ))) ^ 2 := by
    have hconst : Algsuperdiff.Section4.Provider.Regularity.radialKernelConst d β ≤ A := by
      unfold Algsuperdiff.Section4.Provider.Regularity.radialKernelConst
        Algsuperdiff.Section4.Provider.Regularity.annulusRatio
      have hratio : (3 : ℝ) ^ β / (3 : ℝ) ^ d ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast 3 d, ← Real.rpow_sub three_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht.2, hβ])
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) hq
        (by linarith only [hratio])
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
        ← Real.rpow_natCast 3 d]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβd.le
    have hrpow : r ^ d * r ^ (-β) ≤ (2 * d) * ((3 : ℝ) ^ ((1 / 2 - t) * (l : ℝ))) ^ 2 := by
      have he : (d : ℝ) + -β = 1 - 2 * t := by rw [hβ]; ring
      rw [← Real.rpow_natCast r d, ← Real.rpow_add hr0, he, hr,
        Real.mul_rpow (by positivity) h3l.le]
      refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
      · exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hd])
          (by linarith only [ht.1])).trans_eq (Real.rpow_one _)
      · rw [← Real.rpow_intCast 3 l, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        push_cast
        ring
    refine (mul_le_mul hconst hrpow (by positivity) hA0.le).trans_eq ?_
    ring
  have hMsup : holderHalfSup Q g' = ENNReal.ofReal M := (ENNReal.ofReal_toReal htop).symm
  have hfin : (volume Q)⁻¹ * (∫⁻ y in Q, ∫⁻ z in Q, ENNReal.ofReal (vecNormSq (g' y - g' z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t))) ≤
      ENNReal.ofReal ((c * M) ^ 2) := by
    refine (mul_le_mul' le_rfl hint).trans ?_
    rw [mul_comm _ (volume Q), ← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul,
      ← ENNReal.ofReal_mul (sq_nonneg M)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow c M, mul_comm (c ^ 2), hc, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hKle (sq_nonneg M)
  rw [hcongr, hMsup, ← ENNReal.ofReal_mul hc0.le, fracSeminorm]
  refine (ENNReal.rpow_le_rpow hfin (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (mul_nonneg hc0.le hM0)]

end AnomalousScaling
