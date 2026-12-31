module

public import AnomalousScaling.FirstOrder.Defs.Cells
import all AnomalousScaling.LocalStability.Far.Forcing
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.TwoLevel.ChainB.Gagliardo
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.Model.Core.Facts

/-!
# Fractional estimate for the intermediate-band drift

AZ 13:401–403 uses the product increment inequality at the §13 fractional
order on a cube. The scalar argument already has its cube mean subtracted.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg normalizedL2On_sq
  normalizedL2On_le_of_sq_le)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The product increment bound at the fractional order (s) of AZ 13:403.
This squared form keeps the size and variation estimates on the drift separate. -/
theorem exists_band_fracSeminorm_smul_sq_le (d : ℕ) [NeZero d] {s : ℝ} (hs : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (t : ℤ) (u : Vec d → ℝ) (f : Vec d → Vec d)
      (A B : ℝ), Measurable u →
      (∀ y ∈ cube z t, vecNormSq (f y) ≤ A ^ 2) →
      (∀ x ∈ cube z t, ∀ y ∈ cube z t, vecNormSq (f x - f y) ≤ B ^ 2 * vecNormSq (x - y)) →
      fracSeminorm s (cube z t) (fun x ↦ u x • f x) ^ 2 ≤
        ENNReal.ofReal (2 * A ^ 2) *
          fracSeminorm s (cube z t) (fun x ↦ Pi.single (0 : Fin d) (u x)) ^ 2 +
        ENNReal.ofReal (C * B ^ 2 * (3 : ℝ) ^ ((2 - 2 * s) * t)) *
          (volume (cube z t))⁻¹ * ∫⁻ x in cube z t, ENNReal.ofReal (u x ^ 2) := by
  obtain ⟨K, hK, hnear⟩ := foShell_lintegral_near d hs
  refine ⟨2 * K, by positivity, ?_⟩
  intro z t u f A B hum hA hB
  let V := cube z t
  have hm : MeasurableSet V := (cube_isDomain z t).1.measurableSet
  let k (x y : Vec d) := ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))
  let I (x y : Vec d) := ENNReal.ofReal ((u x - u y) ^ 2) * k x y
  let J (x y : Vec d) := ENNReal.ofReal (vecNormSq (x - y)) * k x y
  have hsq := (TwoLevel.chain_continuous_vecNormSq (d := d)).comp (continuous_fst.sub continuous_snd)
  have hk : Measurable (fun p : Vec d × Vec d ↦ k p.1 p.2) := by
    have hv (w : Vec d) : vecNorm w = Real.sqrt (vecNormSq w) := by
      rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Homogenization.Book.Ch02.vecNorm_nonneg _)]
    simp only [k, hv]
    exact hsq.sqrt.measurable.ennreal_ofReal.pow_const _
  have hI : Measurable (fun p : Vec d × Vec d ↦ I p.1 p.2) :=
    (((hum.comp measurable_fst).sub (hum.comp measurable_snd)).pow_const _).ennreal_ofReal.mul hk
  have hJ : Measurable (fun p : Vec d × Vec d ↦ J p.1 p.2) := hsq.measurable.ennreal_ofReal.mul hk
  have hden (x y : Vec d) :
      vecNormSq (Pi.single (0 : Fin d) (u x) - Pi.single (0 : Fin d) (u y)) = (u x - u y) ^ 2 := by
    rw [← Pi.single_sub]
    simp [vecNormSq, vecDot, Pi.single_apply, pow_two]
  have hint (x : Vec d) (hx : x ∈ V) :
      (∫⁻ y in V, J x y) ≤ ENNReal.ofReal (K * (3 : ℝ) ^ ((2 - 2 * s) * t)) := by
    simpa only [J, k, ← vecNorm_sq_eq_vecNormSq] using hnear z t V hm (Set.Subset.rfl) x hx
  set a := ENNReal.ofReal (2 * A ^ 2) with ha
  set b := ENNReal.ofReal (2 * B ^ 2) with hb
  set R := ENNReal.ofReal (K * (3 : ℝ) ^ ((2 - 2 * s) * t)) with hR
  let c (x : Vec d) := b * ENNReal.ofReal (u x ^ 2)
  have hc : Measurable c := measurable_const.mul (hum.pow_const 2).ennreal_ofReal
  have hpt (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∈ V) :
      ENNReal.ofReal (vecNormSq (u x • f x - u y • f y)) * k x y ≤ a * I x y + c x * J x y := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (AnomalousScaling.LocalStability.far_vecNormSq_smul_sub_le (u := u) (hA y hy) (hB x hx y hy))) _).trans_eq ?_
    simp only [ha, hb, I, J, c]
    rw [← mul_assoc (ENNReal.ofReal (2 * B ^ 2) * ENNReal.ofReal (u x ^ 2)),
      ← mul_assoc (ENNReal.ofReal (2 * A ^ 2)), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2 * u x ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A ^ 2), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (vecNormSq_nonneg _))]
    congr 2
    ring
  have htotal := AnomalousScaling.LocalStability.far_integrate_product hm hI hJ hc hpt hint
  have hnorm (g : Vec d → Vec d) :
      fracSeminorm s V g ^ 2 =
        (volume V)⁻¹ * ∫⁻ x in V, ∫⁻ y in V, ENNReal.ofReal (vecNormSq (g x - g y)) * k x y := by
    unfold fracSeminorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [k]
  change fracSeminorm s V _ ^ 2 ≤ _
  rw [hnorm, hnorm]
  simp only [hden]
  change (volume V)⁻¹ * _ ≤ a * ((volume V)⁻¹ * ∫⁻ x in V, ∫⁻ y in V, I x y) + _
  refine (mul_le_mul_right htotal _).trans_eq ?_
  simp only [c]
  rw [lintegral_const_mul b (hum.pow_const 2).ennreal_ofReal, mul_add,
    mul_left_comm (volume V)⁻¹ a]
  congr 1
  rw [← mul_assoc R b, mul_comm R b, hb, hR, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2)]
  have heq : 2 * B ^ 2 * (K * (3 : ℝ) ^ ((2 - 2 * s) * t)) =
      2 * K * B ^ 2 * (3 : ℝ) ^ ((2 - 2 * s) * t) := by ring
  rw [heq]
  change _ = _ * (volume V)⁻¹ * _
  ac_rfl

/-- The first inequality of AZ 13:403, with the size and variation of the band drift
given at the scale `L` as in 13:401. -/
theorem exists_band_drift_forcing_le (d : ℕ) [NeZero d] {s : ℝ} (hs : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (t L : ℤ), t ≤ L →
      ∀ (σ A : ℝ), 0 < σ → 0 ≤ A → ∀ (u : Vec d → ℝ) (f : Vec d → Vec d),
      Measurable u → Continuous f → MemLp u 2 (volume.restrict (cube z t)) →
      foOsc s z t u ≠ ∞ →
      (∀ y ∈ cube z t, vecNorm (f y) ≤ A * (3 : ℝ) ^ (-L)) →
      (∀ x ∈ cube z t, ∀ y ∈ cube z t,
        vecNorm (f x - f y) ≤ A * (3 : ℝ) ^ (-(2 * L)) * vecNorm (x - y)) →
      let D := fun y ↦ (u y - volumeAverage (cube z t) u) • f y
      MemVectorL2 (cube z t) D ∧ fracSeminorm s (cube z t) D ≠ ∞ ∧
        foNegForcing σ z t D + foForcing σ s z t D ≤
          C * σ⁻¹ * A * (3 : ℝ) ^ (t - L) * (foOsc s z t u).toReal := by
  obtain ⟨K, hK, H⟩ := exists_band_fracSeminorm_smul_sq_le d hs
  refine ⟨2 + Real.sqrt 2 + Real.sqrt K, by positivity, ?_⟩
  intro z t L ht σ A hσ hA u f hum hf hu hfin hsize hlip D
  let V := cube z t
  let w : Vec d → ℝ := fun y ↦ u y - volumeAverage V u
  let N := normalizedL2On V w
  let A₁ := A * (3 : ℝ) ^ (-L)
  let A₂ := A * (3 : ℝ) ^ (-(2 * L))
  let F := fracSeminorm s V (fun y ↦ Pi.single (0 : Fin d) (u y))
  have hV := (cube_isDomain z t).1.measurableSet
  have hV0 := (volume_cube_pos z t).ne'
  have hVf := (volume_cube_lt_top z t).ne
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVf
  have hw : MemLp w 2 (volume.restrict V) := hu.sub (memLp_const _)
  have hwm : Measurable w := hum.sub_const _
  have hN : 0 ≤ N := normalizedL2On_nonneg _ _
  have hA₁ : 0 ≤ A₁ := mul_nonneg hA (by positivity)
  have hFm : F ≠ ∞ := by
    intro h
    apply hfin
    simp [foOsc, F, V, h, Real.rpow_pos_of_pos three_pos]
  have hD : MemVectorL2 V D := by
    refine MemLp.of_eval fun i ↦ ?_
    have hfi : MemLp (fun y ↦ f y i) ⊤ (volume.restrict V) :=
      MemLp.of_bound ((continuous_apply i).comp hf).aestronglyMeasurable A₁
        ((ae_restrict_mem hV).mono fun y hy ↦
          ((norm_le_pi_norm (f y) i).trans
            (Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _)).trans (hsize y hy))
    exact hw.fun_mul (r := 2) hfi
  refine ⟨hD, ?_⟩
  have hNL : normalizedL2On V (fun y ↦ vecNorm (D y)) ≤ A₁ * N := by
    apply normalizedL2On_le_of_sq_le (mul_nonneg hA₁ hN)
    rw [mul_pow, normalizedL2On_sq, volumeAverage, volumeAverage, mul_left_comm (A₁ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 ENNReal.toReal_nonneg)
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hw.integrable_sq.const_mul _) ?_
    · simpa only [vecNorm_sq_eq_vecNormSq] using TwoLevel.chain_integrable_vecNormSq hD
    filter_upwards [ae_restrict_mem hV] with y hy
    change vecNorm (w y • f y) ^ 2 ≤ A₁ ^ 2 * w y ^ 2
    rw [TwoLevel.chain_vecNorm_smul, mul_pow, sq_abs, mul_comm (A₁ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg _) (hsize y hy) _) (sq_nonneg _)
  have hFopen : fracSeminorm s V (fun y ↦ Pi.single (0 : Fin d) (w y)) = F := by
    simp only [fracSeminorm, F, ← Pi.single_sub, w, sub_sub_sub_cancel_right]
  have hI : (volume V)⁻¹ * ∫⁻ y in V, ENNReal.ofReal (w y ^ 2) = ENNReal.ofReal (N ^ 2) := by
    rw [normalizedL2On_sq, volumeAverage, ← ENNReal.toReal_inv,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hV0),
      ofReal_integral_eq_lintegral_ofReal hw.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  have hsquare := H z t w f A₁ A₂ hwm (fun y hy ↦
    (vecNorm_sq_eq_vecNormSq _).symm.trans_le (pow_le_pow_left₀ (vecNorm_nonneg _) (hsize y hy) 2))
    (fun x hx y hy ↦ by
      rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← mul_pow]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (hlip x hx y hy) 2)
  rw [hFopen, mul_assoc, hI] at hsquare
  have hDf : fracSeminorm s V D ≠ ∞ := by
    intro h
    have h' := hsquare
    change fracSeminorm s V D ^ 2 ≤ _ at h'
    rw [h, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at h'
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hFm),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) (top_le_iff.1 h')
  refine ⟨hDf, ?_⟩
  have hW : (fracSeminorm s V D).toReal ≤
      Real.sqrt 2 * A₁ * F.toReal +
        Real.sqrt K * A₂ * (3 : ℝ) ^ ((1 - s) * t) * N := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    have h' : (fracSeminorm s V D).toReal ^ 2 ≤
        2 * A₁ ^ 2 * F.toReal ^ 2 + K * A₂ ^ 2 * (3 : ℝ) ^ ((2 - 2 * s) * t) * N ^ 2 := by
      simpa only [ENNReal.toReal_pow, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hFm))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ 2 * A₁ ^ 2 by positivity),
        ENNReal.toReal_ofReal (show 0 ≤ K * A₂ ^ 2 * (3 : ℝ) ^ ((2 - 2 * s) * t) by positivity),
        ENNReal.toReal_ofReal (sq_nonneg N)] using (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hFm),
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hsquare)
    refine h'.trans ?_
    have hpow : ((3 : ℝ) ^ ((1 - s) * t)) ^ 2 = (3 : ℝ) ^ ((2 - 2 * s) * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three]
      congr 1
      push_cast
      ring
    rw [← hpow, add_sq]
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hK.le]
    nlinarith only [show 0 ≤ Real.sqrt 2 * A₁ * F.toReal *
      (Real.sqrt K * A₂ * (3 : ℝ) ^ ((1 - s) * t) * N) by positivity]
  have hsize₁ : A₁ * N = A * (3 : ℝ) ^ (t - L) * cubeOscillation V t u := by
    have hpow : (3 : ℝ) ^ (t - L) * (3 : ℝ) ^ (-t) = (3 : ℝ) ^ (-L) := by
      rw [← zpow_add₀ (three_ne_zero' ℝ)]
      congr 1
      omega
    change A * 3 ^ (-L) * N = A * 3 ^ (t - L) * (3 ^ (-t) * N)
    symm
    rw [mul_assoc A, ← mul_assoc (3 ^ (t - L)), hpow, ← mul_assoc]
  have hsize₂ : A₂ * (3 : ℝ) ^ t ≤ A₁ := by
    dsimp only [A₁, A₂]
    rw [mul_assoc, ← zpow_add₀ (three_ne_zero' ℝ)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hA
  have hscale : (3 : ℝ) ^ (s * (t : ℝ)) * (3 : ℝ) ^ ((1 - s) * (t : ℝ)) = 3 ^ t := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
    congr 1
    ring
  have hff : foForcing σ s z t D ≤ σ⁻¹ * (Real.sqrt 2 * (A₁ * (3 : ℝ) ^ (s * t) * F.toReal) +
      Real.sqrt K * (A₁ * N)) := by
    unfold foForcing
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hσ.le)
    refine (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg zero_le_three _)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq (by ring)) ?_
    calc
      _ = Real.sqrt K * (A₂ * ((3 : ℝ) ^ (s * t) * (3 : ℝ) ^ ((1 - s) * t)) * N) := by ring
      _ ≤ _ := by
        rw [hscale]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize₂ hN) (Real.sqrt_nonneg _)
  have hq := (foNegForcing_le hσ z t hD).trans
    (mul_le_mul_of_nonneg_left hNL (by positivity : 0 ≤ 2 * σ⁻¹))
  have hsize₃ : A₁ * (3 : ℝ) ^ (s * t) = A * (3 : ℝ) ^ (t - L) * (3 : ℝ) ^ ((s - 1) * t) := by
    dsimp only [A₁]
    rw [mul_assoc, mul_assoc, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    congr 2
    push_cast
    ring
  have hosc : (foOsc s z t u).toReal =
      cubeOscillation V t u + (3 : ℝ) ^ ((s - 1) * t) * F.toReal := by
    rw [foOsc, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFm),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ) ^ ((s - 1) * (t : ℝ))),
      ENNReal.toReal_ofReal (by unfold cubeOscillation; positivity)]
  rw [hosc]
  apply (add_le_add hq hff).trans
  rw [hsize₁, hsize₃]
  have hp : 0 ≤ σ⁻¹ * A * (3 : ℝ) ^ (t - L) := by positivity
  have hO : 0 ≤ cubeOscillation V t u := by unfold cubeOscillation; positivity
  nlinarith only [mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hp hO),
    mul_nonneg (Real.sqrt_nonneg K) (mul_nonneg hp (show 0 ≤ (3 : ℝ) ^ ((s - 1) * t) * F.toReal by positivity)),
    mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (mul_nonneg hp (show 0 ≤ (3 : ℝ) ^ ((s - 1) * t) * F.toReal by positivity))]

end AnomalousScaling.FirstOrder
