module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.TailFreezing

/-! # A polynomial and logarithmic envelope for the Agmon tail

The local upper bound is at most logarithmic in a common scale. The
dimensionless freezing radius is bounded below by an inverse power of that
scale and above by half the dimensionless source-free radius.

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/LocalizedTailEnvelope.lean`,
`Algsuperdiff/Section5/Field/LocalizedTailProfile.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Decay

noncomputable section

/-- Polynomial exponent in the algebraic prefactor of the tail. -/
@[expose] def viscousAgmonDegree (d N : ℕ) : ℕ := (N + 1) * d + 2

/-- A positive coefficient bounding the three terms of the Agmon prefactor. -/
@[expose] def viscousAgmonAmplitude (d : ℕ) [NeZero d] (nu K F : ℝ) : ℝ :=
  1 + (agmonTailL2Coefficient d nu K + agmonTailGradientCoefficient d nu K (1 / 2)) /
    F ^ d + 4 * agmonTailForcingCoefficient d (1 / 2) / nu

theorem viscousAgmonAmplitude_pos (d : ℕ) [NeZero d] {nu K F : ℝ}
    (hnu : 0 < nu) (hK : 0 < K) (hF : 0 < F) :
    0 < viscousAgmonAmplitude d nu K F := by
  have hL2 := agmonTailL2Coefficient_nonneg d (lam := nu) hK.le
  have hg := agmonTailGradientCoefficient_nonneg d (alpha := (1 / 2 : ℝ)) hnu hK.le
  have hf := agmonTailForcingCoefficient_nonneg d (1 / 2)
  unfold viscousAgmonAmplitude
  positivity

private theorem l2Coefficient_mul (d : ℕ) (nu K w : ℝ) :
    agmonTailL2Coefficient d nu (K * w) = agmonTailL2Coefficient d nu K * w := by
  unfold agmonTailL2Coefficient
  ring

private theorem gradientCoefficient_mul (d : ℕ) [NeZero d] (nu K w : ℝ) :
    agmonTailGradientCoefficient d nu (K * w) (1 / 2) =
      agmonTailGradientCoefficient d nu K (1 / 2) * w := by
  unfold agmonTailGradientCoefficient
  ring

private theorem rate_div_le (d : ℕ) {nu K L W : ℝ} (hnu : 0 < nu)
    (hL : 0 < L) (hLW : L ≤ K * W) :
    agmonTailRate d nu K (1 / 2) / W ≤ agmonTailRate d nu L (1 / 2) := by
  have hrecip := one_div_le_one_div_of_le hL hLW
  let a : ℝ := 3 * Real.sqrt nu / (16 * Real.sqrt 2) *
    ((1 / 2 : ℝ) / (1 / 2 + (d : ℝ) / 2))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  calc
    _ = a * (1 / (K * W)) := by
      unfold agmonTailRate a
      ring
    _ ≤ a * (1 / L) := mul_le_mul_of_nonneg_left hrecip ha
    _ = _ := by unfold a agmonTailRate; ring

private theorem ratio_rpow_le (d N : ℕ) {Z F S T e : ℝ}
    (hZ : 1 ≤ Z) (hF : 0 < F) (hF1 : F ≤ 1) (hS : 0 ≤ S) (hSZ : S ≤ Z)
    (hT : F / Z ^ N ≤ T) (he : 0 ≤ e) (hed : e ≤ d) :
    (S / (2 * T)) ^ e ≤ Z ^ ((N + 1) * d) / F ^ d := by
  have hZ0 := zero_lt_one.trans_le hZ
  have hZN := pow_pos hZ0 N
  have hZ1 := one_le_pow₀ hZ (n := N + 1)
  have hFZ : 0 < F / Z ^ N := div_pos hF hZN
  have hT0 := hFZ.trans_le hT
  have hratio : S / (2 * T) ≤ Z ^ (N + 1) / F := by
    calc
      _ ≤ Z / (F / Z ^ N) :=
        div_le_div₀ (zero_le_one.trans hZ) hSZ hFZ (by linarith only [hT, hT0])
      _ = _ := by rw [div_div_eq_mul_div, pow_succ, mul_comm Z]
  have hbase : 1 ≤ Z ^ (N + 1) / F := (le_div_iff₀ hF).2 (by simpa using hF1.trans hZ1)
  calc
    _ ≤ (Z ^ (N + 1) / F) ^ e := Real.rpow_le_rpow (by positivity) hratio he
    _ ≤ (Z ^ (N + 1) / F) ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hed
    _ = _ := by rw [Real.rpow_natCast, div_pow, pow_mul]

/-- Deterministic envelope for the two-scale Agmon bound at solution Hölder
exponent one half. -/
theorem viscousAgmonTail_le_envelope (d N : ℕ) [NeZero d] (hd : 2 ≤ d)
    {nu K F L Z S T : ℝ} (hnu : 0 < nu) (hK : 0 < K) (hF : 0 < F) (hF1 : F ≤ 1)
    (hL : 0 < L) (hS : 1 ≤ S) (hSZ : S ≤ Z) (hT : F / Z ^ N ≤ T)
    (hTS : T ≤ S / 2) (hLW : L ≤ K * (1 + Real.log Z)) :
    agmonTailFunctionFrozen d nu L nu (1 / 2) S T ≤
      viscousAgmonAmplitude d nu K F * Z ^ viscousAgmonDegree d N *
        Real.exp (-(agmonTailRate d nu K (1 / 2) * S / (1 + Real.log Z))) := by
  let m := (N + 1) * d
  let W := 1 + Real.log Z
  let P := agmonTailL2Coefficient d nu K
  let G := agmonTailGradientCoefficient d nu K (1 / 2)
  let H := 4 * agmonTailForcingCoefficient d (1 / 2) / nu
  have hS0 := zero_lt_one.trans_le hS
  have hZ := hS.trans hSZ
  have hZ0 := zero_lt_one.trans_le hZ
  have hT0 := (div_pos hF (pow_pos hZ0 N)).trans_le hT
  have hW : 0 < W := by dsimp only [W]; linarith only [Real.log_nonneg hZ]
  have hWZ : W ≤ Z := by dsimp only [W]; linarith only [Real.log_le_sub_one_of_pos hZ0]
  have hP : 0 ≤ P := agmonTailL2Coefficient_nonneg d hK.le
  have hG : 0 ≤ G := agmonTailGradientCoefficient_nonneg d hnu hK.le
  have hH : 0 ≤ H := div_nonneg
    (mul_nonneg (by norm_num) (agmonTailForcingCoefficient_nonneg d _)) hnu.le
  have hLZ : L ≤ K * Z := hLW.trans (mul_le_mul_of_nonneg_left hWZ hK.le)
  have hPL : agmonTailL2Coefficient d nu L ≤ P * Z := by
    calc
      _ = agmonTailL2Coefficient d nu 1 * L := by
        simpa only [one_mul] using l2Coefficient_mul d nu 1 L
      _ ≤ agmonTailL2Coefficient d nu 1 * (K * Z) :=
        mul_le_mul_of_nonneg_left hLZ (agmonTailL2Coefficient_nonneg d (by norm_num))
      _ = P * Z := by rw [← l2Coefficient_mul, ← l2Coefficient_mul, one_mul]
  have hGL : agmonTailGradientCoefficient d nu L (1 / 2) ≤ G * Z := by
    calc
      _ = agmonTailGradientCoefficient d nu 1 (1 / 2) * L := by
        simpa only [one_mul] using gradientCoefficient_mul d nu 1 L
      _ ≤ agmonTailGradientCoefficient d nu 1 (1 / 2) * (K * Z) :=
        mul_le_mul_of_nonneg_left hLZ (agmonTailGradientCoefficient_nonneg d hnu (by norm_num))
      _ = G * Z := by rw [← gradientCoefficient_mul, ← gradientCoefficient_mul, one_mul]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hR1 := ratio_rpow_le d N hZ hF hF1 hS0.le hSZ hT
    (show 0 ≤ (d : ℝ) / 2 by positivity) (show (d : ℝ) / 2 ≤ d by linarith only [hd'])
  have hR2 := ratio_rpow_le d N hZ hF hF1 hS0.le hSZ hT
    (show 0 ≤ (d : ℝ) / 2 - 1 by linarith only [hd'])
    (show (d : ℝ) / 2 - 1 ≤ d by linarith only [hd'])
  have hT2 : T ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hT0.le
    (show T ≤ Z by linarith only [hTS, hS, hSZ]) 2
  have hPL' : agmonTailL2Coefficient d nu L / S ≤ P * Z :=
    (div_le_self (agmonTailL2Coefficient_nonneg d hL.le) hS).trans hPL
  have hbracket :
      agmonTailL2Coefficient d nu L / S * (S / (2 * T)) ^ ((d : ℝ) / 2) +
        agmonTailGradientCoefficient d nu L (1 / 2) * (S / (2 * T)) ^ ((d : ℝ) / 2 - 1) +
        4 * agmonTailForcingCoefficient d (1 / 2) * T ^ 2 / nu ≤
      viscousAgmonAmplitude d nu K F * Z ^ viscousAgmonDegree d N := by
    have hfirst := mul_le_mul hPL' hR1 (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hsecond := mul_le_mul hGL hR2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hthird := mul_le_mul_of_nonneg_left hT2 hH
    have hp1 : Z ^ (m + 1) ≤ Z ^ (m + 2) := pow_le_pow_right₀ hZ (by omega)
    have hp2 : Z ^ 2 ≤ Z ^ (m + 2) := pow_le_pow_right₀ hZ (by omega)
    have hcoeff : 0 ≤ (P + G) / F ^ d := by positivity
    calc
      _ ≤ P * Z * (Z ^ m / F ^ d) + G * Z * (Z ^ m / F ^ d) + H * Z ^ 2 := by
        rw [show 4 * agmonTailForcingCoefficient d (1 / 2) * T ^ 2 / nu = H * T ^ 2 by
          dsimp only [H]; ring]
        exact add_le_add (add_le_add hfirst hsecond) hthird
      _ = (P + G) / F ^ d * Z ^ (m + 1) + H * Z ^ 2 := by rw [pow_succ]; ring
      _ ≤ (P + G) / F ^ d * Z ^ (m + 2) + H * Z ^ (m + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 hcoeff) (mul_le_mul_of_nonneg_left hp2 hH)
      _ ≤ _ := by
        change _ ≤ (1 + (P + G) / F ^ d + H) * Z ^ (m + 2)
        rw [add_mul, add_mul, one_mul]
        linarith only [pow_nonneg hZ0.le (m + 2)]
  have hexp : Real.exp (-(agmonTailRate d nu L (1 / 2) * S)) ≤
      Real.exp (-(agmonTailRate d nu K (1 / 2) * S / W)) := by
    apply Real.exp_le_exp.mpr
    rw [mul_div_right_comm]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (rate_div_le d hnu hL hLW) hS0.le)
  unfold agmonTailFunctionFrozen
  rw [abs_of_pos hS0, abs_of_pos hT0]
  exact mul_le_mul hbracket hexp (Real.exp_pos _).le
    (mul_nonneg (viscousAgmonAmplitude_pos d hnu hK hF).le (pow_nonneg hZ0.le _))

end

end SpontaneousStochasticity.Viscous
