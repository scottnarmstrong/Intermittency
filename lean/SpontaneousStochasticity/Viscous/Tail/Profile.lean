module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Algsuperdiff.Section5.Field.Exhaustion

/-! # Uniform scalar decay at the amplified exhaustion radius

The two branches of the amplification bound the logarithm of the combined
spatial and resolvent scales. A cubic cutoff then makes the Agmon exponent
dominate both the polynomial prefactor and a cube-root decay.

Adapted from the Superdiffusion library:
`Algsuperdiff/Section5/Field/UniformExhaustionProfile.lean`,
`Algsuperdiff/Section5/Field/ExhaustionTailInput.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization
open Algsuperdiff.Section5.Field (streamExhaustionAmp streamExhaustionAmp_pos streamExhaustionRho)

noncomputable section

/-- The dimensionless radius below which the mass estimate is used. -/
@[expose] def viscousTailCutoff (B lam : ℝ) : ℝ :=
  (B * (1 + Real.log (max lam 1))) ^ 3

/-- The piecewise resolvent profile with unit stretched-exponential rate. -/
@[expose] def viscousTailProfile (B C lam s : ℝ) : ℝ :=
  if s ≤ viscousTailCutoff B lam then 1 else C * Real.exp (-(max s 0) ^ (1 / 3 : ℝ))

theorem viscousTailProfile_nonneg {B C : ℝ} (hC : 0 ≤ C) (lam s : ℝ) :
    0 ≤ viscousTailProfile B C lam s := by
  unfold viscousTailProfile
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg hC (Real.exp_pos _).le

theorem viscousTailCutoff_nonneg {B : ℝ} (hB : 0 ≤ B) (lam : ℝ) :
    0 ≤ viscousTailCutoff B lam :=
  pow_nonneg (mul_nonneg hB (by linarith only [Real.log_nonneg (le_max_right lam 1)])) _

theorem one_le_viscousTailCutoff {B : ℝ} (hB : 1 ≤ B) (lam : ℝ) :
    1 ≤ viscousTailCutoff B lam := by
  have hw : 1 ≤ 1 + Real.log (max lam 1) :=
    le_add_of_nonneg_right (Real.log_nonneg (le_max_right lam 1))
  simpa only [viscousTailCutoff, one_pow] using
    pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le hB hw) 3

/-- A cutoff scale sufficient to absorb a polynomial of degree `p` at rate `k`. -/
@[expose] def viscousTailScale (p : ℕ) (k : ℝ) : ℝ :=
  max 1 (12 * (12 * p + 1) / k)

private theorem cube_root_cube {s : ℝ} (hs : 0 ≤ s) :
    (s ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = s := by
  rw [← Real.rpow_mul_natCast hs]
  norm_num

theorem viscousTail_amp_ge {d : ℕ} (x : Vec d) (r : ℝ) :
    r ≤ streamExhaustionAmp x r := by
  unfold streamExhaustionAmp
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private theorem scale_log_le {d : ℕ} (x : Vec d) {lam r B : ℝ}
    (hlam : 1 ≤ lam) (hr : 0 < r) (hB : 1 ≤ B)
    (hcut : viscousTailCutoff B lam < Real.sqrt lam * r) :
    1 + Real.log (1 + ‖x‖ + Real.sqrt lam * streamExhaustionAmp x r) ≤
      12 * (Real.sqrt lam * streamExhaustionAmp x r) ^ (1 / 3 : ℝ) := by
  let q : ℝ := 1 + ‖x‖
  let s := Real.sqrt lam * r
  let S := Real.sqrt lam * streamExhaustionAmp x r
  let t := S ^ (1 / 3 : ℝ)
  have hlamsqrt : 1 ≤ Real.sqrt lam := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlam
  have hq : 1 ≤ q := le_add_of_nonneg_right (norm_nonneg x)
  have hSge : s ≤ S := mul_le_mul_of_nonneg_left (viscousTail_amp_ge x r) (Real.sqrt_nonneg _)
  have hs : 1 ≤ s := (one_le_viscousTailCutoff hB lam).trans hcut.le
  have hS : 1 ≤ S := hs.trans hSge
  have hS0 := zero_le_one.trans hS
  have ht : 1 ≤ t := Real.one_le_rpow hS (by norm_num)
  have htcube : t ^ 3 = S := cube_root_cube hS0
  have hweight : 1 ≤ 1 + Real.log lam := le_add_of_nonneg_right (Real.log_nonneg hlam)
  have hBt : B * (1 + Real.log lam) ≤ t := by
    apply le_of_not_gt
    intro hlt
    have hc := pow_lt_pow_left₀ hlt (zero_le_one.trans ht) (by decide : (3 : ℕ) ≠ 0)
    rw [htcube] at hc
    exact (not_lt_of_ge ((show (B * (1 + Real.log lam)) ^ 3 ≤ S from
      (by simpa only [viscousTailCutoff, max_eq_left hlam] using hcut.le.trans hSge)))) hc
  have hloglam : Real.log lam ≤ t := by
    have hw := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hweight)
    rw [one_mul] at hw
    linarith only [hw, hBt]
  have hqS : q + S ≤ 5 * lam * (1 + S) := by
    by_cases hamp : 4 * streamExhaustionRho x ≤ r
    · have hmax : 2 / 3 * q ≤ streamExhaustionAmp x r := by
        rw [streamExhaustionAmp, ite_eq_left hamp]
        exact le_max_right _ _
      have hR : streamExhaustionAmp x r ≤ S := by
        simpa only [one_mul, S] using
          mul_le_mul_of_nonneg_right hlamsqrt (streamExhaustionAmp_pos hr).le
      have hprod := mul_le_mul_of_nonneg_right hlam (show 0 ≤ 1 + S by positivity)
      nlinarith only [hmax, hR, hS, hprod]
    · have hr' : r < 4 / q := by
        simpa only [streamExhaustionRho, q, div_eq_mul_inv] using lt_of_not_ge hamp
      have hqr : r * q < 4 := (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hq)).1 hr'
      have hqs : q ≤ s * q := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (zero_le_one.trans hq)
      have hmul := mul_lt_mul_of_pos_left hqr (zero_lt_one.trans_le hlamsqrt)
      have hscale : s * q = Real.sqrt lam * (r * q) := by dsimp only [s]; ring
      rw [← hscale] at hmul
      have hsqrtle := Real.sqrt_le_self_iff.2 (Or.inr hlam)
      have hprod := mul_le_mul_of_nonneg_right hlam hS0
      have hq4 : q ≤ 4 * lam := by linarith only [hqs, hmul, hsqrtle]
      calc
        q + S ≤ 4 * lam + lam * S := add_le_add hq4 (by simpa only [one_mul] using hprod)
        _ ≤ 5 * lam + 5 * (lam * S) := by
          linarith only [hlam, mul_nonneg (zero_le_one.trans hlam) hS0]
        _ = _ := by ring
  have hz : 0 < q + S := by linarith only [hq, hS]
  have hlog := Real.log_le_log hz hqS
  have hlampos := zero_lt_one.trans_le hlam
  have h1S : 0 < 1 + S := by linarith only [hS]
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 5) hlampos).ne' h1S.ne',
    Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hlampos.ne'] at hlog
  have hlog5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog1S := Real.log_le_log h1S (by linarith only [hS] : 1 + S ≤ 2 * S)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans_le hS).ne'] at hlog1S
  have hlogS := Real.log_le_rpow_div hS0 (by norm_num : (0 : ℝ) < 1 / 3)
  change Real.log S ≤ t / (1 / 3) at hlogS
  change 1 + Real.log (q + S) ≤ 12 * t
  linarith only [hlog, hlog5, hlog2, hlog1S, hlogS, hloglam, ht]

/-- At the amplified radius, the scalar logarithmic envelope is bounded
by the uniform profile once the original radius is above the cutoff. -/
theorem viscousTail_envelope_le_profile {d : ℕ} (x : Vec d) {p : ℕ} {k C lam r : ℝ}
    (hk : 0 < k) (hC : 0 ≤ C) (hlam : 1 ≤ lam) (hr : 0 < r)
    (hcut : viscousTailCutoff (viscousTailScale p k) lam < Real.sqrt lam * r) :
    let S := Real.sqrt lam * streamExhaustionAmp x r
    let Z := 1 + ‖x‖ + S
    C * Z ^ p * Real.exp (-(k * S / (1 + Real.log Z))) ≤
      viscousTailProfile (viscousTailScale p k) C lam (Real.sqrt lam * r) := by
  let B := viscousTailScale p k
  let s := Real.sqrt lam * r
  let S := Real.sqrt lam * streamExhaustionAmp x r
  let Z : ℝ := 1 + ‖x‖ + S
  let W := 1 + Real.log Z
  let t := S ^ (1 / 3 : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  have hs : 1 ≤ s := (one_le_viscousTailCutoff hB lam).trans hcut.le
  have hSge : s ≤ S := mul_le_mul_of_nonneg_left (viscousTail_amp_ge x r) (Real.sqrt_nonneg _)
  have hS := hs.trans hSge
  have hZ : 1 ≤ Z := by dsimp only [Z]; linarith only [hS, norm_nonneg x]
  have hZpos := zero_lt_one.trans_le hZ
  have hW : 0 < W := by dsimp only [W]; linarith only [Real.log_nonneg hZ]
  have hWt : W ≤ 12 * t := scale_log_le x hlam hr hB hcut
  have ht : 1 ≤ t := Real.one_le_rpow hS (by norm_num)
  have htcube : t ^ 3 = S := cube_root_cube (zero_le_one.trans hS)
  have hBcube : B ^ 3 ≤ S := by
    have hw : 1 ≤ 1 + Real.log (max lam 1) := le_add_of_nonneg_right
      (Real.log_nonneg (le_max_right lam 1))
    have hmul : B ≤ B * (1 + Real.log (max lam 1)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (zero_le_one.trans hB)
    exact (pow_le_pow_left₀ (zero_le_one.trans hB) hmul 3).trans (hcut.le.trans hSge)
  have hBt : B ≤ t := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h (zero_le_one.trans ht) (by decide : (3 : ℕ) ≠ 0)
    rw [htcube] at hc
    exact hc.not_ge hBcube
  have hlarge : 12 * (12 * (p : ℝ) + 1) ≤ k * t :=
    ((div_le_iff₀ hk).1 (show 12 * (12 * (p : ℝ) + 1) / k ≤ B from le_max_right _ _)).trans
      (mul_comm t k ▸ mul_le_mul_of_nonneg_right hBt hk.le)
  have hexp : (p : ℝ) * Real.log Z + t ≤ k * S / W := by
    apply (le_div_iff₀ hW).2
    have hsmall : (p : ℝ) * Real.log Z + t ≤ (12 * (p : ℝ) + 1) * t := by
      have h := mul_le_mul_of_nonneg_left (show Real.log Z ≤ 12 * t by
        dsimp only [W] at hWt; linarith only [hWt]) (Nat.cast_nonneg p)
      linarith only [h]
    calc
      _ ≤ ((12 * (p : ℝ) + 1) * t) * (12 * t) :=
        mul_le_mul hsmall hWt hW.le (by positivity)
      _ = (12 * (12 * (p : ℝ) + 1)) * t ^ 2 := by ring
      _ ≤ (k * t) * t ^ 2 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg t)
      _ = k * S := by rw [← htcube]; ring
  have hroot := Real.rpow_le_rpow (zero_le_one.trans hs) hSge
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  change C * Z ^ p * Real.exp (-(k * S / W)) ≤ viscousTailProfile B C lam s
  rw [viscousTailProfile, ite_eq_right hcut.not_ge, max_eq_left (zero_le_one.trans hs)]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hZpos, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log Z)]
  change s ^ (1 / 3 : ℝ) ≤ t at hroot
  linarith only [hexp, hroot]

end

end SpontaneousStochasticity.Viscous
