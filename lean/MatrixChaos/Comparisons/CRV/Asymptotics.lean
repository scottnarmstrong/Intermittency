module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Ball moments against the CRV profile: the asymptotic comparison

If `u(ℓ) ∼ C ℓ^r (g log(1/ℓ))^{-s}` as `ℓ → 0⁺` with `s > 0`, then `u(ℓ)` is eventually not
squeezed between two positive multiples of `ℓ^q`: the quotient `u(ℓ)/ℓ^q` tends to `0` if
`q ≤ r` (the logarithmic factor) and to `∞` if `r < q`.
Source: *Matrix multiplicative chaos*, `sections/11-pf-comparisons.tex:59` (the case `a_E < d`). -/

public section

open Filter Topology Asymptotics

namespace MatrixChaos.Comparisons

/-- `u ∼ v` and `v > 0` eventually give `v/2 ≤ u ≤ 3v/2` eventually. -/
private theorem eventually_bounds_of_isEquivalent {u v : ℝ → ℝ} {l : Filter ℝ} (h : u ~[l] v)
    (hv : ∀ᶠ ℓ in l, 0 < v ℓ) : ∀ᶠ ℓ in l, v ℓ / 2 ≤ u ℓ ∧ u ℓ ≤ 3 * v ℓ / 2 := by
  filter_upwards [h.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2), hv] with ℓ h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2, abs_le, Pi.sub_apply] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- `t = log (1/ℓ) → ∞` as `ℓ → 0⁺`. -/
private theorem tendsto_log_inv_atTop : Tendsto (fun ℓ : ℝ => Real.log (1 / ℓ)) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun ℓ => ?_
  simp [Real.log_inv]

/-- For `0 < ℓ`, `ℓ^q = exp (-q t)` with `t = log (1/ℓ)`. -/
private theorem rpow_eq_exp_neg (q : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ q = Real.exp (-q * Real.log (1 / ℓ)) := by
  rw [Real.rpow_def_of_pos hℓ, one_div, Real.log_inv]
  congr 1
  ring

/-- `u ∼ C ℓ^r (g log (1/ℓ))^{-s}` with `C, g > 0` is eventually positive. -/
theorem eventually_pos_of_isEquivalent {u : ℝ → ℝ} {C g r s : ℝ} (hC : 0 < C) (hg : 0 < g)
    (h : u ~[𝓝[>] 0] fun ℓ => C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s)) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < u ℓ := by
  have hv : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s) := by
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0] with ℓ h1 h3
    have : 0 < ℓ := h1
    positivity
  filter_upwards [eventually_bounds_of_isEquivalent h hv, hv] with ℓ h1 h2
  linarith [h1.1]

/-- Eventually `u(ℓ)` is not in `[c ℓ^q, C' ℓ^q]`, when `u(ℓ) ∼ C ℓ^r (g log (1/ℓ))^{-s}`
with `s, g, C, c > 0`. -/
theorem eventually_not_between_of_isEquivalent {u : ℝ → ℝ} {C g r s q c C' : ℝ} (hC : 0 < C)
    (hg : 0 < g) (hs : 0 < s) (hc : 0 < c)
    (h : u ~[𝓝[>] 0] fun ℓ => C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s)) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ¬(c * ℓ ^ q ≤ u ℓ ∧ u ℓ ≤ C' * ℓ ^ q) := by
  have ht := tendsto_log_inv_atTop
  have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < ℓ ∧ ℓ < 1 ∧ 0 < Real.log (1 / ℓ) := by
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1), ht.eventually_gt_atTop 0] with ℓ h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hv : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s) := by
    filter_upwards [hpos] with ℓ ⟨h1, _, h3⟩
    positivity
  have hb := eventually_bounds_of_isEquivalent h hv
  rcases le_or_gt q r with hqr | hqr
  · -- the quotient tends to `0`
    have hlim : Tendsto (fun ℓ : ℝ => (g * Real.log (1 / ℓ)) ^ (-s)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp (ht.const_mul_atTop hg)
    filter_upwards [hb, hpos, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / (2 * C) by positivity))] with ℓ ⟨_, hu⟩ ⟨h1, h2, h3⟩ hs' ⟨hlo, _⟩
    have hq : ℓ ^ r ≤ ℓ ^ q := Real.rpow_le_rpow_of_exponent_ge h1 h2.le hqr
    have : (g * Real.log (1 / ℓ)) ^ (-s) * (2 * C) < c := by
      rwa [lt_div_iff₀ (by positivity)] at hs'
    have hrq : C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s) ≤
        C * ℓ ^ q * (g * Real.log (1 / ℓ)) ^ (-s) := by gcongr
    have hlq : 0 < ℓ ^ q := Real.rpow_pos_of_pos h1 q
    have hk : 0 < (g * Real.log (1 / ℓ)) ^ (-s) := by positivity
    nlinarith [mul_pos hlq hk]
  · -- the quotient tends to `∞`
    have hb' : 0 < q - r := by linarith
    have hlim : Tendsto (fun ℓ : ℝ => Real.exp ((q - r) * Real.log (1 / ℓ)) /
        Real.log (1 / ℓ) ^ s) (𝓝[>] 0) atTop :=
      (tendsto_exp_mul_div_rpow_atTop s (q - r) hb').comp ht
    filter_upwards [hb, hpos, hlim.eventually_gt_atTop (2 * C' / (C * g ^ (-s)))] with ℓ ⟨hu, _⟩
      ⟨h1, h2, h3⟩ hs' ⟨_, hup⟩
    have hgs : (g * Real.log (1 / ℓ)) ^ (-s) = g ^ (-s) * (Real.log (1 / ℓ) ^ s)⁻¹ := by
      rw [Real.mul_rpow hg.le h3.le, Real.rpow_neg h3.le]
    have hq : ℓ ^ r = ℓ ^ q * Real.exp ((q - r) * Real.log (1 / ℓ)) := by
      rw [rpow_eq_exp_neg q h1, rpow_eq_exp_neg r h1, ← Real.exp_add]
      congr 1
      ring
    have hlq : 0 < ℓ ^ q := Real.rpow_pos_of_pos h1 q
    have hk : 0 < Real.log (1 / ℓ) ^ s := Real.rpow_pos_of_pos h3 s
    have hgp : 0 < g ^ (-s) := Real.rpow_pos_of_pos hg _
    rw [div_lt_iff₀ (by positivity)] at hs'
    have hv : C * ℓ ^ r * (g * Real.log (1 / ℓ)) ^ (-s) =
        C * g ^ (-s) * ℓ ^ q * (Real.exp ((q - r) * Real.log (1 / ℓ)) / Real.log (1 / ℓ) ^ s) := by
      rw [hgs, hq]
      field_simp
    rw [hv] at hu
    nlinarith [mul_pos hlq hgp]
