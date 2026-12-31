module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Model.Core.Rotation
public import LagrangianIntermittency.Frozen.Defs.incrementExponent
import LagrangianIntermittency.InviscidRes.Exponent.Core
import LagrangianIntermittency.InviscidRes.Exponent.Jensen

/-! # Steps 2–3 of the proof of `inviscidResolvent_noSaturation` (`sections/06-floor.tex:93,97,99`)

Deterministic statements on `incrementStructureFn` / `incrementExponent` for any `u : Vec d → ℝ`:

* `lrexp_exponent_two_ge` (i): `I(r,2) ≤ K r^{2s}` for all `s < s₀` gives `2 s₀ ≤ ζ₂`;
* `lrexp_structureFn_le_pow`, `lrexp_exponent_pow_ge` (ii): `I(r,p) ≤ I(r,2)^{p/2}` for `0 < p ≤ 2`
  (Jensen), hence `ζ_p ≥ (p/2) a` from `ζ₂ ≥ a`;
* `lrexp_exponent_holder_ge` (iii): a Hölder bound on a set `S` gives `ζ_p ≥ a + α (p-2)`, `p ≥ 2`;
* `lrexp_quadratic` (iv): the quadratic law of Step 3.
-/

public section

open MeasureTheory Filter Topology Homogenization SpontaneousStochasticity
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- (i) (06:93) If `I(r,2) ≤ K r^{2s}` for small `r`, for every `s < s₀`, then `ζ₂ ≥ 2 s₀`. -/
theorem lrexp_exponent_two_ge (u : Vec d → ℝ) (B : Set (Vec d)) (v : Vec d) {s₀ : ℝ}
    (h : ∀ s < s₀, ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      incrementStructureFn B v r 2 u ≤ ENNReal.ofReal (K * r ^ (2 * s))) :
    ((2 * s₀ : ℝ) : EReal) ≤ incrementExponent 2 u B v := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨t, hct, htl⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have ht : t / 2 < s₀ := by
    have : t < 2 * s₀ := by exact_mod_cast htl
    linarith
  obtain ⟨K, hK, hKr⟩ := h _ ht
  have := lrexp_exponent_mul_le (J := fun r ↦ incrementStructureFn B v r 2 u)
    (J₀ := fun _ ↦ (1 : ℝ≥0∞)) (a := 0) (β := 2 * (t / 2)) hK
    (hKr.mono fun r hr ↦ by simpa using hr) (by simp)
  refine hct.trans_le (le_trans ?_ this)
  rw [zero_add]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- (ii) (06:97) Jensen: `I(r,p) ≤ I(r,2)^{p/2}` for `0 < p ≤ 2`. -/
theorem lrexp_structureFn_le_pow (B : Set (Vec d)) (v : Vec d) (r : ℝ) (u : Vec d → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) :
    incrementStructureFn B v r p u ≤ incrementStructureFn B v r 2 u ^ (p / 2) := by
  unfold incrementStructureFn
  have key : ∀ x, ENNReal.ofReal (|u (x + r • v) - u x| ^ p) =
      ENNReal.ofReal (|u (x + r • v) - u x| ^ (2 : ℝ)) ^ (p / 2) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _)]
    congr 2; ring
  simp_rw [key]
  exact lrexp_laverage_rpow_le _ _ (by positivity) (by linarith)

/-- (ii) (06:97) `ζ₂ ≥ a` gives `ζ_p ≥ (p/2) a` for `0 < p ≤ 2`. -/
theorem lrexp_exponent_pow_ge (u : Vec d → ℝ) (B : Set (Vec d)) (v : Vec d) {p a : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) (ha : (a : EReal) ≤ incrementExponent 2 u B v) :
    ((p / 2 * a : ℝ) : EReal) ≤ incrementExponent p u B v :=
  lrexp_exponent_pow_le (J := fun r ↦ incrementStructureFn B v r p u)
    (J₀ := fun r ↦ incrementStructureFn B v r 2 u) (by positivity)
    (Eventually.of_forall fun r ↦ lrexp_structureFn_le_pow B v r u hp0 hp2) ha

/-- The pointwise bound of Step 2: `|Δu|^p ≤ (K r^α)^{p-2} |Δu|²` turns into
`I(r,p) ≤ K^{p-2} r^{α(p-2)} I(r,2)` when the increments stay in a set `S` where `u` is
`α`-Hölder with constant `K`. -/
theorem lrexp_structureFn_le_holder {u : Vec d → ℝ} {B S : Set (Vec d)} (hBm : MeasurableSet B)
    {v : Vec d} (hv : Book.Ch02.vecNorm v = 1) {K α p r : ℝ} (hK : 0 < K) (hp : 2 ≤ p) (hr : 0 < r)
    (hH : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * Book.Ch02.vecNorm (x - y) ^ α)
    (hBS : B ⊆ S) (hBr : ∀ x ∈ B, x + r • v ∈ S) :
    incrementStructureFn B v r p u ≤
      ENNReal.ofReal (K ^ (p - 2) * r ^ (α * (p - 2))) * incrementStructureFn B v r 2 u := by
  have hn : Book.Ch02.vecNorm (r • v) = r := by
    have : Book.Ch02.vecNorm (r • v) = |r| * Book.Ch02.vecNorm v := by
      simp only [Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    rw [this, hv, mul_one, abs_of_pos hr]
  unfold incrementStructureFn
  rw [laverage_eq', laverage_eq', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  refine Measure.ae_smul_measure ((ae_restrict_iff' hBm).2 (Eventually.of_forall fun x hx ↦ ?_)) _
  have hg := hH _ (hBr x hx) _ (hBS hx)
  rw [add_sub_cancel_left, hn] at hg
  set g := |u (x + r • v) - u x|
  have hg0 : 0 ≤ g := abs_nonneg _
  have hKr : 0 ≤ K * r ^ α := by positivity
  calc ENNReal.ofReal (g ^ p) = ENNReal.ofReal (g ^ (p - 2) * g ^ (2 : ℝ)) := by
        rw [← Real.rpow_add' hg0 (by linarith)]; congr 2; ring
    _ ≤ ENNReal.ofReal ((K * r ^ α) ^ (p - 2) * g ^ (2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hg0 hg (by linarith)) (by positivity))
    _ = ENNReal.ofReal (K ^ (p - 2) * r ^ (α * (p - 2))) * ENNReal.ofReal (g ^ (2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hK.le (by positivity),
          ← Real.rpow_mul hr.le]

/-- (iii) (06:97) If `u` is `α`-Hölder with constant `K` on a set `S` containing `B` and the
increments `x + r v` (`x ∈ B`, `0 < r < δ`), then `ζ₂ ≥ a` gives `ζ_p ≥ a + α (p - 2)` for `p ≥ 2`. -/
theorem lrexp_exponent_holder_ge (u : Vec d → ℝ) {B S : Set (Vec d)} (hBm : MeasurableSet B)
    {v : Vec d} (hv : Book.Ch02.vecNorm v = 1) {K α δ p a : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hp : 2 ≤ p) (hH : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * Book.Ch02.vecNorm (x - y) ^ α)
    (hBS : B ⊆ S) (hBr : ∀ x ∈ B, ∀ r : ℝ, 0 < r → r < δ → x + r • v ∈ S)
    (ha : (a : EReal) ≤ incrementExponent 2 u B v) :
    ((a + α * (p - 2) : ℝ) : EReal) ≤ incrementExponent p u B v :=
  lrexp_exponent_mul_le (J := fun r ↦ incrementStructureFn B v r p u)
    (J₀ := fun r ↦ incrementStructureFn B v r 2 u) (K := K ^ (p - 2)) (β := α * (p - 2))
    (by positivity)
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun r hr ↦
      lrexp_structureFn_le_holder hBm hv hK hp hr.1 hH hBS (fun x hx ↦ hBr x hx r hr.1 hr.2)) ha

/-- (iv) (06:99) The quadratic law: for `C_reg ≥ 1`, `0 < γ ≤ 1` and `p > 2(d+2) C_reg γ^{-1/2} - d - 2`,
we have `p ≥ 2` and `p - γ A_d(p) < (2 - γ) + (1 - C_reg √γ)(p - 2)`. -/
theorem lrexp_quadratic (d : ℕ) {Creg γ p : ℝ} (hC : 1 ≤ Creg) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hp : 2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d - 2 < p) :
    2 ≤ p ∧ p - γ * AnomalousScaling.growthExponent d p <
      (2 - γ) + (1 - Creg * Real.sqrt γ) * (p - 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set s := Real.sqrt γ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hγ0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hss : s * s = γ := Real.mul_self_sqrt hγ0.le
  have hpow : γ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg hγ0.le, hs, Real.sqrt_eq_rpow, one_div]
  rw [hpow] at hp
  have h1 : 2 * (d + 2) * Creg * s⁻¹ ≥ 2 * (d + 2) := by
    have : 1 ≤ Creg * s⁻¹ := one_le_mul_of_one_le_of_one_le hC ((one_le_inv₀ hs0).2 hs1)
    have h2 : (0 : ℝ) ≤ 2 * (d + 2) := by positivity
    calc 2 * ((d : ℝ) + 2) = 2 * (d + 2) * 1 := (mul_one _).symm
      _ ≤ 2 * (d + 2) * (Creg * s⁻¹) := mul_le_mul_of_nonneg_left this h2
      _ = _ := (mul_assoc _ _ _).symm
  have hp2 : 2 < p := by linarith
  refine ⟨hp2.le, ?_⟩
  have hp' : 2 * (d + 2) * Creg < (p + d + 2) * s := by
    have := mul_lt_mul_of_pos_right (show 2 * (d + 2) * Creg * s⁻¹ < p + d + 2 by linarith) hs0
    rwa [mul_assoc _ s⁻¹ s, inv_mul_cancel₀ hs0.ne', mul_one] at this
  have hd2 : (0 : ℝ) < 2 * (d + 2) := by positivity
  have hdiff : (2 - γ) + (1 - Creg * s) * (p - 2) - (p - γ * AnomalousScaling.growthExponent d p) =
      (p - 2) * (γ * (p + d + 2) / (2 * (d + 2)) - Creg * s) := by
    unfold AnomalousScaling.growthExponent
    field_simp
    ring
  have hpos : 0 < γ * (p + d + 2) / (2 * (d + 2)) - Creg * s := by
    rw [sub_pos, lt_div_iff₀ hd2, ← hss]
    have := mul_lt_mul_of_pos_left hp' hs0
    nlinarith
  have := mul_pos (sub_pos.2 hp2) hpos
  linarith

end LagrangianIntermittency
