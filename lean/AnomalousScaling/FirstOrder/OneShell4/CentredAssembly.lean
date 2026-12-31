module

public import AnomalousScaling.FirstOrder.OneShell4.CentredSum
import AnomalousScaling.FirstOrder.OneShell4.Weight
import AnomalousScaling.FirstOrder.OneShell12.CentredTerms

/-!
# Summing the centred terms of Step 4

The family has a whole-parent term, a whole-child term, and terms on the
upper chain. Sum the conditional norms and then the column contributions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- A deterministic multiplier passes through the conditional norm. -/
theorem oneShell_band_foCondNorm_mul {Ω : Type*} {mΩ G : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} {q : ℝ} (hq : 0 < q) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (f : Ω → ℝ≥0∞) :
    @foCondNorm Ω mΩ G μ q (fun ω ↦ a * f ω) =ᵐ[μ]
      fun ω ↦ a * @foCondNorm Ω mΩ G μ q f ω := by
  have H := condLExp_smul' (mΩ := G) (P := μ) (fun ω ↦ f ω ^ q)
    (ENNReal.rpow_ne_top_of_nonneg hq.le ha)
  filter_upwards [H] with ω hω
  simp only [foCondNorm, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  change ((μ⁻[(a ^ q) • fun ω ↦ f ω ^ q | G]) ω) ^ (1 / q) = _
  rw [hω, Pi.smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    one_div, ENNReal.rpow_rpow_inv hq.ne']

/-- Summing the two whole-domain terms and the parent-chain terms preserves
the Step 4 weight. -/
theorem oneShell_band_centred_assembly :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {mΩ G : MeasurableSpace Ω}
      {μ : @Measure Ω mΩ} [IsFiniteMeasure μ], G ≤ mΩ →
      ∀ (γ a : ℝ), 0 ≤ a → ∀ L m k : ℤ, k ≤ L → L ≤ m →
      ∀ (d : ℕ) (u v : Fin d → Ω → ℝ≥0∞) (p : Fin d → ℤ → Ω → ℝ≥0∞),
      (∀ e, Measurable[mΩ] (u e)) → (∀ e, Measurable[mΩ] (v e)) →
      (∀ e t, t ∈ Finset.Ioc (L - 6) (m - 2) → Measurable[mΩ] (p e t)) →
      let b := fun t : ℤ ↦ ENNReal.ofReal
        (a * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4))
      (∀ e, @foCondNorm Ω mΩ G μ 16 (u e) ≤ᵐ[μ] fun _ ↦ b m) →
      (∀ e, @foCondNorm Ω mΩ G μ 16 (v e) ≤ᵐ[μ] fun _ ↦ b L) →
      (∀ e t, t ∈ Finset.Ioc (L - 6) (m - 2) →
        @foCondNorm Ω mΩ G μ 16 (p e t) ≤ᵐ[μ] fun _ ↦ b t) →
      let q := fun ω ↦ ∑ e, (u e ω + v e ω + ∑ t ∈ Finset.Ioc (L - 6) (m - 2), p e t ω)
      Measurable[mΩ] q ∧ (@foCondNorm Ω mΩ G μ 16 q ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (C * d * a * oneShellWeight γ L m k)) := by
  obtain ⟨B, hB, HB⟩ := sum_oneShell_band_profile_le
  obtain ⟨D, hD, HD⟩ := exists_foCondNorm_band_sum_le
  refine ⟨D * (2 * B + 1), by positivity, ?_⟩
  intro Ω mΩ G μ _ hG γ a ha L m k hk hm d u v p hu hv hp b hU hV hP q
  let S := Finset.Ioc (L - 6) (m - 2)
  let W := oneShellWeight γ L m k
  have hw : 0 ≤ W := by
    simp only [W, oneShellWeight, ite_eq_left hk]
    positivity
  have hprof (t : ℤ) (ht : L - 6 ≤ t) : b t ≤ ENNReal.ofReal (B * a * W) := by
    apply ENNReal.ofReal_le_ofReal
    have H := HB γ L m k hk {t} (fun l hl ↦ by rwa [Finset.mem_singleton.1 hl])
    rw [Finset.sum_singleton] at H
    exact (by
      calc
        a * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)
          = a * (√(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) := by ring
        _ ≤ a * (B * W) := mul_le_mul_of_nonneg_left H ha
        _ = B * a * W := by ring)
  let r (e : Fin d) (ω : Ω) := u e ω + v e ω
  let Q (e : Fin d) (ω : Ω) := r e ω + ∑ t ∈ S, p e t ω
  have hr e : Measurable[mΩ] (r e) := (hu e).add (hv e)
  have hQ e : Measurable[mΩ] (Q e) := (hr e).add (Finset.measurable_fun_sum S (hp e))
  have hrc e : @foCondNorm Ω mΩ G μ 16 (r e) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal ((2 * B + 1) * a * W) := by
    have h := foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG (by norm_num : (1 : ℝ) ≤ 16) (hu e) (hv e)
    filter_upwards [h, hU e, hV e] with ω h hU hV
    refine (h.trans (add_le_add (hU.trans (hprof _ (by omega))) (hV.trans (hprof _ (by omega))))).trans ?_
    have hnon := mul_nonneg (mul_nonneg hB.le ha) hw
    rw [← ENNReal.ofReal_add hnon hnon]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg ha hw])
  have hP' e t (ht : t ∈ S) :
      @foCondNorm Ω mΩ G μ 16 (p e t) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (((2 * B + 1) * a) * √(1 + ((t - k).toNat : ℝ)) *
          (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) := by
    refine (hP e t ht).mono fun _ h ↦ h.trans (ENNReal.ofReal_le_ofReal ?_)
    have ha' : a ≤ (2 * B + 1) * a := le_mul_of_one_le_left ha (by linarith only [hB])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg _))
      (Real.rpow_nonneg zero_le_three _)
  have hQc (e : Fin d) :
      @foCondNorm Ω mΩ G μ 16 (Q e) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (D * ((2 * B + 1) * a) * W) := by
    have h := HD hG γ ((2 * B + 1) * a) (by positivity) L m k hk S
      (fun t ht ↦ (Finset.mem_Ioc.1 ht).1.le) (p e) (r e) (hp e) (hr e) (hP' e) (hrc e)
    simpa only [Q, add_comm] using h
  have HQ := (Filter.eventually_all.2 hQc)
  have H := foCondNorm_sum_le (mΩ := mΩ) (μ := μ) hG (by norm_num : (1 : ℝ) ≤ 16)
    Finset.univ (fun e _ ↦ hQ e)
  refine ⟨Finset.measurable_fun_sum _ fun e _ ↦ hQ e, ?_⟩
  filter_upwards [H, HQ] with ω h h'
  refine (h.trans (Finset.sum_le_sum fun e _ ↦ h' e)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end AnomalousScaling.FirstOrder
