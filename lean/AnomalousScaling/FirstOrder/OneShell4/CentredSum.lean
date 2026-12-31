module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.FirstOrder.OneShell12.Weights
import AnomalousScaling.FirstOrder.OneShell12.CentredTerms
import AnomalousScaling.FirstOrder.OneShell4.Weight

/-!
# Summing the centred contributions along the band

The parent terms in AZ 13:381 use the scales of one chain and the parent
scale. The child term is at scale (L). The conditional estimates combine
by Minkowski even when the term at (L) occurs twice.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Summation of the profiles in AZ 13:385, for parent contributions and an
additional child contribution. Multiplicity over coordinate vectors and
copies can be handled by conditional Minkowski before this estimate. -/
theorem exists_foCondNorm_band_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {mΩ G : MeasurableSpace Ω}
      {μ : @Measure Ω mΩ} [IsFiniteMeasure μ], G ≤ mΩ →
      ∀ (γ a : ℝ), 0 ≤ a → ∀ L m k : ℤ, k ≤ L →
      ∀ S : Finset ℤ, (∀ t ∈ S, L - 6 ≤ t) →
      ∀ (X : ℤ → Ω → ℝ≥0∞) (Y : Ω → ℝ≥0∞),
      (∀ t ∈ S, Measurable[mΩ] (X t)) → Measurable[mΩ] Y →
      (∀ t ∈ S, @foCondNorm Ω mΩ G μ 16 (X t) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (a * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4))) →
      (@foCondNorm Ω mΩ G μ 16 Y ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (a * oneShellWeight γ L m k)) →
      @foCondNorm Ω mΩ G μ 16 (fun ω ↦ (∑ t ∈ S, X t ω) + Y ω) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (C * a * oneShellWeight γ L m k) := by
  obtain ⟨B, hB, HB⟩ := sum_oneShell_band_profile_le
  refine ⟨B + 1, by positivity, ?_⟩
  intro Ω mΩ G μ _ hG γ a ha L m k hk S hS X Y hX hY hXb hYb
  have hm := Finset.measurable_fun_sum S hX
  have hsum := foCondNorm_sum_le (mΩ := mΩ) (μ := μ) hG (by norm_num : (1 : ℝ) ≤ 16) S hX
  have hadd := foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG (by norm_num : (1 : ℝ) ≤ 16) hm hY
  have hknown := ((Filter.eventually_all_finset S).2 hXb)
  filter_upwards [hadd, hsum, hknown, hYb] with ω hb hs he hy
  refine (hb.trans (add_le_add (hs.trans (Finset.sum_le_sum he)) hy)).trans ?_
  have hnon (t : ℤ) :
      0 ≤ a * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4) := by positivity
  have hw : 0 ≤ oneShellWeight γ L m k := by
    simp only [oneShellWeight, ite_eq_left hk]
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnon t), ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun t _ ↦ hnon t) (mul_nonneg ha hw)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = a * (∑ t ∈ S, √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) +
        a * oneShellWeight γ L m k := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ a * (B * oneShellWeight γ L m k) + a * oneShellWeight γ L m k :=
      add_le_add_left (mul_le_mul_of_nonneg_left (HB γ L m k hk S hS) ha) _
    _ = _ := by ring

end AnomalousScaling.FirstOrder
