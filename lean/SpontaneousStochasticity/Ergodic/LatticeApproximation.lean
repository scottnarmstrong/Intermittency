module

public import SpontaneousStochasticity.Ergodic.MaximalApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # L¹ approximation for averages over finite lattice sets -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ} {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {τ : (Fin d → ℤ) → Ω → Ω}

omit [NormedSpace ℝ E] in
private theorem finset_norm_sum_le_of_enorm_le {ι : Type*} (s : Finset ι) (f : ι → E)
    {A : ℝ} (hA : 0 ≤ A) (h : ∑ i ∈ s, ‖f i‖ₑ ≤ ENNReal.ofReal A) :
    ‖∑ i ∈ s, f i‖ ≤ A := by
  apply (norm_sum_le _ _).trans
  apply (ENNReal.ofReal_le_ofReal_iff hA).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simpa only [ofReal_norm] using h

/-- Almost-sure limits of normalized finite lattice sums pass through
(L^1) approximation when the sets fit in centered cubes of uniformly
bounded normalized cardinality. -/
theorem ae_tendsto_lattice_sum_of_approximation
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    {l : Filter α} {s : α → Finset (Fin d → ℤ)} {b : α → ℝ} {r : α → ℕ} {C : ℝ}
    (hgeom : ∀ᶠ i in l, s i ⊆ latticeCube 0 (r i) ∧ 0 ≤ b i ∧
        b i * (latticeCube (0 : Fin d → ℤ) (r i)).card ≤ C)
    {v : ℝ} {f : Ω → E} {g : ℕ → Ω → E}
    (hf : StronglyMeasurable f) (hg : ∀ n, StronglyMeasurable (g n))
    (hfi : Integrable f μ) (hgi : ∀ n, Integrable (g n) μ)
    (happrox : Tendsto (fun n => eLpNorm (f - g n) 1 μ) atTop (𝓝 0))
    (hgood : ∀ n, ∀ᵐ ω ∂μ, Tendsto (fun i => b i • ∑ z ∈ s i, g n (τ z ω)) l
      (𝓝 (v • ∫ ω, g n ω ∂μ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => b i • ∑ z ∈ s i, f (τ z ω)) l (𝓝 (v • ∫ ω, f ω ∂μ)) := by
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := inv_pos.2 (by positivity)
  have hat : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have herr := ae_latticeCube_approximation_error hτ hadd
    (H := fun n ω => ‖f ω - g n ω‖ₑ) (fun n => (hf.sub (hg n)).enorm)
    (by simpa only [eLpNorm_one_eq_lintegral_enorm ((hf.sub (hg _)).aestronglyMeasurable),
      Pi.sub_apply] using happrox)
    (a := fun n => ENNReal.ofReal (a n)) (fun n => ne_of_gt (ENNReal.ofReal_pos.mpr (ha n)))
  have hmean (n : ℕ) :
      ‖v • (∫ ω, f ω ∂μ) - v • (∫ ω, g n ω ∂μ)‖ ≤ |v| * (eLpNorm (f - g n) 1 μ).toReal := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← integral_sub hfi (hgi n)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hsub := hfi.sub (hgi n)
    have he : ‖∫ ω, f ω - g n ω ∂μ‖ₑ ≤ eLpNorm (f - g n) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hsub.aestronglyMeasurable]
      exact enorm_integral_le_lintegral_enorm _
    simpa only [toReal_enorm] using ENNReal.toReal_mono
      ((memLp_one_iff_integrable.mpr hsub : MemLp (f - g n) 1 μ).eLpNorm_ne_top) he
  have hmean0 : Tendsto (fun n => |v| * (eLpNorm (f - g n) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_apply] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp happrox |>.const_mul |v|
  filter_upwards [herr, ae_all_iff.2 hgood] with ω hω hconv
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := ((hat.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε / 3 by rw [mul_zero]; linarith))).exists
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hmean0.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith)))
  obtain ⟨n, hn, hmax⟩ := hω k M
  filter_upwards [hgeom, (Metric.tendsto_nhds.mp (hconv n)) (ε / 3) (by linarith)] with i hi hgi'
  have hbound :
      ‖b i • (∑ z ∈ s i, f (τ z ω)) - b i • (∑ z ∈ s i, g n (τ z ω))‖ ≤ C * a k := by
    let N := (latticeCube (0 : Fin d → ℤ) (r i)).card
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hi.2.1]
    have hsum : ‖∑ z ∈ s i, (f (τ z ω) - g n (τ z ω))‖ ≤ a k * N := by
      apply finset_norm_sum_le_of_enorm_le _ _ (by positivity)
      rw [ENNReal.ofReal_mul (ha k).le, ENNReal.ofReal_natCast]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hi.1 (fun _ _ _ => bot_le)).trans (hmax (r i))
    calc
      _ ≤ b i * (a k * N) := mul_le_mul_of_nonneg_left hsum hi.2.1
      _ = (b i * N) * a k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi.2.2 (ha k).le
  have htri := dist_triangle (b i • ∑ z ∈ s i, f (τ z ω)) (b i • ∑ z ∈ s i, g n (τ z ω))
    (v • ∫ ω, f ω ∂μ)
  have htri' := dist_triangle (b i • ∑ z ∈ s i, g n (τ z ω)) (v • ∫ ω, g n ω ∂μ)
    (v • ∫ ω, f ω ∂μ)
  rw [dist_comm (v • ∫ ω, g n ω ∂μ)] at htri'
  simp only [dist_eq_norm] at htri htri' hgi' ⊢
  have hmn := (hmean n).trans_lt (hM n hn)
  linarith only [htri, htri', hbound, hk, hgi', hmn]

end SpontaneousStochasticity.Ergodic
