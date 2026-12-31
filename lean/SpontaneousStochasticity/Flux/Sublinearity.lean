module

public import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-!
# Compact embedding and centered potentials

A weakly vanishing gradient determines every weak limit in the mean-zero
Sobolev graph. Compactness of the value map then gives strong convergence.
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter Homogenization MeasureTheory

variable {d : ℕ} {U : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]

/-- On the mean-zero Sobolev graph, bounded gradients converging weakly to
zero yield strong convergence under any compact linear value embedding. -/
theorem tendsto_flux_centered_of_compactEmbedding
    [TopologicalSpace.SeparableSpace (H1CoerciveHilbertSpace (U := U))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hC : H1CoerciveEstimate U) (T : H1CoerciveHilbertSpace (U := U) →L[ℝ] E)
    (hT : IsCompactOperator T)
    (z : ℝ → H1CoerciveHilbertSpace (U := U)) {M : ℝ}
    (hb : ∀ᶠ R in atTop, ‖H1CoerciveHilbert.gradient (z R)‖ ≤ M)
    (hw : ∀ L : HilbertVectorL2 U →L[ℝ] ℝ,
      Tendsto (fun R => L (H1CoerciveHilbert.gradient (z R))) atTop (nhds 0)) :
    Tendsto (fun R => T (z R)) atTop (nhds 0) := by
  have hB : ∀ᶠ R in atTop, ‖z R‖ ≤ (hC.constant + 1) * M := hb.mono fun R hR =>
    (H1CoerciveHilbert.norm_le_max_constant_one_mul_norm_gradient hC (z R)).trans
      (mul_le_mul_of_nonneg_left hR (by linarith only [hC.constant_nonneg]))
  obtain ⟨K, hK, hTK⟩ :=
    hT.image_closedBall_subset_compact (f := T.toLinearMap) (r := (hC.constant + 1) * M)
  intro s hs
  change (∀ᶠ R in atTop, T (z R) ∈ s)
  by_contra hbad
  let g : Filter ℝ := atTop ⊓ 𝓟 {R | T (z R) ∉ s ∧ ‖z R‖ ≤ (hC.constant + 1) * M}
  have : NeBot g := by
    refine neBot_iff.mpr fun hbot => hbad ?_
    have hno : ∀ᶠ R : ℝ in atTop, ¬ (T (z R) ∉ s ∧ ‖z R‖ ≤ (hC.constant + 1) * M) :=
      inf_principal_eq_bot.mp hbot
    exact (hno.and hB).mono fun _ ⟨hn, hbR⟩ => not_not.mp fun hR => hn ⟨hR, hbR⟩
  obtain ⟨a, ha⟩ := g.exists_seq_tendsto
  have hal : Tendsto a atTop (atTop : Filter ℝ) := ha.mono_right inf_le_left
  have hab : ∀ᶠ n in atTop, T (z (a n)) ∉ s ∧ ‖z (a n)‖ ≤ (hC.constant + 1) * M :=
    tendsto_principal.mp (ha.mono_right inf_le_right)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hab
  let u : ℕ → H1CoerciveHilbertSpace (U := U) := fun n => z (a (n + N))
  have hu (n : ℕ) : ‖u n‖ ≤ (hC.constant + 1) * M := (hN _ (Nat.le_add_left N n)).2
  obtain ⟨b, φ, hφ, hφlim⟩ := exists_flux_weaklyConvergent_subsequence u _ hu
  have hR : Tendsto (fun n => a (φ n + N)) atTop (atTop : Filter ℝ) :=
    hal.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hg : H1CoerciveHilbert.gradient b = 0 := by
    obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (H1CoerciveHilbert.gradient b)
    have h := tendsto_nhds_unique (hφlim (L.comp H1CoerciveHilbert.gradientCLM))
      ((hw L).comp hR)
    exact norm_eq_zero.mp (hL.symm.trans h)
  have hz : b = 0 := by
    have h := H1CoerciveHilbert.norm_le_max_constant_one_mul_norm_gradient hC b
    rw [hg, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  obtain ⟨c, _, ψ, hψ, hψlim⟩ := hK.tendsto_subseq
    (x := fun n => T (u (φ n))) fun n =>
      hTK ⟨u (φ n), by simpa only [Metric.mem_closedBall, dist_zero_right] using hu (φ n), rfl⟩
  have hc : c = 0 := by
    obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ c
    have ht₁ := (L.continuous.tendsto c).comp hψlim
    have ht₂ := (hφlim (L.comp T)).comp hψ.tendsto_atTop
    rw [hz, map_zero] at ht₂
    exact norm_eq_zero.mp (hL.symm.trans (tendsto_nhds_unique ht₁ ht₂))
  have hmem : ∀ᶠ n in atTop, T (u (φ (ψ n))) ∈ s :=
    (hc ▸ hψlim) hs
  obtain ⟨n, hn⟩ := hmem.exists
  exact (hN _ (Nat.le_add_left N (φ (ψ n)))).1 hn

end SpontaneousStochasticity.Flux
