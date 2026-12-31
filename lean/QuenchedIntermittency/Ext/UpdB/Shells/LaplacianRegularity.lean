module

public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
import AnomalousScaling.Exports.WeakLipschitz
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Equicontinuity for the second derivatives of Laplacian potentials

The weak third-derivative bound in Step A1 of
`sections/13-bshells.tex` controls the Lipschitz constants of the Hessian entries.
-/

public section

open MeasureTheory MeasureTheory.Measure Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- A global continuous, bounded function with bounded weak partial derivatives is Lipschitz.
Apply the bounded-domain result on a ball containing each pair of points. -/
theorem shellPotential_lipschitzWith_of_weakPartials {d : ℕ} {u : Vec d → ℝ}
    {g : Fin d → Vec d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hu : Continuous u)
    (hub : ∀ x, |u x| ≤ C) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgb : ∀ i, ∀ᵐ x ∂volume, |g i x| ≤ C)
    (hw : ∀ (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ i, (∫ x, u x * fderiv ℝ φ x (Pi.single i 1)) = -∫ x, g i x * φ x) :
    LipschitzWith ((d : ℝ) * C).toNNReal u := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let r := dist y x + 1
  let U := Metric.ball x r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_ball x hr
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have huLp : MemLpOn U ∞ u := MemLp.of_bound hu.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hub z)
  have hgLp (i : Fin d) : MemLpOn U ∞ (g i) := MemLp.of_bound (hg i).restrict C
    (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hgb i))
  have hweak (i : Fin d) : HasWeakPartialDerivOn U i u (g i) := by
    intro φ hφ hc hs
    have hwhole (F : Vec d → ℝ) (hF : tsupport F ⊆ U) :
        (∫ z in U, F z) = ∫ z, F z := by
      calc
        _ = ∫ z in tsupport F, F z :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hF
            (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz.2)
        _ = _ := setIntegral_tsupport
    rw [hwhole _ (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hs)),
      hwhole _ (tsupport_mul_subset_right.trans hs)]
    exact hw φ hφ hc i
  obtain ⟨v, hv, heq⟩ := exists_lipschitzWith_ae_eq_of_hasWeakPartialDeriv_bound hU hC
    huLp hgLp (fun i ↦ ae_restrict_of_ae (hgb i)) hweak
  have he : Set.EqOn v u U := eqOn_open_of_ae_eq heq hU.isOpen
    hv.continuous.continuousOn hu.continuousOn
  have hx : x ∈ U := Metric.mem_ball_self hr
  have hy : y ∈ U := Metric.mem_ball.mpr (lt_add_one _)
  rw [← he hx, ← he hy]
  exact hv.dist_le_mul x y

/-- A uniformly bounded, uniformly Lipschitz sequence of potential jets is
sequentially precompact for locally uniform convergence. -/
theorem exists_shellPotential_locallyUniform_subseq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    (F : ℕ → Vec d → E) (C : ℝ) (K : ℝ≥0)
    (hF : ∀ n x, ‖F n x‖ ≤ C) (hLip : ∀ n, LipschitzWith K (F n)) :
    ∃ (f : C(Vec d, E)) (τ : ℕ → ℕ), StrictMono τ ∧
      Tendsto (fun n ↦ (⟨F (τ n), (hLip (τ n)).continuous⟩ : C(Vec d, E))) atTop (𝓝 f) := by
  let 𝒦 : Set (Set (Vec d)) := {T | IsCompact T}
  have hclosed : IsClosedEmbedding
      (UniformOnFun.ofFun 𝒦 ∘ (ContinuousMap.toFun : C(Vec d, E) → Vec d → E)) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,
      by
        change IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact : C(Vec d, E) → _))
        rw [ContinuousMap.range_toUniformOnFunIsCompact]
        exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩
  let f (n : ℕ) : C(Vec d, E) := ⟨F n, (hLip n).continuous⟩
  have heq : Equicontinuous (ContinuousMap.toFun ∘ ((↑) : Set.range f → C(Vec d, E))) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (K : ℝ) * t) ?_ _ ?_
    · simpa only [id_eq, mul_zero] using (continuous_id.const_mul (K : ℝ)).tendsto (0 : ℝ)
    · rintro x y ⟨v, n, rfl⟩
      exact (hLip n).dist_le_mul x y
  have hcomp := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (fun _ h ↦ h : ∀ T ∈ 𝒦, IsCompact T) hclosed
    (s := Set.range f) (fun T _ ↦ heq.equicontinuousOn T)
    (fun T _ x _ ↦ ⟨Metric.closedBall 0 C, isCompact_closedBall _ _, by
      rintro _ ⟨n, rfl⟩
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hF n x)⟩)
  obtain ⟨v, -, τ, hτ, hv⟩ := hcomp.tendsto_subseq (x := f)
    (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨v, τ, hτ, hv⟩

end QuenchedIntermittency
