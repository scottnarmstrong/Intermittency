module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.existsUnique_affineSlope
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix

import AnomalousScaling.Frozen.cube_isDomain
import QuenchedIntermittency.Flat.Gram.Close
import QuenchedIntermittency.Flat.Gram.Cube
import QuenchedIntermittency.Flat.Gram.Quad
import QuenchedIntermittency.Flat.Gram.Zero

/-! # Gram matrix of the oscillations on a cube -/

public section

open MeasureTheory Set Matrix Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Lemma 9.1(a)–(c): the Gram matrix of the oscillations on a cube. -/
theorem oscillation_gram_spec (d : ℕ) (_hd : 2 ≤ d) (x₀ : Vec d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1) (U : Fin d → Vec d → ℝ)
    (hQ : Metric.ball x₀ (ℓ / 2) ⊆ cube (0 : Vec d) 0)
    (hU : ∀ a, ContinuousOn (U a) (closure (cube (0 : Vec d) 0))) :
    let Q := Metric.ball x₀ (ℓ / 2)
    let G := Flat.qigramMatrix Q U
    (∀ ξ : Vec d, ξ ⬝ᵥ G.mulVec ξ = normalizedL2On Q (Flat.qigramComb Q U ξ) ^ 2) ∧
    (G.det = 0 ↔ ∃ ξ : Vec d, ∑ a, ξ a ^ 2 = 1 ∧
      ∃ c : ℝ, ∀ x ∈ Q, ∑ a, ξ a * U a x = c) ∧
    ((∀ a x, x ∈ closure (cube (0 : Vec d) 0) → U a x = x a) →
      G = (ℓ ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    ((∑ a, eLpNorm (fun x ↦ U a x - x a) 2 (volume.restrict (cube (0 : Vec d) 0))) ≤
      ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)) →
      (∀ ξ : Vec d, ∑ a, ξ a ^ 2 = 1 → ℓ ^ 2 / 48 ≤ ξ ⬝ᵥ G.mulVec ξ) ∧
      (ℓ ^ 2 / 48) ^ d ≤ G.det) := by
  classical
  intro Q G
  have hr : 0 < ℓ / 2 := by positivity
  have hQopen : IsOpen Q := Metric.isOpen_ball
  have hQ0 : volume Q ≠ 0 := (Metric.measure_ball_pos volume x₀ hr).ne'
  have hQfinite : volume Q ≠ ⊤ := Flat.qigram_cube_volume_ne_top x₀ hr
  have hcont (a : Fin d) : ContinuousOn (U a) Q := (hU a).mono (hQ.trans subset_closure)
  have hLp (a : Fin d) : MemLp (U a) 2 (volume.restrict Q) := by
    let _ := Flat.qigram_isFinite hQfinite
    have hc := (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hU a)
    refine MemLp.of_bound ((hcont a).aestronglyMeasurable hQopen.measurableSet) C ?_
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with x hx
    exact hC x (subset_closure (hQ hx))
  refine ⟨fun ξ ↦ ?_, Flat.qigram_det_eq_zero_iff_of_continuousOn hQopen hQ0 hQfinite hLp hcont, ?_, ?_⟩
  · rw [normalizedL2On_sq]
    exact Flat.qigram_quad hQfinite hLp ξ
  · intro hcoord
    have hEq (a : Fin d) : Set.EqOn (U a) (fun x : Vec d ↦ x a) Q :=
      fun x hx ↦ hcoord a x (subset_closure (hQ hx))
    have havg (a : Fin d) : (⨍ x in Q, U a x) = ⨍ x in Q, x a :=
      setAverage_congr_fun hQopen.measurableSet (.of_forall (hEq a))
    have hosc (a : Fin d) (x : Vec d) (hx : x ∈ Q) :
        Flat.qigramOsc Q U a x = Flat.qigramOsc Q (fun a x ↦ x a) a x := by
      simp only [Flat.qigramOsc, hEq a hx, havg a]
    have hG : Flat.qigramMatrix Q U = Flat.qigramMatrix Q (fun a x ↦ x a) := by
      ext a b
      change (⨍ x in Q, Flat.qigramOsc Q U a x * Flat.qigramOsc Q U b x) =
        ⨍ x in Q, Flat.qigramOsc Q (fun a x ↦ x a) a x * Flat.qigramOsc Q (fun a x ↦ x a) b x
      exact setAverage_congr_fun hQopen.measurableSet (.of_forall fun x hx ↦ by
        rw [hosc a x hx, hosc b x hx])
    exact hG.trans (Flat.qigram_cube_matrix x₀ hℓ)
  · intro hS
    have hSQ : (∑ a, eLpNorm (fun x ↦ U a x - x a) 2 (volume.restrict Q)) ≤ _ :=
      (Finset.sum_le_sum fun _ _ ↦ eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hQ)).trans hS
    exact ⟨fun _ hξ ↦ Flat.qigram_quad_ge x₀ hℓ hSQ hξ, Flat.qigram_det_ge x₀ hℓ hSQ⟩

end

end QuenchedIntermittency.Provider
