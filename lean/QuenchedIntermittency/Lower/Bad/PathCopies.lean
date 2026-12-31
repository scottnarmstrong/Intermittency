module

public import QuenchedIntermittency.Lower.Bad.NestedGeometry
public import QuenchedIntermittency.Lower.Bad.Resampling
public import AnomalousScaling.Frozen.Defs.coeffField
import AnomalousScaling.Exports.CutoffP3
import IntermittentField.Exponents.Joining.WindowB.Agree
import AnomalousScaling.Model.Core.Facts

/-! # The joint copies along the path of a base cell

This instantiates the nested resampling, `sections/05-lower.tex:30`, with the rounded centres and
the paper's shell intervals.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- At each step of the deterministic base-cell path, the copy has the model
law and agrees at all observed cutoffs outside the replacement cube. -/
theorem qilowB_path_cutoff_resampling {d T : ℕ} (M : ABKModel d)
    (hrange : PointRangeDependence M) (L : ℤ) (Δ jd : ℕ) (z : Fin d → ℤ)
    (hj : 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2) (hΔ : jd + 20 ≤ Δ) :
    let a (t : Fin T) := lowScale L 0 Δ t.val
    let l (t : Fin T) := lowScale L 0 Δ (t.val + 1)
    let x := latticePt L z
    let W (t : Fin T) := closure (cube (latticePt (l t) (cellOf (l t) x)) (l t + 2))
    let Q (t : Fin T) := cube (latticePt (a t + 2)
      (cellOf (a t + 2) (latticePt (a t) (cellOf (a t) x)))) (a t + 2 + jd)
    ∃ μ : Measure ((ℤ → ShellField d) × (Fin T → ℤ → ShellField d)),
      IsProbabilityMeasure μ ∧ μ.map Prod.fst = M.P.toMeasure ∧
        iIndepFun (fun t q ↦ q.2 t) μ ∧
        (∀ t, μ.map (fun q ↦ q.2 t) = M.P.toMeasure) ∧
        ∀ᵐ q ∂μ, ∀ t, ∀ k ≤ l t + 2,
          Set.EqOn (coeffField M.nu k q.1) (coeffField M.nu k (q.2 t)) (W t \ Q t) := by
  intro a l x W Q
  let V (t : Fin T) := closure (cube (latticePt (a t) (cellOf (a t) x)) (a t + 2))
  have hs (t : Fin T) : l t = a t + Δ := by simp [a, l, lowScale, add_mul, add_assoc]
  have hscale (s t : Fin T) (hst : s < t) : l s ≤ a t := by
    have h : (s.val : ℤ) + 1 ≤ t.val := by exact_mod_cast (show s.val + 1 ≤ t.val from hst)
    simpa [a, l, lowScale] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg Δ : (0 : ℤ) ≤ Δ)
  have hsep (t : Fin T) (y : Vec d) (hy : y ∈ W t \ Q t) (v : Vec d) (hv : v ∈ V t) :
      Real.sqrt d * (3 : ℝ) ^ (a t + 2) ≤ Book.Ch02.vecNorm (y - v) := by
    have hg : a t + 2 + jd + 2 ≤ l t - 16 := by rw [hs]; omega
    exact (qilowB_replacement_geometry x (a t) (l t) jd hj hg).1 y hy.2 v hv
  have hnest (s t : Fin T) (h : s < t) : W s ⊆ V t := by
    obtain hlt | heq := lt_or_eq_of_le (hscale s t h)
    · exact qilowB_window_nested x hlt
    · simp [W, V, heq]
  obtain ⟨μ, hμ, hfst, hind, hsnd, hshell⟩ :=
    qilowB_nested_resampling M hrange (fun t ↦ a t + 2) (fun t ↦ l t + 2) W Q V
      (fun _ ↦ isClosed_closure.measurableSet.diff (cube_isDomain _ _).1.measurableSet)
      (fun _ ↦ isClosed_closure.measurableSet) hsep
      (fun s t h ↦ add_le_add_left (hscale s t h) 2) hnest
  have hgood := Cutoff.ae_lowerTailGood M
  have h₁ : ∀ᵐ q ∂μ, Cutoff.LowerTailGood q.1 := by
    have H := measurable_fst.quasiMeasurePreserving μ
    rw [hfst] at H
    exact H.ae hgood
  have h₂ : ∀ᵐ q ∂μ, ∀ t, Cutoff.LowerTailGood (q.2 t) :=
    ae_all_iff.2 fun t ↦ by
      have H := ((measurable_pi_apply t).comp
        (measurable_snd : Measurable (Prod.snd : ((ℤ → ShellField d) ×
          (Fin T → ℤ → ShellField d)) → (Fin T → ℤ → ShellField d)))).quasiMeasurePreserving μ
      change Measure.QuasiMeasurePreserving (fun q ↦ q.2 t) μ
        (μ.map (fun q ↦ q.2 t)) at H
      rw [hsnd t] at H
      exact H.ae hgood
  refine ⟨μ, hμ, hfst, hind, hsnd, ?_⟩
  filter_upwards [h₁, h₂, hshell] with q g₁ g₂ heq t k hk x hx
  exact IntermittentField.exjwin_coeff_eq_of_cutoff g₁ (g₂ t) k x
    fun j hj ↦ heq t j (hj.trans hk) hx


end QuenchedIntermittency
