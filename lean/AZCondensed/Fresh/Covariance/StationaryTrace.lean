module

public import AZCondensed.Frozen.Defs.PointRangeDependence
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Fresh.Covariance.Trace
import AZCondensed.Fresh.Sums2.Harmonic
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Vanishing trace of stationary shell gradients -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Covariance

/-- A centred stationary zero-shell field with curl-free columns and the
prescribed skew divergence is almost surely traceless and has a
divergence-free transpose. -/
theorem ae_trace_eq_zero_and_div_transpose_of_shell_curl_div
    {d : ℕ} [NeZero d] (M : ABKModel d) (hrange : PointRangeDependence M)
    (F : ShellField d → Mat d)
    (h₂ : ∀ i j, MemLp (fun ω : ℤ → ShellField d ↦ F (ω 0) i j) 2 M.P.toMeasure)
    (hm : ∀ i j, AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ F (ω 0) i j) M.P.toMeasure)
    (h₀ : ∀ i j, (∫ ω : ℤ → ShellField d, F (ω 0) i j ∂M.P.toMeasure) = 0)
    (hpath : ∀ᵐ ω ∂M.P.toMeasure,
      let W (x : Vec d) := F (ShellField.translateSequence x ω 0)
      Continuous W ∧
      (∀ (i k l : Fin d) (ψ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ x, W x i l * euclideanCoordDeriv k ψ x) =
          ∫ x, W x k l * euclideanCoordDeriv i ψ x) ∧
      (∀ (l : Fin d) (ψ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∑ k, ∫ x, W x k l * euclideanCoordDeriv k ψ x) =
          -(∑ k, ∫ x, ω 0 x k l * euclideanCoordDeriv k ψ x))) :
    ∀ᵐ ω ∂M.P.toMeasure,
      let W (x : Vec d) := F (ShellField.translateSequence x ω 0)
      (∀ x, (W x).trace = 0) ∧
      ∀ (i : Fin d) (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∑ a, ∫ x, W x i a * euclideanCoordDeriv a ψ x) = 0 := by
  let μ := M.P.toMeasure
  let f (s : ShellField d) := (F s).trace
  have hf₂ : MemLp (fun ω ↦ f (ω 0)) 2 μ :=
    memLp_finsetSum _ fun i _ ↦ h₂ i i
  have hf₀ : (∫ ω, f (ω 0) ∂μ) = 0 := by
    simp only [f, Matrix.trace, Matrix.diag]
    rw [integral_finsetSum _ (fun i _ ↦ (h₂ i i).integrable (by norm_num))]
    simp only [h₀, Finset.sum_const_zero]
  have hfm (s : Finset (Fin d)) : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ ∑ i ∈ s, F (ω 0) i i) μ := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using aestronglyMeasurable_const
    | insert i s hi hs =>
      simp only [Finset.sum_insert hi]
      exact (hm i i).add hs
  have hc : ∀ᵐ ω ∂μ, Continuous (fun x ↦ f (ShellField.translateSequence x ω 0)) := by
    filter_upwards [hpath] with ω hw
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp hw.1)
  have hharm : ∀ᵐ ω ∂μ, ContDiff ℝ (2 : ℕ) (fun x ↦ f (ShellField.translateSequence x ω 0)) ∧
      ∀ x, euclideanCoordLaplacian (fun y ↦ f (ShellField.translateSequence y ω 0)) x = 0 := by
    filter_upwards [hpath, hc] with ω hw hcont
    have hh := isWeaklyHarmonicOn_trace_of_curl_div hw.1 (ω 0).skew_entry hw.2.1 hw.2.2
    have hs := contDiff_and_laplacian_eq_zero_of_continuous_weaklyHarmonic hcont hh
    exact ⟨hs.1.of_le (WithTop.coe_le_coe.mpr le_top), hs.2⟩
  have hzero := Sums2.ae_eq_zero_of_harmonic_translate M hrange f hf₂ (hfm Finset.univ) hf₀
    ⟨fun x ω ↦ f (ShellField.translateSequence x ω 0), fun _ ↦ .rfl, hharm⟩
  have hx (x : Vec d) : ∀ᵐ ω ∂μ, f (ShellField.translateSequence x ω 0) = 0 := by
    have mp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
      ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
    exact mp.quasiMeasurePreserving.ae hzero
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  let : Countable D := hDc.to_subtype
  filter_upwards [ae_all_iff.2 (fun x : D ↦ hx x), hc, hpath] with ω hd hcont hw
  dsimp only at hw ⊢
  have hz : ∀ x : Vec d, f (ShellField.translateSequence x ω 0) = 0 := by
    have hclosed : IsClosed {x : Vec d | f (ShellField.translateSequence x ω 0) = 0} :=
      isClosed_eq hcont continuous_const
    have hall := closure_minimal (show D ⊆ _ from fun x hx ↦ hd ⟨x, hx⟩) hclosed
    rw [hD.closure_eq] at hall
    exact fun _ ↦ hall (Set.mem_univ _)
  refine ⟨hz, fun i ψ hψ hψc ↦ ?_⟩
  simp_rw [fun a ↦ hw.2.1 i a a ψ hψ hψc]
  have hi (a : Fin d) : Integrable (fun x ↦ F (ShellField.translateSequence x ω 0) a a *
      euclideanCoordDeriv i ψ x) := by
    have ha : LocallyIntegrable (fun x ↦ F (ShellField.translateSequence x ω 0) a a) volume :=
      ((continuous_apply a).comp ((continuous_apply a).comp hw.1)).locallyIntegrable
    exact ha.integrable_smul_right_of_hasCompactSupport
      (contDiff_euclideanCoordDeriv hψ i).continuous (hasCompactSupport_euclideanCoordDeriv hψc i)
  rw [← integral_finsetSum _ (fun a _ ↦ hi a)]
  simp_rw [← Finset.sum_mul]
  change (∫ x, f (ShellField.translateSequence x ω 0) * euclideanCoordDeriv i ψ x) = 0
  simp only [hz, zero_mul, integral_zero]

end AZCondensed.Fresh.Covariance
