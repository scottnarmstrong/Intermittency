module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Frozen.one_local_dimension
import ScalarMultifractal.One.Blocks.Mean
import ScalarMultifractal.One.Blocks.Positive
import ScalarMultifractal.One.Diff.Limit.Conclude
import ScalarMultifractal.One.Diff.Limit.Rarely

/-! # Both slopes at one are the local dimension (Section 14.2, Step 9)

Source: `sections/14b-one.tex:580-592`. The set `S = {(D₀, D₀)}` carries the whole energy, so the quenched estimate
holds for `F_S`, and every law in `F_S` charges the points with the local dimensions `(D₀, D₀)`. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.One.Blocks ScalarMultifractal.One.Pair
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Limit

/-- The set `F_S` for `S = {(D₀, D₀)}` is closed, and its probability measures charge the points with the local
dimensions `(D₀, D₀)`. -/
private theorem commonSet_singleton {d : ℕ} [NeZero d] {Ω : Type*} {μ : Ω → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (D₀ : ℝ) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    (hZr : Z ⊆ range (fun ω ↦ dimRestrict {((D₀ : EReal), (D₀ : EReal))} (μ ω) (hμ ω))) (hZc : IsWeakSeqCompact Z)
    {s₀ J : ℕ} {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) :
    IsClosed {p : ProbabilityMeasure (Vec d) | (p : Measure (Vec d)) ∈ commonSet Z s₀ J K a} ∧
      ∀ p ∈ commonSet Z s₀ J K a, IsProbabilityMeasure p →
        p {x | localDims p x = ((D₀ : EReal), (D₀ : EReal))} ≠ 0 := by
  have hS := measurableSet_singleton ((D₀ : EReal), (D₀ : EReal))
  refine ⟨isClosed_commonSet hZc (hZr.trans ?_) (hZr.trans ?_) s₀ J K a, fun p hp _ h0 ↦ ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact posSemidef_dimRestrict (hμ ω) hS
  · rintro _ ⟨ω, rfl⟩ E hE
    exact dimRestrict_inter (hμ ω) hS hE isClosed_closure.measurableSet
      ((TwoLevel.chainA_cube_subset 0 (by norm_num)).trans subset_closure)
  · have h := le_measure_of_mem_commonSet hS (fun A hA ↦ by
      obtain ⟨ω, rfl⟩ := hZr hA
      exact ⟨_, hμ ω, rfl⟩) hK ha hp
    exact (ENNReal.ofReal_pos.2 (show 0 < a / (2 * K) by positivity)).not_ge (h.trans_eq h0)

/-- **Step 9.** The number `D₀` of the local dimensions is `d - μ'_±(1)`. -/
theorem exists_localDim_eq_slopes (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∃ D₀ : ℝ,
      (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < traceMeasure (μ ω) hA (cube 0 0) ∧ ∀ᵐ x ∂traceMeasure (μ ω) hA, x ∈ closure (cube 0 0) →
            lowerLocalDim (traceMeasure (μ ω) hA) x = D₀ ∧ upperLocalDim (traceMeasure (μ ω) hA) x = D₀) ∧
      ∀ (μe : ℝ → ℝ) (mplus mminus : ℝ), (∀ q ∈ Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (μe q)) →
        HasDerivWithinAt μe mplus (Ioi 1) 1 → HasDerivWithinAt μe mminus (Iio 1) 1 → mminus ≤ mplus →
        d - mplus = D₀ ∧ d - mminus = D₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := one_local_dimension d hd cstar hcstar (3 / 4) (by norm_num)
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_isEnergyMeasure_posSemidef d hd cstar hcstar
  obtain ⟨s₀, J, H, B, K, a, γ₃, hB, hK, ha, hγ₃, H₃⟩ := exists_ae_rarelyMissed d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_slopes_eq d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, H₅⟩ := exists_traceMeasure_eq_zero_le d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ (lt_min hγ₄ hγ₅)),
    fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  obtain ⟨D₀, hD⟩ := H₁ γ hγ hle₁ M hM hrot
  refine ⟨D₀, fun μ hμE ↦ (hD μ hμE).mono fun ω ⟨hA, h⟩ ↦ ⟨hA, (h none).1, (h none).2.1⟩,
    fun μe mplus mminus hμe hp hm hpm ↦ ?_⟩
  obtain ⟨μ, hμE, hμ⟩ := H₂ γ hγ hle₂ M hM hrot
  have hfull : ∀ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) =
      traceMeasure (μ ω) (hμ ω) (dimSet {((D₀ : EReal), (D₀ : EReal))} (μ ω) (hμ ω)) := by
    filter_upwards [hD μ hμE] with ω ⟨_, h⟩
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [(h none).2.1] with x hx
    refine ⟨fun h1 ↦ ⟨h1, ?_⟩, fun h1 ↦ h1.1⟩
    have h2 := hx (subset_closure (TwoLevel.chainA_cube_subset 0 (by norm_num) h1))
    exact Prod.ext h2.1 h2.2
  obtain ⟨Z, hZr, hZc, hrare⟩ := H₃ γ hγ hle₃ M hM hrot μ hμE hμ _ (measurableSet_singleton _)
    (ENNReal.half_le_self.trans_eq (lintegral_congr_ae hfull))
  obtain ⟨hcl, hmass⟩ := commonSet_singleton hμ D₀ hZr hZc (s₀ := s₀) (J := J) hK ha
  refine H₄ γ hγ hle₄ M hM hrot μe mplus mminus hμe hp hm hpm μ hμE hμ D₀ _ hcl hmass H B hB ?_
  have hex : ∃ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ≠ 0 := fun h ↦ by
    have h1 := H₅ γ hγ hle₅ M hM hrot μ hμE hμ
    rw [measure_congr (eventuallyEqSet_univ.2 (h.mono fun ω hω ↦ not_not.1 hω)), measure_univ] at h1
    norm_num at h1
  exact (hex.and_eventually hrare).mono fun ω h ↦ ⟨h.1, h.2 h.1⟩

end ScalarMultifractal.One.Diff.Limit
