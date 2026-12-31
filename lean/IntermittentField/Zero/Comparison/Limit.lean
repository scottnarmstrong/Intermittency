module

public import IntermittentField.Zero.Comparison.Energy
public import IntermittentField.Zero.Comparison.CellMatrix
public import IntermittentField.Zero.Comparison.Moment

/-! # The `L^q` moments of `δ(ν)` tend to zero as `ν ↓ 0` (09:1, 09:4)

The cell matrices and the energy tensors of finitely many cells of `□_m` converge in every `L^p(ℙ)`
as `ν ↓ 0` (`tendsto_cubeMatrix_inviscidCellMatrix`, `exists_isEnergyMeasure` and
`isEnergyMeasure_properties`), so does their maximum `δ(ν)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace IntermittentField

variable {d : ℕ}

/-- `δ(ν)` is a.e. measurable if the cell errors are. -/
theorem zcomp_aemeasurable_delta [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) (ν : {v : ℝ // 0 < v})
    (hB : ∀ s ∈ S, AEMeasurable (zcomp_errB m s ν) M.P.toMeasure)
    (hY : ∀ s ∈ S, AEMeasurable (zcomp_errY M m μ s ν) M.P.toMeasure) :
    AEMeasurable (zcomp_delta M m μ S ν) M.P.toMeasure := by
  have h : AEMeasurable (fun ω ↦ S.sup fun s ↦
      (zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω).toNNReal) M.P.toMeasure := by
    have := Finset.sup_induction (s := S)
      (f := fun s ω ↦ (zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω).toNNReal)
      (p := fun g : (ℤ → ShellField d) → ℝ≥0 ↦ AEMeasurable g M.P.toMeasure)
      aemeasurable_const (fun _ h₁ _ h₂ ↦ h₁.sup h₂)
      fun s hs ↦ (((hB s hs).add (hY s hs)).real_toNNReal)
    convert this using 1
    ext ω
    simp only [Finset.sup_apply]
  exact (NNReal.continuous_coe.measurable.comp_aemeasurable h)

/-- `δ(ν)` is a.e. measurable for cells of `□_m` (the cell matrices and the energy tensors are). -/
theorem zcomp_aemeasurable_delta_all (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
      ∀ S : Finset (ℤ × (Fin d → ℤ)), (∀ s ∈ S, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 m) →
      ∀ ν : {v : ℝ // 0 < v}, AEMeasurable (zcomp_delta M m μ S ν) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := zcomp_tendsto_errB d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot m μ hμ S hS ν ↦ ?_⟩
  exact zcomp_aemeasurable_delta M m μ S ν
    (fun s hs ↦ (H γ hγ hle M hM hrot m s.1 s.2 (hS s hs)).1 ν)
    (fun s hs ↦ (zcomp_measurable_errY M m μ hμ.2.1 s (hS s hs) ν).aemeasurable)

/-- **The `L^q` moments of `δ(ν)` tend to `0`** (09:4): for finitely many cells of `□_m` and
`q ≥ 1`, `E δ(ν)^q → 0` as `ν ↓ 0`. -/
theorem zcomp_tendsto_delta (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
      ∀ S : Finset (ℤ × (Fin d → ℤ)), (∀ s ∈ S, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 m) →
      ∀ q : ℝ, 1 ≤ q → Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        ∫⁻ ω, ENNReal.ofReal (zcomp_delta M m μ S ν ω ^ q) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := zcomp_tendsto_errY d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcomp_tendsto_errB d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot m μ hμ S hS q hq ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hY := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot m μ hμ
  have hB := H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot m
  have hmeasY : ∀ (s : ℤ × (Fin d → ℤ)) (ν : {v : ℝ // 0 < v}), s ∈ S →
      AEMeasurable (zcomp_errY M m μ s ν) M.P.toMeasure := fun s ν hs ↦
    (zcomp_measurable_errY M m μ hμ.2.1 s (hS s hs) ν).aemeasurable
  have hbound : ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (zcomp_delta M m μ S ν ω ^ q)
        ∂M.P.toMeasure ≤ ∑ s ∈ S, (2 : ℝ≥0∞) ^ (q - 1) *
        (∫⁻ ω, ENNReal.ofReal (zcomp_errB m s ν ω ^ q) ∂M.P.toMeasure +
          ∫⁻ ω, ENNReal.ofReal (zcomp_errY M m μ s ν ω ^ q) ∂M.P.toMeasure) := fun ν ↦
    zcomp_lintegral_delta_le M m μ S ν hq
      (fun s hs ↦ (hB s.1 s.2 (hS s hs)).1 ν) (fun s hs ↦ hmeasY s ν hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
  have hsum : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∑ s ∈ S, (2 : ℝ≥0∞) ^ (q - 1) *
      (∫⁻ ω, ENNReal.ofReal (zcomp_errB m s ν ω ^ q) ∂M.P.toMeasure +
        ∫⁻ ω, ENNReal.ofReal (zcomp_errY M m μ s ν ω ^ q) ∂M.P.toMeasure))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (∑ s ∈ S, (2 : ℝ≥0∞) ^ (q - 1) * (0 + 0))) := by
    refine tendsto_finsetSum _ fun s hs ↦ ENNReal.Tendsto.const_mul
      (((hB s.1 s.2 (hS s hs)).2 q hq0).add (hY s.1 s.2 (hS s hs) q hq0)) (Or.inr
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top))
  simpa using hsum

end IntermittentField
