module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Moments.Variance
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.addressCell
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.isEnergyMeasure_ae_eq
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.One.Blocks.Mean
import ScalarMultifractal.One.Doubling.Transfer
import ScalarMultifractal.One.Pair.CellDim
import ScalarMultifractal.One.Pair.Equal
import ScalarMultifractal.One.Value.OpenSets
import ScalarMultifractal.One.Value.Variance

/-! # One local dimension (Theorem 3.22)

Source: `sections/02-results.tex:295-308`, proof `sections/14b-one.tex`. The pair of local dimensions on the central
ninth is `(D₀, D₀)` (Steps 1–4, `One/Pair`), it passes to the cube (Step 6, `One/Doubling`), and the open sets and the
variance are in `One/Value` (Steps 5 and 7). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.22 (one local dimension), in the form. -/
theorem one_local_dimension (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γone : ℝ, 0 < γone ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γone →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ D0 : ℝ,
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          0 < energyMeasureOf s (μ ω) hA (cube 0 0) ∧
          (∀ᵐ x ∂energyMeasureOf s (μ ω) hA, x ∈ closure (cube 0 0) →
            lowerLocalDim (energyMeasureOf s (μ ω) hA) x = D0 ∧
            upperLocalDim (energyMeasureOf s (μ ω) hA) x = D0) ∧
          ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 → 0 < energyMeasureOf s (μ ω) hA V →
            IsExactDimensional ((energyMeasureOf s (μ ω) hA).restrict V) D0 ∧
            (∃ hne : (energyMeasureOf s (μ ω) hA).restrict V ≠ 0,
              lowerDimH ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              upperDimH ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              lowerDimP ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0 ∧
              upperDimP ((energyMeasureOf s (μ ω) hA).restrict V) hne = D0) ∧
            let P : Measure (Vec d) := (energyMeasureOf s (μ ω) hA V)⁻¹ •
              (energyMeasureOf s (μ ω) hA).restrict V
            let G : ℕ → Set (Vec d) := fun n ↦ {x | ∃ z : Fin d → ℤ,
              x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))}
            let X : ℕ → Vec d → ℝ := fun n x ↦
              @dite ℝ (x ∈ G n) (Classical.propDecidable _)
                (fun hx ↦ Real.log (P (addressCell n ⟨x, hx⟩)).toReal) (fun _ ↦ 0)
            (∀ n, P (G n)ᶜ = 0) ∧ (∀ n, MemLp (X n) 2 P) ∧
            Tendsto (fun n : ℕ ↦ variance (X n) P / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
  -- The parameter `κ` is not needed.
  have := hκ
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := One.Blocks.exists_isEnergyMeasure_posSemidef d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := One.Pair.exists_ae_localDim_eq d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := One.Doubling.exists_ae_localDims_mem d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  -- the number `D₀` belongs to one energy measure of the law, hence to all of them
  obtain ⟨μ₀, hμ₀, hA₀⟩ := H₁ γ hγ hle₁ M hM hrot
  obtain ⟨D0, hD0⟩ := H₂ γ hγ hle₂ M hM hrot μ₀ hμ₀ hA₀
  have hfull := H₃ γ hγ hle₃ M hM hrot μ₀ hμ₀ hA₀ {((D0 : EReal), (D0 : EReal))} (measurableSet_singleton _)
    ((by norm_num : (1 / 4 : ℝ≥0∞) ≤ 1).trans_eq ((measure_congr (eventuallyEqSet_univ.2
      (hD0.mono fun ω h ↦ h.mono fun x hx ↦ Prod.ext hx.1 hx.2))).trans measure_univ).symm)
  refine ⟨D0, fun μ hμ ↦ ?_⟩
  filter_upwards [hfull, H₄ γ hγ hle₄ M hM hrot μ hμ, isEnergyMeasure_ae_eq M 0 hμ₀ hμ] with ω h ⟨hA, hs⟩ heq
  have hτ : ∀ᵐ x ∂traceMeasure (μ ω) hA,
      lowerLocalDim (traceMeasure (μ ω) hA) x = D0 ∧ upperLocalDim (traceMeasure (μ ω) hA) x = D0 := by
    simp only [← heq]
    exact h.mono fun x hx ↦ ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  refine ⟨hA, fun s ↦ ⟨(hs s).2.2, ?_, fun V hV hVD hpos ↦ ?_⟩⟩
  · have hle := Dimension.Measures.energyMeasureOf_le_traceMeasure s hA
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le hle, (Measure.absolutelyContinuous_of_le hle).ae_le hτ]
      with x h1 h2 _
    rwa [h1.1, h1.2]
  · obtain ⟨hex, hdim⟩ := matrixMeasure_exactDim_open d (μ ω) hA (hs none).1 (cube 0 0) (cube_isDomain 0 0).1 subset_rfl
      D0 (hτ.mono fun _ hx _ ↦ hx) s V hV hVD hpos
    refine ⟨hex, hdim, ?_⟩
    let ρ := energyMeasureOf s (μ ω) hA
    let P : Measure (Vec d) := (ρ V)⁻¹ • ρ.restrict V
    have : IsProbabilityMeasure P := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ V)]⟩
    have hexP : IsExactDimensional P D0 := by
      have h1 := One.Pair.ae_localDims_smul (μ := ρ.restrict V) (ENNReal.inv_ne_zero.2 (measure_ne_top _ V))
        (ENNReal.inv_ne_top.2 hpos.ne')
      refine (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ V))).2 ?_
      filter_upwards [h1, hex] with x h1 h2
      exact ⟨(congrArg Prod.fst h1).trans h2.1, (congrArg Prod.snd h1).trans h2.2⟩
    refine variance_log_cells_of_exactDim d P V hV hVD ?_ (fun n z ↦ ?_) D0 hexP
    · simp [P, Measure.restrict_apply hV.measurableSet.compl]
    · have h0 := Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := V)) ((hs s).2.1 n z)
      simp only [P, Measure.smul_apply, smul_eq_mul]
      rw [h0, mul_zero]

end

end ScalarMultifractal.Provider
