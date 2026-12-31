module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Reinsert.StationaryMollification
import SpontaneousStochasticity.Compare.InterfaceInverse
import SpontaneousStochasticity.Energy.ComparisonInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The stationary inverse after mollifying a correction equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Interfaces.Compare CoarseObservables
open scoped ENNReal InnerProductSpace

/-- Apply the inverse to a potential field and its normalized solenoidal
flux after averaging with a probability kernel. The forcing is the difference
between the averaged flux and the clipped operator applied to the averaged
potential. Taking `p = 10` or `p = 4` gives the inverse step of
sections/05-contraction.tex:334–336 or :346. The common bound for
the inverse is given by the order-64 Euclidean projection norm. -/
theorem reinsertion_mollified_inverse
    {d : ℕ} {gamma cstar c1 : ℝ} (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ)
    (hblock : IsComparisonBlock gamma c1 h0)
    (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) (adjoint : Bool)
    (p : ℝ) (hp : 2 ≤ p) (hp64 : p ≤ 64)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (V J : Lp (HilbertVec d) 2 P.toMeasure)
    (hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hJ : J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)ᗮ) :
    let h := Blocks.blockWidth c1 gamma
    let hd := (cutoffABKModel P hP ν).shellPrefix.dimension
    let B := clippedComparisonSkew hd ψ
      (Blocks.normalizedUpperBlock P hP ν m h h0)
    let Vavg (ω : ShellSequence d) := ∫ y, shellRealization (⇑V) ω y ∂η
    let Javg (ω : ShellSequence d) := ∫ y, shellRealization (⇑J) ω y ∂η
    let H (ω : ShellSequence d) := Javg ω -
      HilbertVec.ofVec (matVecMul (1 + comparisonOrient adjoint (B ω 0)) (Vavg ω).toVec)
    MemLp H (ENNReal.ofReal p) P.toMeasure →
    MemLp Vavg (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm Vavg (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal ((4 / 3) * ‖EuclideanProjection.euclideanGradientProjection64 hd‖) *
          eLpNorm H (ENNReal.ofReal p) P.toMeasure := by
  intro h hd B Vavg Javg H hH
  obtain ⟨V₀, hV₀, hVpot⟩ := reinsertion_average_potential hP η V hV
  obtain ⟨J₀, hJ₀, hJsol⟩ := reinsertion_average_solenoidal hP η J hJ
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have hH₂ := hH.mono_exponent hp₂
  let H₀ := hH₂.toLp H
  have hH₀ : (H₀ : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] H := hH₂.coeFn_toLp
  have hsol : isComparisonStationarySolution P B 1 adjoint H₀ V₀ := by
    refine ⟨hVpot, fun W hW => ?_⟩
    have hz := ((shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).mem_orthogonal' J₀).mp
      hJsol W hW
    rw [L2.inner_def] at hz
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hH₀, hV₀, hJ₀] with ω hHω hVω hJω
    rw [hHω, hVω, hJω, one_smul]
    exact congrArg (fun w : HilbertVec d => ⟪w, W ω⟫_ℝ) (add_sub_cancel _ _)
  let C : ℝ → ℝ := fun _ => ‖EuclideanProjection.euclideanGradientProjection64 hd‖
  have hi := SpontaneousStochasticity.Compare.comparisonFieldIStmt_holds
    d gamma cstar c1 P hP ν m h0 hblock C (Energy.block_comparison_cz d hd) ψ hψ
  obtain ⟨hLp, hnorm, _⟩ := (hi adjoint p hp hp64 H₀ (hH.ae_eq hH₀.symm)).2 V₀ hsol
  refine ⟨hLp.ae_eq hV₀, ?_⟩
  rwa [eLpNorm_congr_ae hV₀, eLpNorm_congr_ae hH₀] at hnorm

end SpontaneousStochasticity.Reinsert
