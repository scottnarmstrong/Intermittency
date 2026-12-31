module

public import SpontaneousStochasticity.Flux.Sublinearity
public import SpontaneousStochasticity.Flux.Rescaling
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Strong convergence on the unit cube

The compact embedding is applied to the mean-zero Sobolev graph. On the
unit cube the stronger (L^p) seminorm controls the (L²) seminorm with
constant one.
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- Boundedness and weak convergence of the rescaled gradients imply strong
convergence of the centered potential in both exponents of Appendix A. -/
theorem tendsto_flux_centeredLp [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p)
    (T : H1CoerciveHilbertSpace (U := Q₀) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volumeMeasureOn Q₀))
    (hT : IsCompactOperator T)
    (hrep : ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z)
    (u : ℝ → H1MeanZeroFunction Q₀)
    (hb : ∃ M : ℝ, ∀ᶠ R in atTop, ‖(u R).gradToHilbertVectorL2‖ ≤ M)
    (hw : ∀ L : HilbertVectorL2 Q₀ →L[ℝ] ℝ,
      Tendsto (fun R => L (u R).gradToHilbertVectorL2) atTop (nhds 0)) :
    Tendsto (fun R => eLpNorm (u R).toH1Function.toFun (ENNReal.ofReal p)
      (volumeMeasureOn Q₀)) atTop (nhds 0) ∧
    Tendsto (fun R => eLpNorm (u R).toH1Function.toFun 2 (volumeMeasureOn Q₀))
      atTop (nhds 0) := by
  let z (R : ℝ) := (u R).toH1CoerciveHilbertSpace
  have haxis : Q₀ = axisCube (fun _ => -(1 / 2 : ℝ)) 1 := by
    unfold openCube axisCube
    congr 1
    funext i
    congr 1 <;> norm_num
  have hC : H1CoerciveEstimate Q₀ :=
    haxis.symm ▸ axisCubeMeanZeroCoerciveEstimate (fun _ : Fin d => -(1 / 2 : ℝ)) zero_lt_one
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : IsSeparable (volumeMeasureOn Q₀) := inferInstance
  let : SecondCountableTopology (ScalarL2 Q₀) := Lp.SecondCountableTopology
  let : SecondCountableTopology (HilbertVectorL2 Q₀) := Lp.SecondCountableTopology
  let : SecondCountableTopology (H1CoerciveHilbertAmbient (U := Q₀)) :=
    inferInstanceAs (SecondCountableTopology (WithLp 2 (ScalarL2 Q₀ × HilbertVectorL2 Q₀)))
  let : SecondCountableTopology (H1CoerciveHilbertSpace (U := Q₀)) :=
    inferInstanceAs (SecondCountableTopology
      (↥(h1CoerciveHilbertSubmodule (U := Q₀))))
  obtain ⟨M, hM⟩ := hb
  have h := tendsto_flux_centered_of_compactEmbedding hC T hT z
    (by simpa only [z, H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace] using hM)
    (fun L => by
      simpa only [z, H1MeanZeroFunction.H1CoerciveHilbert_gradient_toH1CoerciveHilbertSpace] using hw L)
  have he (R : ℝ) : (T (z R) : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] (u R).toH1Function.toFun := by
    have hh := hrep (z R)
    rw [show H1CoerciveHilbert.value (z R) = (u R).toScalarL2 from
      H1MeanZeroFunction.H1CoerciveHilbert_value_toH1CoerciveHilbertSpace _] at hh
    exact hh.trans (MemLp.coeFn_toLp (u R).toH1Function.memL2)
  have heLp (R : ℝ) : eLpNorm (u R).toH1Function.toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀) =
      ‖T (z R)‖ₑ := by
    rw [← eLpNorm_congr_ae (he R), Lp.enorm_def]
  have hpLim : Tendsto (fun R => eLpNorm (u R).toH1Function.toFun (ENNReal.ofReal p)
      (volumeMeasureOn Q₀)) atTop (nhds 0) := by
    simpa only [heLp, enorm_zero] using h.enorm
  refine ⟨hpLim, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpLim
    (fun _ => bot_le) (fun R => ?_)⟩
  have hexp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have hvol : volumeMeasureOn Q₀ Set.univ = 1 := by
    rw [volumeMeasureOn, Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_one]
    simp
  simpa only [hvol, ENNReal.one_rpow, mul_one] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp (u R).toH1Function.memL2.aestronglyMeasurable

end SpontaneousStochasticity.Flux
