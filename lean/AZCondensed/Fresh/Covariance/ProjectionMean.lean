module

public import Algsuperdiff.Probability.StationaryProjection
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Centring of the stationary potential projection

The integral of a translated scalar stays constant. Its horizontal derivative
therefore has zero integral, and this identity passes to the closed potential
space.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Probability.Stationary

namespace AZCondensed.Fresh.Covariance

/-- Each coordinate of a stationary potential field has zero mean. -/
theorem integral_stationaryPotential_coord_eq_zero
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω]
    [VAddInvariantMeasure (Vec d) Ω μ]
    {F : Algsuperdiff.Probability.Stationary.VectorL2 d μ}
    (hF : F ∈ stationaryPotentialSubspace (μ := μ) (d := d)) (i : Fin d) :
    (∫ ω, vectorL2Coord (μ := μ) i F ω ∂μ) = 0 := by
  let c : Algsuperdiff.Probability.Stationary.ScalarL2 μ :=
    (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ ↦ 1)
  let L : Algsuperdiff.Probability.Stationary.ScalarL2 μ →L[ℝ] ℝ := innerSL ℝ c
  have hL (f : Algsuperdiff.Probability.Stationary.ScalarL2 μ) : L f = ∫ ω, f ω ∂μ := by
    change inner ℝ c f = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp] with ω hω
    change inner ℝ (c ω) (f ω) = _
    rw [show c ω = 1 from hω]
    simp
  have hlaw (x : Vec d) (f : Algsuperdiff.Probability.Stationary.ScalarL2 μ) :
      L (koopman x f) = L f := by
    rw [hL, hL]
    let mp := measurePreserving_const_vadd (μ := μ) x
    have hcomp : ⇑(koopman x f) =ᵐ[μ] fun ω ↦ f (x +ᵥ ω) :=
      Lp.coeFn_compMeasurePreserving f mp
    calc
      _ = ∫ ω, f (x +ᵥ ω) ∂μ := integral_congr_ae hcomp
      _ = _ := by
        have hm : AEStronglyMeasurable (⇑f) (μ.map (fun ω : Ω ↦ x +ᵥ ω)) := by
          rw [mp.map_eq]
          exact (Lp.memLp f).aestronglyMeasurable
        have he := integral_map mp.measurable.aemeasurable hm
        rw [mp.map_eq] at he
        exact he.symm
  have hclosed : IsClosed {G : Algsuperdiff.Probability.Stationary.VectorL2 d μ |
      L (vectorL2Coord i G) = 0} :=
    isClosed_eq (L.continuous.comp (vectorL2Coord i).continuous) continuous_const
  have hstrong : (↑(horizontalGradientRange (μ := μ) (d := d)) :
      Set (Algsuperdiff.Probability.Stationary.VectorL2 d μ)) ⊆
      {G | L (vectorL2Coord i G) = 0} := by
    rintro G ⟨f, hf⟩
    have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf i)
    have he : (fun t : ℝ ↦ L (koopman (t • (Pi.single i 1 : Vec d)) f)) = fun _ ↦ L f :=
      funext fun _ ↦ hlaw _ _
    change HasDerivAt (fun t : ℝ ↦ L (koopman (t • (Pi.single i 1 : Vec d)) f))
      (L (vectorL2Coord i G)) 0 at hd
    rw [he] at hd
    exact hd.unique (hasDerivAt_const (x := (0 : ℝ)) _)
  have he : L (vectorL2Coord i F) = 0 :=
    (closure_minimal hstrong hclosed) hF
  rw [hL] at he
  exact he

end AZCondensed.Fresh.Covariance
