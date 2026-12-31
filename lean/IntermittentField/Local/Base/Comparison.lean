module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.LocalStability.Reg.HarmonicComparison

/-!
# Energy, weak solutions, and oscillation for local comparisons

The constant skew shift and the scalar symmetric part used in §8.1 (source lines 3–14 of
`sections/05-dissipation.tex`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- A field with symmetric part `ν I` has energy density `ν |F|²`. -/
theorem localBase_energy_eq {U : Set (Vec d)} {a : CoeffField d} {ν : ℝ}
    (hsym : ∀ᵐ p ∂volume.restrict U, symmPart (a p) = ν • (1 : Mat d)) (F : Vec d → Vec d) :
    (fun p ↦ vecDot (F p) (matVecMul (a p) (F p))) =ᵐ[volume.restrict U]
      fun p ↦ ν * vecNormSq (F p) := by
  filter_upwards [hsym] with p hp
  rw [← vecDot_matVecMul_symmPart, hp]
  change vecDot (F p) ((ν • (1 : Mat d)).mulVec (F p)) = ν * vecNormSq (F p)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecDot_smul_right]
  rfl

/-- The homogeneous weak equation with constant diffusivity `σ > 0` is the identity-field equation. -/
theorem localBase_isDivFormWeakSolutionOn_smul_iff {U : Set (Vec d)} {σ : ℝ} (hσ : 0 < σ)
    (v : H1Function U) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U v 0 ↔
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U v 0 := by
  unfold IsDivFormWeakSolutionOn
  refine forall_congr' fun φ ↦ ?_
  have hflux : (fun p ↦ vecDot (matVecMul (σ • (1 : Mat d)) (v.grad p)) (φ.toH1Function.grad p)) =
      fun p ↦ σ * vecDot (matVecMul (1 : Mat d) (v.grad p)) (φ.toH1Function.grad p) := by
    funext p
    rw [smul_matVecMul, vecDot_smul_left]
  rw [hflux, integral_const_mul]
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, mul_eq_zero]
  exact or_iff_right hσ.ne'

/-- Weak harmonicity is the homogeneous weak equation with identity coefficient. -/
theorem localBase_isWeaklyHarmonicOn_iff {U : Set (Vec d)} (v : H1Function U) :
    Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn U v ↔
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U v 0 := by
  rw [Algsuperdiff.Section4.Provider.Schauder.isDivFormWeakSolutionOn_one_iff]
  simp only [IsWeaklyHarmonicOn, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]

/-- Subtracting a constant skew matrix preserves the homogeneous weak equation. -/
theorem localBase_solution_sub_skew {U : Set (Vec d)} {a : CoeffField d} {H : Mat d}
    (hH : matTranspose H = -H) (w : H1Function U) :
    IsDivFormWeakSolutionOn (fun p ↦ a p - H) U w 0 ↔ IsDivFormWeakSolutionOn a U w 0 :=
  Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_sub_const_of_skew_iff hH


end IntermittentField
