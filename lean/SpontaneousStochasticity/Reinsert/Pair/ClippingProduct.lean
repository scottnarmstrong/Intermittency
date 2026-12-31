module

public import SpontaneousStochasticity.Reinsert.MollifiedProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The clipping product in the even mollified equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- Two first-order eighth moments give the fourth moment of the
clipping remainder in sections/05-contraction.tex:346. -/
theorem reinsertion_even_clipping_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ h₀ CA CW : ℝ} (hγ : 0 ≤ γ) (hh₀ : 1 ≤ h₀)
    (hCA : 0 ≤ CA) (hCW : 0 ≤ CW)
    (A : Ω → Mat d) (hA : Measurable A)
    (hAp : MemLp (fun ω => matrixFrobeniusNorm (A ω)) 8 μ)
    (hAn : eLpNorm (fun ω => matrixFrobeniusNorm (A ω)) 8 μ ≤
      ENNReal.ofReal (CA * Real.sqrt γ))
    (Wp Wm : Ω → HilbertVec d) (hWp : MemLp Wp 8 μ) (hWm : MemLp Wm 8 μ)
    (hWpn : eLpNorm Wp 8 μ ≤ ENNReal.ofReal (CW * Real.sqrt (γ * h₀)))
    (hWmn : eLpNorm Wm 8 μ ≤ ENNReal.ofReal (CW * Real.sqrt (γ * h₀))) :
    let W := (1 / 2 : ℝ) • (Wp + Wm)
    let R ω := matToHilbertOperator d (A ω) (W ω)
    MemLp R 4 μ ∧ eLpNorm R 4 μ ≤ ENNReal.ofReal (CA * CW * (γ * h₀)) := by
  intro W R
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hr : (8 : ℝ).HolderTriple 8 4 := by norm_num [Real.holderTriple_iff]
  let : ENNReal.HolderTriple 8 8 4 := by
    simpa only [ENNReal.ofReal_ofNat] using hr.ennrealOfReal
  have hW : MemLp W 8 μ := (hWp.add hWm).const_smul _
  have hx : 0 ≤ γ * h₀ := mul_nonneg hγ (zero_le_one.trans hh₀)
  have hWn : eLpNorm W 8 μ ≤ ENNReal.ofReal (CW * Real.sqrt (γ * h₀)) := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans (add_le_add hWpn hWmn)) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  obtain ⟨hRp, hRn⟩ :=
    reinsertion_mollified_matrix_moment (p := 8) (q := 8) (r := 4) hA.aestronglyMeasurable hAp hW
  have hroot := Real.sqrt_le_sqrt (le_mul_of_one_le_right hγ hh₀)
  refine ⟨hRp, hRn.trans ((mul_le_mul' hAn hWn).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (CA * Real.sqrt (γ * h₀)) * (CW * Real.sqrt (γ * h₀)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hCA) (by positivity)
    _ = _ := by
      rw [show (CA * Real.sqrt (γ * h₀)) * (CW * Real.sqrt (γ * h₀)) =
        CA * CW * (Real.sqrt (γ * h₀)) ^ 2 by ring, Real.sq_sqrt hx]

end SpontaneousStochasticity.Reinsert
