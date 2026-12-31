module

public import SpontaneousStochasticity.Localexit.PoissonComparison
import IntermittentField.Inviscid.SSPort.Localexit.PoissonBarriers
public import SpontaneousStochasticity.Frozen.Defs.OpenCube

/-! # The Poisson comparator on the unit cube (Lemma 7.1(iii), `‖v̄‖_∞ ≤ 1/8`)

Comparison of the zero-trace solution of `-Δw = g`, `|g| ≤ 1`, with the barrier `1/8 - x₀²/2`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form SpontaneousStochasticity
open Algsuperdiff.Section5.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem ivpre_forced_neg {U : Set (Vec d)} {g : Vec d → ℝ} {u : H1Function U}
    (h : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U g u) :
    IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U (fun x ↦ -g x) (-u) := by
  refine ⟨h.1.neg, fun φ ↦ ?_⟩
  calc _ = ∫ x in U, -vecDot (matVecMul (1 : Mat d) (u.grad x)) (φ.toH1Function.grad x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [H1Function.neg_grad]
        simp only [vecDot, matVecMul, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    _ = -∫ x in U, g x * φ.toH1Function.toFun x := by rw [integral_neg, h.2 φ]
    _ = _ := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)

/-- The weak solution of `-Δw = g` with zero trace on the unit cube and `|g| ≤ 1` satisfies
`|w| ≤ 1/8` almost everywhere. -/
theorem ivpre_poisson_abs_le [NeZero d] {g : Vec d → ℝ} {w : H10Function (openCube (0 : Vec d) 1)}
    (hw : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube (0 : Vec d) 1) g w.toH1Function)
    (hg : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), |g x| ≤ 1) :
    ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), |w.toH1Function.toFun x| ≤ 1 / 8 := by
  have h1 := ivpre_poisson_le hw (hg.mono fun x hx ↦ (le_abs_self _).trans hx)
  have h2 := ivpre_poisson_le (w := -w) (g := fun x => -g x)
    (ivpre_forced_neg hw)
    (hg.mono fun x hx ↦ (neg_le_abs _).trans hx)
  filter_upwards [h1, h2] with x hx hy
  have e : (-w).toH1Function.toFun x = -w.toH1Function.toFun x := by
    change ((-1 : ℝ) • w.toH1Function).toFun x = _
    simp
  have hy' : -w.toH1Function.toFun x ≤ 1 / 8 := e ▸ hy
  exact abs_le.2 ⟨by linarith only [hy'], hx⟩

/-- The same for `-σΔw = g`: `σ|w| ≤ 1/8` almost everywhere. -/
theorem ivpre_poisson_smul_abs_le [NeZero d] {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ}
    {w : H10Function (openCube (0 : Vec d) 1)}
    (hw : IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) (openCube (0 : Vec d) 1) g
      w.toH1Function)
    (hg : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), |g x| ≤ 1) :
    ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), σ * |w.toH1Function.toFun x| ≤ 1 / 8 := by
  have h := ivpre_poisson_abs_le (w := σ • w) (g := g) ⟨hw.1, fun φ ↦ ?_⟩ hg
  · filter_upwards [h] with x hx
    have e : (σ • w).toH1Function.toFun x = σ * w.toH1Function.toFun x := rfl
    rwa [e, abs_mul, abs_of_pos hσ] at hx
  · rw [← hw.2 φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have e : (σ • w).toH1Function.grad x = σ • w.toH1Function.grad x := rfl
    show vecDot (matVecMul 1 ((σ • w).toH1Function.grad x)) _ = vecDot (matVecMul (σ • 1) _) _
    rw [e]
    simp only [matVecMul, vecDot, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

end IntermittentField
