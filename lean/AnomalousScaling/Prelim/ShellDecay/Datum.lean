module

public import Homogenization.Sobolev.W1p.Definitions
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import Homogenization.Sobolev.W1p.BasicLemmas
import Homogenization.Sobolev.Foundations.CubePoisson.Solver
import Homogenization.Sobolev.Foundations.AxisCube

/-!
# Scalar divergence of a localized shell forcing

The weak divergence of the vector datum in (e.pre.decay) is bounded
and vanishes on each open set where the vector datum vanishes.
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace AnomalousScaling.Prelim.ShellDecay

/-- Convert the divergence forcing to the scalar Poisson datum used in the local
estimate, retaining its support on open subsets. -/
theorem shellForcing_scalarDivergence {d : ℕ} [NeZero d] {W : Set (Vec d)}
    (hW : IsOpenBoundedConvexDomain W) (u : H10Function W)
    (G : Fin d → W1pFunction W ∞) {χ : ℝ}
    (hG : ∀ᵐ x ∂volume.restrict W,
      ∀ i, ∀ j, |(G i).grad x j| ≤ χ)
    (heq : ∀ φ : H10Function W,
      ∫ x in W, vecDot (u.grad x) (φ.grad x) =
        -(∫ x in W, vecDot (fun i => (G i).toFun x) (φ.grad x))) :
    ∃ f : Vec d → ℝ, MemScalarL2 W f ∧
      (∀ᵐ x ∂volume.restrict W, |f x| ≤ (d : ℝ) * χ) ∧
      WeakPoissonEquationOn W u.toH1Function f ∧
      ∀ V, IsOpen V → V ⊆ W →
        (∀ᵐ x ∂volume.restrict V, ∀ i, (G i).toFun x = 0) →
        ∀ᵐ x ∂volume.restrict V, f x = 0 := by
  let _ : IsFiniteMeasure (volume.restrict W) := hW.isFiniteMeasure_restrict_volume
  let f : Vec d → ℝ := fun x => ∑ i : Fin d, (G i).grad x i
  have hL : ∀ i : Fin d, MemScalarL2 W (fun x => (G i).grad x i) := fun i =>
    MemLp.of_bound ((G i).gradMemLp i).aestronglyMeasurable χ
      (hG.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx i i)
  have hG₂ : ∀ i : Fin d, MemScalarL2 W (G i).toFun := fun i =>
    (G i).memLp.mono_exponent (by simp)
  have hf : MemScalarL2 W f := memLp_finsetSum Finset.univ fun i _ => hL i
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · filter_upwards [hG] with x hx
    calc
      |f x| ≤ ∑ i : Fin d, |(G i).grad x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, χ := Finset.sum_le_sum fun i _ => hx i i
      _ = _ := by simp
  · intro φ hφ hc hs
    let ψ := H10Function.ofContDiff hW.isOpen (hφ.of_le (by simp)) hc hs
    have htest := heq ψ
    change (∫ x in W, vecDot (u.grad x) (euclideanGradient φ x)) = _ at htest
    change (∫ x in W, vecDot (u.grad x) (euclideanGradient φ x)) = _
    rw [htest]
    change -(∫ x in W, ∑ i : Fin d, (G i).toFun x * ψ.grad x i) =
      ∫ x in W, f x * φ x
    simp only [f, Finset.sum_mul]
    rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
    · apply Finset.sum_congr rfl
      intro i _
      have h := (G i).hasWeakGradient i φ hφ hc hs
      exact neg_eq_iff_eq_neg.mpr h
    · intro i _
      exact (hL i).integrable_mul (ψ.toH1Function.memL2)
    · intro i _
      exact (hG₂ i).integrable_mul (ψ.toH1Function.gradMemL2 i)
  · intro V hV hVW hz
    have hzero (i : Fin d) : (fun x => (G i).grad x i) =ᵐ[volume.restrict V] 0 := by
      have hh := ((G i).hasWeakGradient i).restrict hV hVW
      have hweak : HasWeakPartialDerivOn V i (G i).toFun 0 := by
        intro φ hφ hc hs
        rw [show (∫ x in V, (G i).toFun x * fderiv ℝ φ x (basisVec i)) = 0 from
          calc
            _ = ∫ _x in V, (0 : ℝ) := integral_congr_ae (hz.mono fun x hx => by simp [hx i])
            _ = _ := integral_zero _ _]
        simp
      exact HasWeakPartialDerivOn.ae_eq hV
        (locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLpOn_mono hVW (hL i)).locallyIntegrable one_le_two))
        locallyIntegrableOn_zero hh hweak
    filter_upwards [ae_all_iff.2 hzero] with x hx
    simp [f, show ∀ i : Fin d, (G i).grad x i = 0 from hx]

end AnomalousScaling.Prelim.ShellDecay
