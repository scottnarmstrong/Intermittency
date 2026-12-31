module

public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Distributional harmonicity of the trace

The column curl identities move one derivative in the tested Laplacian onto
the column-divergence pairing. The resulting Hessian contracts to zero with
the skew forcing.
-/

public section

open Homogenization MeasureTheory Matrix
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ}

private theorem integrable_entry_mul_secondDeriv {F : Vec d → Mat d} (hF : Continuous F)
    (i j a b : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ F x i j * euclideanCoordSecondDeriv a b φ x) := by
  have hc : Continuous (fun x ↦ F x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hF)
  exact (hc.mul (contDiff_euclideanCoordSecondDeriv hφ a b).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_euclideanCoordSecondDeriv hφc a b).mul_left

/-- A continuous matrix field with curl-free columns and with column divergence
opposite to that of a skew forcing has weakly harmonic trace. -/
theorem isWeaklyHarmonicOn_trace_of_curl_div
    {W J : Vec d → Mat d} (hW : Continuous W)
    (hskew : ∀ x i k, J x i k = -J x k i)
    (hcurl : ∀ (i k l : Fin d) (ψ : Vec d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, W x i l * euclideanCoordDeriv k ψ x) =
        ∫ x, W x k l * euclideanCoordDeriv i ψ x)
    (hdiv : ∀ (l : Fin d) (ψ : Vec d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∑ k, ∫ x, W x k l * euclideanCoordDeriv k ψ x) =
        -(∑ k, ∫ x, J x k l * euclideanCoordDeriv k ψ x)) :
    IsWeaklyHarmonicOn Set.univ (fun x ↦ (W x).trace) := by
  intro φ hφ hc _
  simp only [Measure.restrict_univ, Matrix.trace, Matrix.diag, Finset.sum_mul]
  have hw (i a b : Fin d) : Integrable (fun x ↦ W x i i * euclideanCoordSecondDeriv a b φ x) :=
    integrable_entry_mul_secondDeriv hW i i a b hφ hc
  change (∫ x, ∑ i, W x i i * (∑ k, euclideanCoordSecondDeriv k k φ x)) = 0
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hw i k k)]
  simp_rw [integral_finsetSum _ (fun k _ ↦ hw _ k k)]
  have he (i k : Fin d) : (∫ x, W x i i * euclideanCoordSecondDeriv k k φ x) =
      ∫ x, W x k i * euclideanCoordSecondDeriv i k φ x := by
    have h := hcurl i k i (euclideanCoordDeriv k φ)
      (contDiff_euclideanCoordDeriv hφ k) (hasCompactSupport_euclideanCoordDeriv hc k)
    change (∫ x, W x i i * euclideanCoordSecondDeriv k k φ x) =
      ∫ x, W x k i * euclideanCoordSecondDeriv k i φ x at h
    rw [euclideanCoordSecondDeriv_comm_fun hφ k i] at h
    exact h
  simp_rw [he]
  have hd (i : Fin d) : (∑ k, ∫ x, W x k i * euclideanCoordSecondDeriv i k φ x) =
      -(∑ k, ∫ x, J x k i * euclideanCoordSecondDeriv i k φ x) :=
    hdiv i (euclideanCoordDeriv i φ)
      (contDiff_euclideanCoordDeriv hφ i) (hasCompactSupport_euclideanCoordDeriv hc i)
  simp_rw [hd]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  let a (i k : Fin d) := ∫ x, J x k i * euclideanCoordSecondDeriv i k φ x
  have ha (i k : Fin d) : a i k = -a k i := by
    dsimp only [a]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [hskew x k i, neg_mul, euclideanCoordSecondDeriv_comm_fun hφ i k]
  change ∑ i, ∑ k, a i k = 0
  have hz : (∑ i, ∑ k, a i k) = -(∑ i, ∑ k, a i k) := by
    calc
      _ = ∑ i, ∑ k, -a k i := by simp_rw [← ha]
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith only [hz]

/-- Weyl's lemma identifies a continuous weakly harmonic function on the
whole space with a smooth harmonic function everywhere. -/
theorem contDiff_and_laplacian_eq_zero_of_continuous_weaklyHarmonic [NeZero d]
    {u : Vec d → ℝ} (hu : Continuous u) (hh : IsWeaklyHarmonicOn Set.univ u) :
    ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x, euclideanCoordLaplacian u x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨v, hvc, hveq, hvl⟩ := exists_contDiff_ae_eq_of_isWeaklyHarmonicOn
    (V := Set.univ) isOpen_univ (r := 1) one_pos (fun _ _ ↦ Set.subset_univ _)
    hu.locallyIntegrable hh
  have hEq : v = u := Measure.eq_of_ae_eq (hveq.mono fun _ h ↦ h (Set.mem_univ _)) hvc.continuous hu
  subst v
  exact ⟨hvc, fun x ↦ hvl x (Set.mem_univ _)⟩

end AZCondensed.Fresh.Covariance
