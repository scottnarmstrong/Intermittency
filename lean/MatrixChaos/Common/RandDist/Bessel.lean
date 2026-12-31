module

public import MatrixChaos.Common.Sobolev.Bessel.Kernel
public import MatrixChaos.Common.Sobolev.Basic.Dual
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Sobolev.Bessel.Parseval
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! The two-point Bessel estimate for a random matrix field localized by a test function. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A localized random field's squared dual Sobolev norm is bounded in expectation by its
two-point Bessel integral. Joint integrability of the weighted kernel justifies Fubini. -/
theorem lintegral_sobolevNegNorm_sq_le_bessel {s : ℝ} (hs : 0 < s)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {g : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ᵐ ω ∂P, ∀ i j,
      Integrable (fun x => χ x * g ω x i j) ∧ MemLp (fun x => χ x * g ω x i j) 2)
    (hkernel : Integrable (fun q : Ω × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (χ q.2.1 * χ q.2.2 * besselKernel d s (q.2.1 - q.2.2)) *
        frob (g q.1 q.2.1) (g q.1 q.2.2)) (P.prod volume)) :
    ∫⁻ ω, sobolevNegNorm s (fun Φ => funPairing (testMatrix (testSmul χ Φ)) (g ω)) ^ 2 ∂P ≤
      ENNReal.ofReal (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2) *
          ∫ ω, frob (g ω p.1) (g ω p.2) ∂P) := by
  let K (q : Ω × (Space d × Space d)) :=
    (χ q.2.1 * χ q.2.2 * besselKernel d s (q.2.1 - q.2.2)) *
      frob (g q.1 q.2.1) (g q.1 q.2.2)
  let A (ω : Ω) := ∫ p, K (ω, p)
  have heq : ∀ ω p, K (ω, p) =
      besselKernel d s (p.1 - p.2) * frob (χ p.1 • g ω p.1) (χ p.2 • g ω p.2) := by
    intro ω p
    have hscale : frob (χ p.1 • g ω p.1) (χ p.2 • g ω p.2) =
        χ p.1 * χ p.2 * frob (g ω p.1) (g ω p.2) := by
      simp only [frob_eq_sum_entries, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hscale]
    dsimp [K]
    ring
  have hbound : ∀ᵐ ω ∂P,
      sobolevNegNorm s (fun Φ => funPairing (testMatrix (testSmul χ Φ)) (g ω)) ^ 2 ≤
        ENNReal.ofReal (A ω) := by
    filter_upwards [hg] with ω hω
    let G (x : Space d) := χ x • g ω x
    have hG1 (i j : Fin d) : Integrable (fun x => G x i j) := (hω i j).1
    have hG2 (i j : Fin d) : MemLp (fun x => G x i j) 2 := (hω i j).2
    simp_rw [funPairing_testSmul]
    exact (sobolevNegNorm_funPairing_sq_le hs.le hG1 hG2).trans_eq
      ((lintegral_weight_fourier_sq_eq hs hG1 hG2).2.trans
        (congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ fun p => (heq ω p).symm))))
  have hnonneg : 0 ≤ᵐ[P] A := by
    filter_upwards [hg] with ω hω
    let G (x : Space d) := χ x • g ω x
    have hG1 (i j : Fin d) : Integrable (fun x => G x i j) := (hω i j).1
    have hG2 (i j : Fin d) : MemLp (fun x => G x i j) 2 := (hω i j).2
    dsimp [A]
    simp_rw [heq, frob_eq_sum_entries, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_besselKernel_sub_mul hs (hG2 i j) (hG2 i j))]
    exact Finset.sum_nonneg fun i _ => by
      rw [integral_finsetSum _ (fun j _ => integrable_besselKernel_sub_mul hs (hG2 i j) (hG2 i j))]
      exact Finset.sum_nonneg fun j _ =>
        (lintegral_weight_fourier_sq_eq_scalar (d := d) hs (hG1 i j) (hG2 i j)).1
  refine (lintegral_mono_ae hbound).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hkernel.integral_prod_left hnonneg]
  congr 1
  calc
    (∫ ω, A ω ∂P) = ∫ q, K q ∂(P.prod volume) := (integral_prod K hkernel).symm
    _ = ∫ p, ∫ ω, K (ω, p) ∂P := integral_prod_symm K hkernel
    _ = _ := by
      congr 1
      funext p
      change (∫ ω, (χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2)) *
        frob (g ω p.1) (g ω p.2) ∂P) = _
      rw [integral_const_mul]
