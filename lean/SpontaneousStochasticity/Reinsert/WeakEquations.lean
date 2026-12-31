module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.H1.Algebra.H1Function
public import SpontaneousStochasticity.Interfaces.Perturb
import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.Sobolev.NegativeSobolev
import Homogenization.Ambient.BlockMatrix
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! # Subtracting the signed block equations before centering their loads -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Interfaces.Perturb
open scoped ENNReal

private theorem reinsertion_flux_memL2 {d : ℕ} {U : Set (Vec d)}
    {A : CoeffField d} (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (u : H1Function U) :
    MemVectorL2 U (fun x => matVecMul (A x) (u.grad x)) := by
  rw [MemVectorL2, memLp_pi_iff]
  intro i
  exact memLp_finsetSum (s := Finset.univ)
    (f := fun j x => A x i j * u.grad x j)
    (fun j _ => (hA i j).fun_mul (r := 2) (u.grad_memL2 j))

private theorem reinsertion_signed_flux_sub {d : ℕ} (A K : Mat d) (u v : Vec d) :
    matVecMul A (u - v) + matVecMul K u = matVecMul (A + K) u - matVecMul A v := by
  funext i
  simp only [matVecMul, Pi.add_apply, Pi.sub_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Subtracting the neutral equation from either signed block equation gives
the uncentered first-order divergence load of sections/05-contraction.tex:305.
For the negative orientation the input `K` is the negative skew increment. -/
theorem reinsertion_signed_correction_equation {d : ℕ} {U : Set (Vec d)}
    (A K : CoeffField d) (u v : H1Function U)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (hK : ∀ i j, MemLpOn U ∞ (fun x => K x i j))
    (hu : IsDivFormWeakSolutionOn (fun x => A x + K x) U u 0)
    (hv : IsDivFormWeakSolutionOn A U v 0) :
    IsDivFormWeakSolutionOn A U (u - v) (fun x => matVecMul (K x) (u.grad x)) := by
  intro φ
  let t := φ.toH1Function.grad
  have ht := φ.toH1Function.grad_memVectorL2
  have hAu := integrableOn_vecDot_of_memVectorL2
    (reinsertion_flux_memL2 hA (u - v)) ht
  have hK' := integrableOn_vecDot_of_memVectorL2 (reinsertion_flux_memL2 hK u) ht
  have hpos := integrableOn_vecDot_of_memVectorL2
    (reinsertion_flux_memL2 (A := fun x => A x + K x) (fun i j => (hA i j).add (hK i j)) u) ht
  have hneu := integrableOn_vecDot_of_memVectorL2 (reinsertion_flux_memL2 hA v) ht
  have he (x : Vec d) :
      vecDot (matVecMul (A x) ((u - v).grad x)) (t x) +
        vecDot (matVecMul (K x) (u.grad x)) (t x) =
      vecDot (matVecMul (A x + K x) (u.grad x)) (t x) -
        vecDot (matVecMul (A x) (v.grad x)) (t x) := by
    rw [H1Function.sub_grad, ← vecDot_add_left, reinsertion_signed_flux_sub]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hs := integral_congr_ae (Filter.Eventually.of_forall he :
    ∀ᵐ x ∂volume.restrict U, _)
  rw [integral_add hAu hK', integral_sub hpos hneu] at hs
  have h₁ := hu φ
  have h₀ := hv φ
  simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, neg_zero] at h₁ h₀
  change (∫ x in U, vecDot (matVecMul (A x + K x) (u.grad x)) (t x)) = 0 at h₁
  change (∫ x in U, vecDot (matVecMul (A x) (v.grad x)) (t x)) = 0 at h₀
  rw [h₁, h₀, sub_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

/-- The neutral equation for the even correction has the odd flux as its
load, as in sections/05-contraction.tex:305. -/
theorem reinsertion_even_correction_equation {d : ℕ} {U : Set (Vec d)}
    (A K : CoeffField d) (uPos uNeg u₀ : H1Function U)
    (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (hK : ∀ i j, MemLpOn U ∞ (fun x => K x i j))
    (hPos : IsDivFormWeakSolutionOn (fun x => A x + K x) U uPos 0)
    (hNeg : IsDivFormWeakSolutionOn (fun x => A x - K x) U uNeg 0)
    (h₀ : IsDivFormWeakSolutionOn A U u₀ 0) :
    let dp := uPos - u₀
    let dn := uNeg - u₀
    let w := (1 / 2 : ℝ) • (dp + dn)
    let v := (1 / 2 : ℝ) • (dp - dn)
    IsDivFormWeakSolutionOn A U w (fun x => matVecMul (K x) (v.grad x)) := by
  intro dp dn w v φ
  have hp := reinsertion_signed_correction_equation A K uPos u₀ hA hK hPos h₀ φ
  have hn := reinsertion_signed_correction_equation A (fun x => -K x) uNeg u₀ hA
    (fun i j => (hK i j).neg) (by simpa only [sub_eq_add_neg] using hNeg) h₀ φ
  let t := φ.toH1Function.grad
  let a (f : H1Function U) (x : Vec d) := vecDot (matVecMul (A x) (f.grad x)) (t x)
  let k (f : H1Function U) (x : Vec d) := vecDot (matVecMul (K x) (f.grad x)) (t x)
  have ia (f : H1Function U) : IntegrableOn (a f) U :=
    integrableOn_vecDot_of_memVectorL2 (reinsertion_flux_memL2 hA f) φ.toH1Function.grad_memVectorL2
  have ik (f : H1Function U) : IntegrableOn (k f) U :=
    integrableOn_vecDot_of_memVectorL2 (reinsertion_flux_memL2 hK f) φ.toH1Function.grad_memVectorL2
  have hpa : (∫ x in U, a dp x) = -∫ x in U, k uPos x := hp
  have hna : (∫ x in U, a dn x) = ∫ x in U, k uNeg x := by
    simpa only [neg_matVecMul, vecDot_neg_left, integral_neg, neg_neg] using hn
  have ha : a w = fun x => (1 / 2 : ℝ) * (a dp x + a dn x) := by
    funext x
    simp only [a, w, H1Function.smul_grad, H1Function.add_grad, matVecMul_smul,
      matVecMul_add, vecDot_smul_left, vecDot_add_left]
  have hk : k v = fun x => (1 / 2 : ℝ) * (k uPos x - k uNeg x) := by
    funext x
    dsimp only [k, v, dp, dn]
    simp only [H1Function.smul_grad, H1Function.sub_grad]
    simp only [sub_eq_add_neg, matVecMul_smul, matVecMul_add, matVecMul_neg,
      vecDot_smul_left, vecDot_add_left, vecDot_neg_left]
    ring
  change (∫ x in U, a w x) = -∫ x in U, k v x
  rw [ha, hk, integral_const_mul, integral_const_mul, integral_add (ia dp) (ia dn),
    integral_sub (ik uPos) (ik uNeg), hpa, hna]
  ring

private theorem reinsertion_centered_load_memL2 {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)]
    (H : Fin d → Fin d → W1pFunction U ∞) (u : H1Function U) :
    MemVectorL2 U (fun x => (u x - volumeAverage U u.toFun) • weakSkewColumnDivergence H x) := by
  rw [MemVectorL2, memLp_pi_iff]
  intro j
  have hu : MemLpOn U 2 (fun x => u x - volumeAverage U u.toFun) :=
    u.memL2.sub (memLp_const _)
  have hdiv : MemLpOn U ∞ (fun x => weakSkewColumnDivergence H x j) :=
    memLp_finsetSum (s := Finset.univ) (f := fun i x => (H i j).grad x i)
      (fun i _ => (H i j).gradMemLp i)
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hdiv.fun_mul (r := 2) hu

/-- Move a skew increment from the neutral operator to the cutoff load and
center both potentials on the testing domain. This is the common rewrite
for the signed and even equations at sections/05-contraction.tex:307–311.
Conditional on `l.skew.divergence`. -/
theorem reinsertion_center_correction_equation_cond (h_skew : skewDivergenceStmt)
    {d : ℕ} {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hU : isBoundedLipschitzDomain U)
    (A : CoeffField d) (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (K B : Fin d → Fin d → W1pFunction U ∞)
    (hK : ∀ᵐ x ∂volume.restrict U,
      Matrix.transpose (fun i j => K i j x : Mat d) = -(fun i j => K i j x : Mat d))
    (hB : ∀ᵐ x ∂volume.restrict U,
      Matrix.transpose (show Mat d from fun i j => B i j x) = -(show Mat d from fun i j => B i j x))
    (v w : H1Function U)
    (hw : IsDivFormWeakSolutionOn (fun x => A x + (show Mat d from fun i j => B i j x)) U w
      (fun x => matVecMul (fun i j => K i j x) (v.grad x))) :
    IsDivFormWeakSolutionOn A U w (fun x =>
      (v x - volumeAverage U v.toFun) • weakSkewColumnDivergence K x +
      (w x - volumeAverage U w.toFun) • weakSkewColumnDivergence B x) := by
  let F : Vec d → Vec d := fun x => (v x - volumeAverage U v.toFun) • weakSkewColumnDivergence K x
  have hF : MemVectorL2 U F := reinsertion_centered_load_memL2 K v
  have hv := (h_skew d U hU K hK (volumeAverage U v.toFun) v).1
  have hw' : IsDivFormWeakSolutionOn (fun x => A x + (show Mat d from fun i j => B i j x)) U w F := by
    intro φ
    have h := hw φ
    rw [hv φ] at h
    simpa only [F, vecDot_smul_left] using h
  exact ((h_skew d U hU B hB (volumeAverage U w.toFun) w).2 A F hA hF).mp hw'

/-- The two signed corrections and their even part satisfy the cutoff equations
with the loads in sections/05-contraction.tex:309–311. The same result applies
to the adjoint equations with both increments reversed.
Conditional on `l.skew.divergence`. -/
theorem reinsertion_cutoff_correction_equations_cond (h_skew : skewDivergenceStmt)
    {d : ℕ} {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hU : isBoundedLipschitzDomain U)
    (A : CoeffField d) (hA : ∀ i j, MemLpOn U ∞ (fun x => A x i j))
    (K B : Fin d → Fin d → W1pFunction U ∞)
    (hK : ∀ᵐ x ∂volume.restrict U,
      Matrix.transpose (fun i j => K i j x : Mat d) = -(fun i j => K i j x : Mat d))
    (hB : ∀ᵐ x ∂volume.restrict U,
      Matrix.transpose (fun i j => B i j x : Mat d) = -(fun i j => B i j x : Mat d))
    (uPos uNeg u₀ : H1Function U) :
    let k : CoeffField d := fun x i j => K i j x
    let a₀ : CoeffField d := fun x => A x + (show Mat d from fun i j => B i j x)
    IsDivFormWeakSolutionOn (fun x => a₀ x + k x) U uPos 0 →
    IsDivFormWeakSolutionOn (fun x => a₀ x - k x) U uNeg 0 →
    IsDivFormWeakSolutionOn a₀ U u₀ 0 →
    let dp := uPos - u₀
    let dn := uNeg - u₀
    let w := (1 / 2 : ℝ) • (dp + dn)
    let v := (1 / 2 : ℝ) • (dp - dn)
    let load (H : Fin d → Fin d → W1pFunction U ∞) (f : H1Function U) (x : Vec d) :=
      (f x - volumeAverage U f.toFun) • weakSkewColumnDivergence H x
    IsDivFormWeakSolutionOn A U dp (fun x => load K uPos x + load B dp x) ∧
    IsDivFormWeakSolutionOn A U dn (fun x => -load K uNeg x + load B dn x) ∧
    IsDivFormWeakSolutionOn A U w (fun x => load K v x + load B w x) := by
  intro k a₀ hp hn h₀ dp dn w v load
  have ha₀ : ∀ i j, MemLpOn U ∞ (fun x => a₀ x i j) :=
    fun i j => (hA i j).add (B i j).memLp
  have hk : ∀ i j, MemLpOn U ∞ (fun x => k x i j) := fun i j => (K i j).memLp
  let N (i j : Fin d) := NegativeSobolev.negW1pFunction (K i j)
  have hN : ∀ᵐ x ∂volume.restrict U,
      Matrix.transpose (fun i j => N i j x : Mat d) = -(fun i j => N i j x : Mat d) := by
    filter_upwards [hK] with x hx
    change (-(k x)).transpose = -(-(k x))
    rw [Matrix.transpose_neg, show (k x).transpose = -k x from hx]
  have hload (f : H1Function U) (x : Vec d) : load N f x = -load K f x := by
    have hdiv : weakSkewColumnDivergence N x = -weakSkewColumnDivergence K x := by
      funext j
      exact Finset.sum_neg_distrib (fun i => (K i j).grad x i)
    simp only [load, hdiv, smul_neg]
  have hPos := reinsertion_signed_correction_equation a₀ k uPos u₀ ha₀ hk hp h₀
  have hNeg := reinsertion_signed_correction_equation a₀ (fun x => -k x) uNeg u₀ ha₀
    (fun i j => (hk i j).neg) (by simpa only [sub_eq_add_neg] using hn) h₀
  have hEven := reinsertion_even_correction_equation a₀ k uPos uNeg u₀ ha₀ hk hp hn h₀
  have hNeg' : IsDivFormWeakSolutionOn A U dn (fun x => load N uNeg x + load B dn x) :=
    reinsertion_center_correction_equation_cond h_skew hU A hA N B hN hB uNeg dn hNeg
  exact ⟨reinsertion_center_correction_equation_cond h_skew hU A hA K B hK hB uPos dp hPos,
    by simpa only [hload] using hNeg',
    reinsertion_center_correction_equation_cond h_skew hU A hA K B hK hB v w hEven⟩

end SpontaneousStochasticity.Reinsert
