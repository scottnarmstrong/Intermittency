module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg

import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.PathMoments.Law.Compare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ScalarMultifractal.Paths.Fixed.Maximal

/-!
# The three moments of the path and their averages over the slopes

Steps 1 and 2 of the proof of Theorem 3.20 (`sections/12-paths.tex:38-40`): bounds for `S^L_p` from above and for
`S^L_p` and `D^L_p` from below, uniform in the slope, give two-sided bounds for `S^L_p`, `S^{L,*}_p`, `D^L_p` and for
their averages over the slopes, with a constant which depends only on `p`.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Paths.Fixed

/-- A bound which holds for all unit slopes holds for the average over the slopes. -/
private theorem average_mem_Icc {d : ℕ} (hd : 0 < d) {F : Vec d → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → a ≤ F ξ ∧ F ξ ≤ b) :
    a ≤ ∫⁻ ξ, F (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d ∧
      ∫⁻ ξ, F (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂sphereProb d ≤ b := by
  have : IsProbabilityMeasure (sphereProb d) := Dimension.isProbabilityMeasure_sphereProb hd
  have h' := fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
    h (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) (by simp [Book.Ch02.vecNorm])
  exact ⟨(by simp : a = ∫⁻ _, a ∂sphereProb d).trans_le (lintegral_mono fun ξ ↦ (h' ξ).1),
    (lintegral_mono fun ξ ↦ (h' ξ).2).trans_eq (by simp)⟩

/-- **The three moments and their averages between the same bounds**, up to a constant which depends only on `p`. -/
theorem exists_forall_lagMoments_bounds {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), 0 < cstar →
      ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (m n : ℤ) (a b : ℝ≥0∞),
      (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → a ≤ lagStructureFn M hd hγ p m n ξ ∧
        a ≤ lagDissipationFn M hd hγ p m n ξ ∧ lagStructureFn M hd hγ p m n ξ ≤ b) →
      ∀ i : Fin 3,
        (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          a ≤ ![lagStructureFn M hd hγ p m n ξ, lagMaxStructureFn M hd hγ p m n ξ,
            lagDissipationFn M hd hγ p m n ξ] i ∧
          ![lagStructureFn M hd hγ p m n ξ, lagMaxStructureFn M hd hγ p m n ξ,
            lagDissipationFn M hd hγ p m n ξ] i ≤ ENNReal.ofReal K * b) ∧
        a ≤ ![lagStructureFnAvg M hd hγ p m n, lagMaxStructureFnAvg M hd hγ p m n,
          lagDissipationFnAvg M hd hγ p m n] i ∧
        ![lagStructureFnAvg M hd hγ p m n, lagMaxStructureFnAvg M hd hγ p m n,
          lagDissipationFnAvg M hd hγ p m n] i ≤ ENNReal.ofReal K * b := by
  have hp1 : 0 < p - 1 := by linarith
  set C : ℝ := 2 ^ p * p / (p - 1) with hC
  set D : ℝ := (2 * p) ^ (p / 2) with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + C + D * C, by nlinarith only [hC0, mul_nonneg hD0 hC0], ?_⟩
  intro d hd γ cstar hγ hc M hM m n a b h
  have h1 : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → lagMaxStructureFn M hd hγ p m n ξ ≤ ENNReal.ofReal C * b :=
    fun ξ hξ ↦ (lagMaxStructureFn_le M hd hγ hM hc (by linarith) m n ξ hξ).trans (mul_le_mul' le_rfl (h ξ hξ).2.2)
  have h2 : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagDissipationFn M hd hγ p m n ξ ≤ ENNReal.ofReal (D * C) * b := fun ξ hξ ↦ by
    rw [ENNReal.ofReal_mul hD0, mul_assoc]
    exact (PathMoments.ljmom_lagDissipationFn_le_max M hd hγ hM hc hp m n ξ hξ).trans (mul_le_mul' le_rfl (h1 ξ hξ))
  have hK : ∀ x : ℝ, x ≤ 1 + C + D * C → ENNReal.ofReal x * b ≤ ENNReal.ofReal (1 + C + D * C) * b :=
    fun x hx ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal hx) le_rfl
  have hDC : 0 ≤ D * C := mul_nonneg hD0 hC0
  have H0 : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → a ≤ lagStructureFn M hd hγ p m n ξ ∧
      lagStructureFn M hd hγ p m n ξ ≤ ENNReal.ofReal (1 + C + D * C) * b := fun ξ hξ ↦
    ⟨(h ξ hξ).1, (h ξ hξ).2.2.trans ((by simp : b = ENNReal.ofReal 1 * b).trans_le (hK 1 (by linarith)))⟩
  have H1 : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → a ≤ lagMaxStructureFn M hd hγ p m n ξ ∧
      lagMaxStructureFn M hd hγ p m n ξ ≤ ENNReal.ofReal (1 + C + D * C) * b := fun ξ hξ ↦
    ⟨(h ξ hξ).1.trans (PathMoments.ljmom_lagStructureFn_le_max M hd hγ (by linarith) m n ξ),
      (h1 ξ hξ).trans (hK C (by linarith))⟩
  have H2 : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → a ≤ lagDissipationFn M hd hγ p m n ξ ∧
      lagDissipationFn M hd hγ p m n ξ ≤ ENNReal.ofReal (1 + C + D * C) * b := fun ξ hξ ↦
    ⟨(h ξ hξ).2.1, (h2 ξ hξ).trans (hK _ (by linarith))⟩
  intro i
  fin_cases i
  · exact ⟨H0, average_mem_Icc (by omega) H0⟩
  · exact ⟨H1, average_mem_Icc (by omega) H1⟩
  · exact ⟨H2, average_mem_Icc (by omega) H2⟩

/-- **The three moments and their averages along a sequence**: the constant is absorbed by the powers of the depth. -/
theorem eventually_lagMoments_bounds {d : ℕ} (hd : 2 ≤ d) {γ cstar p : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar)
    (hp : 2 ≤ p) {M : ℕ → ABKModel d} (hM : ∀ k, IsShellModel (M k) γ cstar) {m n : ℕ → ℤ}
    (hmn : Tendsto (fun k ↦ m k - n k) atTop atTop) {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      0 < lagStructureFn (M k) hd hγ p (m k) (n k) ξ ∧
      0 < lagDissipationFn (M k) hd hγ p (m k) (n k) ξ ∧
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
        lagStructureFn (M k) hd hγ p (m k) (n k) ξ ∧
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
        lagDissipationFn (M k) hd hγ p (m k) (n k) ξ ∧
      lagStructureFn (M k) hd hγ p (m k) (n k) ξ ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε) * ((m k - n k : ℤ) : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i : Fin 3,
      (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
          ![lagStructureFn (M k) hd hγ p (m k) (n k) ξ, lagMaxStructureFn (M k) hd hγ p (m k) (n k) ξ,
            lagDissipationFn (M k) hd hγ p (m k) (n k) ξ] i ∧
        ![lagStructureFn (M k) hd hγ p (m k) (n k) ξ, lagMaxStructureFn (M k) hd hγ p (m k) (n k) ξ,
            lagDissipationFn (M k) hd hγ p (m k) (n k) ξ] i ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε) * ((m k - n k : ℤ) : ℝ)))) ∧
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
        ![lagStructureFnAvg (M k) hd hγ p (m k) (n k), lagMaxStructureFnAvg (M k) hd hγ p (m k) (n k),
          lagDissipationFnAvg (M k) hd hγ p (m k) (n k)] i ∧
      ![lagStructureFnAvg (M k) hd hγ p (m k) (n k), lagMaxStructureFnAvg (M k) hd hγ p (m k) (n k),
          lagDissipationFnAvg (M k) hd hγ p (m k) (n k)] i ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε) * ((m k - n k : ℤ) : ℝ))) := by
  obtain ⟨K, hK1, HK⟩ := exists_forall_lagMoments_bounds hp
  have hN : Tendsto (fun k ↦ ((m k - n k : ℤ) : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp hmn
  have hKN := ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
    (hN.const_mul_atTop (half_pos hε))).eventually_ge_atTop K
  filter_upwards [h (ε / 2) (half_pos hε), hKN, hN.eventually_ge_atTop 0] with k hk hk1 hk0
  have hl : ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε) * ((m k - n k : ℤ) : ℝ))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x - ε / 2) * ((m k - n k : ℤ) : ℝ))) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hk0, hε]))
  have hu : ENNReal.ofReal K * ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε / 2) * ((m k - n k : ℤ) : ℝ))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (x + ε) * ((m k - n k : ℤ) : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hk1 (by positivity)).trans_eq ?_)
    rw [Function.comp_apply, ← Real.rpow_add (by norm_num)]
    ring_nf
  intro i
  obtain ⟨h1, h2, h3⟩ := HK d hd γ cstar hγ hc (M k) (hM k) (m k) (n k) _ _
    (fun ξ hξ ↦ ⟨(hk ξ hξ).2.2.1, (hk ξ hξ).2.2.2.1, (hk ξ hξ).2.2.2.2⟩) i
  exact ⟨fun ξ hξ ↦ ⟨hl.trans (h1 ξ hξ).1, (h1 ξ hξ).2.trans hu⟩, hl.trans h2, h3.trans hu⟩

end ScalarMultifractal.Paths.Fixed
