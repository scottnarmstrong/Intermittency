module

public import AZCondensed.Frozen.Defs.maximalAverage
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.SecondRemainder.Restriction
import AZCondensed.Slopes.SecondRemainder.PairAlgebra

/-! The maximal function controls a solution pair at its original budget. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem observationValue_pair_smul (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (y : Vec d) (f : Vec d → ℝ) (G : Vec d → Vec d) (t : ℝ) :
    observationValue n e' obs y (fun x ↦ t * f x) (t • G) =
      t * observationValue n e' obs y f G := by
  cases obs with
  | none =>
    have h : volumeAverageVec (cube y n) (t • G) = t • volumeAverageVec (cube y n) G := by
      funext i
      simp only [volumeAverageVec, volumeAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    simp only [observationValue, h]
    change dotProduct e' (t • volumeAverageVec (cube y n) G) = _
    rw [dotProduct_smul, smul_eq_mul]
    rfl
  | some rv =>
    simp only [observationValue, ← mul_sub, mul_div_assoc]

private theorem observationAverage_pair_smul (n c : ℤ) (e' : Vec d) (obs : Observation d n)
    (z : Vec d) (f : Vec d → ℝ) (G : Vec d → Vec d) {p t : ℝ} (ht : 0 ≤ t) :
    latticeAverage z n (c - 2) (fun y ↦
      |observationValue n e' obs y (fun x ↦ t * f x) (t • G)| ^ p) =
      t ^ p * latticeAverage z n (c - 2) (fun y ↦ |observationValue n e' obs y f G| ^ p) := by
  simp_rw [observationValue_pair_smul, abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _)]
  unfold latticeAverage
  rw [← mul_finsum_mem, mul_div_assoc]

theorem pair_observation_le_maximal_mul (M : ABKModel d) (n c : ℤ) (hc : n + 2 ≤ c)
    (a : Fin d → ℤ) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (p : ℝ) (hp : 0 < p) (ω : ℤ → ShellField d) :
    let z : Vec d := (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ)
    let V := cube z c
    let R := maximalAverage M n e' obs p c a ω
    ∀ (u : H1Function V) (g : VectorL2 V) (f : Vec d → ℝ)
      (G : Vec d → Vec d),
      IsDivFormWeakSolutionOn (coeffField M.nu c ω) V u g →
      ContinuousOn f V → f =ᵐ[volume.restrict V] u.toFun →
      G =ᵐ[volume.restrict V] u.grad →
      normalizedSize M c V u g < ⊤ → R < ⊤ →
      (ENNReal.ofReal (latticeAverage z n (c - 2) (fun y ↦ |observationValue n e' obs y f G| ^ p))) ^
        (1 / p) ≤ R * normalizedSize M c V u g := by
  intro z V R u g f G hweak hcont hfu hG hn hR
  rw [← ENNReal.ofReal_toReal hR.ne]
  refine pair_rescale_estimate ENNReal.toReal_nonneg (Or.inr hn.ne) fun t ht hN ↦ ?_
  have hnorm : IsNormalizedPair M c V (coeffField M.nu c ω) (t • u) (t • g) := by
    refine ⟨pair_weakSolution_smul hweak t, ?_⟩
    rwa [pair_normalizedSize_smul M c ht]
  have hscaled :
      (ENNReal.ofReal (latticeAverage z n (c - 2) (fun y ↦
        |observationValue n e' obs y (shrinkingAverageLimit (t • u).toFun) (t • u).grad| ^ p))) ^
          (1 / p) ≤ R :=
    le_iSup_of_le (t • u) (le_iSup_of_le (t • g) (le_iSup_of_le hnorm le_rfl))
  have hobs : latticeAverage z n (c - 2) (fun y ↦
      |observationValue n e' obs y (shrinkingAverageLimit (t • u).toFun) (t • u).grad| ^ p) =
        latticeAverage z n (c - 2) (fun y ↦ |observationValue n e' obs y (fun x ↦ t * f x) (t • G)| ^ p) := by
    unfold latticeAverage
    refine congrArg (· / _) (finsum_mem_congr rfl fun b hb ↦ ?_)
    let y := z + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
    have hy : y ∈ cube z (c - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    have hf' : (fun x ↦ t * f x) =ᵐ[volume.restrict V] (t • u).toFun :=
      hfu.fun_comp (t * ·)
    have hG' : (t • u).grad =ᵐ[volume.restrict V] t • G := hG.symm.fun_comp (t • ·)
    change |observationValue n e' obs y (shrinkingAverageLimit (t • u).toFun) (t • u).grad| ^ p =
      |observationValue n e' obs y (fun x ↦ t * f x) (t • G)| ^ p
    rw [observationValue_eq_of_representatives hc hy he' obs
      (continuousOn_const.mul hcont) hf' hG']
    rfl
  rw [hobs, observationAverage_pair_smul n c e' obs z f G ht.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_rpow_of_nonneg ht.le hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hp.ne'] at hscaled
  rw [ENNReal.ofReal_toReal hR.ne]
  simpa only [one_div] using hscaled

end AZCondensed.Slopes
