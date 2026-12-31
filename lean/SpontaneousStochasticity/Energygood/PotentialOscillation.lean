module

public import SpontaneousStochasticity.Energygood.OverlapGradient
public import SpontaneousStochasticity.Energygood.OverlapFractional
public import SpontaneousStochasticity.Energygood.LoadKernel
public import SpontaneousStochasticity.Interfaces.Energygood
import Homogenization.Sobolev.Fractional.EuclideanWspCongruence
import Homogenization.Besov.Positive.ExactOverlapScalarP
import SpontaneousStochasticity.BesovPoincare.OpenCube

/-! # Oscillation of the potential in terms of its negative gradient norm -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem energygood_component_basis {d : ℕ} (u : Vec d → ℝ) (i j : Fin d) :
    (fun x => (u x • basisVec i) j) = if j = i then u else 0 := by
  funext x
  by_cases h : j = i
  · subst j
    simp [basisVec]
  · simp [basisVec, h]

private theorem energygood_coord_depth {d : ℕ} (Q : TriadicCube d)
    (u : H1Function (openCubeSet Q)) (v : Vec d → ℝ)
    (hv : v =ᵐ[normalizedCubeMeasure Q] u.toFun) (i j : Fin d) (l : ℕ) {M : ℝ≥0∞}
    (hu : ExactOverlapIntegrable Q u.toFun)
    (hdepth : exactOverlapDepthTerm Q (3 / 4) 2 u.toFun hu l ≤ M)
    (h : ExactOverlapIntegrable Q (fun x => (v x • basisVec i) j)) :
    exactOverlapDepthTerm Q (3 / 4) 2 (fun x => (v x • basisVec i) j) h l ≤ M := by
  revert h
  rw [energygood_component_basis]
  split
  · intro h
    have H := Gagliardo.ae_normalizedCubeMeasure_iff.mp hv
    rw [exactOverlapDepthTerm_congr_ae Q _ _ h hu
      (fun _ S hS => by
        have H' := Gagliardo.ae_overlap_of_ae_cube hS H
        exact H'.filter_mono (Measure.ae_smul_measure_le _)) l]
    exact hdepth
  · intro _
    let P : ExactOverlapTopParameters := ⟨3 / 4, 2, by norm_num [ExactOverlapTopAdmissible]⟩
    exact (exactOverlapTopDepthTerm_zero P Q l).le.trans bot_le

/-- At the origin, the fractional potential seminorm is controlled by the
parent quarter-order negative gradient norm with the source (5/8) power. -/
theorem exists_block_fractional_potential_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ)
      (u : H1Function (openCubeSet (originCube d k))) (i : Fin d),
    ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) *
      cubeEuclideanWspESeminorm (originCube d k) blockLoadOrder FiniteLpExponent.two
        (fun x => u x • basisVec i) ≤
      ENNReal.ofReal (C * cubeBesovNegativeVectorSeminormTwo (originCube d k) (1 / 4) u.grad) := by
  obtain ⟨A, hA, hgrad⟩ := exists_block_overlap_gradient_bound d
  obtain ⟨B, hB, hfrac⟩ := exists_block_fractional_le_of_overlap_depth_bound d
  refine ⟨(1 + B.toReal) * A, by positivity, ?_⟩
  intro k u i
  let Q := originCube d k
  let N := cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad
  let M := ENNReal.ofReal (A * (3 : ℝ) ^ ((k : ℝ) / 4) * N)
  have hm := u.memL2_normalizedCubeMeasure
  let v := hm.aestronglyMeasurable.aemeasurable.mk u.toFun
  have hv : v =ᵐ[normalizedCubeMeasure Q] u.toFun :=
    hm.aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  have hvm : Measurable v := hm.aestronglyMeasurable.aemeasurable.measurable_mk
  let F : Vec d → Vec d := fun x => v x • basisVec i
  have hmem (j : Fin d) : MemLp (fun x => F x j) 2 (normalizedCubeMeasure Q) := by
    change MemLp (fun x => (v x • basisVec i) j) 2 _
    rw [energygood_component_basis]
    split
    · exact (memLp_congr_ae hv).2 hm
    · exact MemLp.zero
  let hFi (j : Fin d) := exactOverlapScalarPIntegrableOfMemLp Q FiniteLpExponent.two (hmem j)
  let hu := exactOverlapScalarPIntegrableOfMemLp Q FiniteLpExponent.two hm
  have H := hfrac Q F M (hvm.smul measurable_const) hmem hFi (fun j l =>
    energygood_coord_depth Q u v hv i j l hu (hgrad Q u hu l) (hFi j))
  have hf : (fun x => u x • basisVec i) =ᵐ[normalizedCubeMeasure Q] F :=
    hv.symm.mono fun _ hx => congrArg (fun t : ℝ => t • basisVec i) hx
  rw [cubeEuclideanWspESeminorm_congr_ae hf]
  refine (mul_le_mul_right H _).trans ?_
  have h3 : 0 < (3 : ℝ) := by norm_num
  have he (t : ℝ) : (3 : ℝ≥0∞) ^ t = ENNReal.ofReal ((3 : ℝ) ^ t) := by
    rw [← ENNReal.ofReal_rpow_of_pos h3]
    norm_num
  have hB' : B ≤ ENNReal.ofReal (1 + B.toReal) := by
    calc
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hN : 0 ≤ N := cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp Q (by norm_num) _
    (MemLp.of_eval u.grad_memL2_normalizedCubeMeasure)
  calc
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) *
        (ENNReal.ofReal (1 + B.toReal) * ENNReal.ofReal ((3 : ℝ) ^ ((k : ℝ) * (3 / 8))) * M) := by
      change _ * (B * (3 : ℝ≥0∞) ^ ((k : ℝ) * (3 / 8)) * M) ≤ _
      rw [he]
      exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hB' _) _) _
    _ = _ := by
      dsimp only [M]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + B.toReal),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        _ = ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * (3 / 8)) *
            (3 : ℝ) ^ ((k : ℝ) / 4)) * ((1 + B.toReal) * A * N) := by ring
        _ = _ := by
          rw [← Real.rpow_add h3, ← Real.rpow_add h3,
            show -(5 / 8 : ℝ) * (k : ℝ) + (k : ℝ) * (3 / 8) + (k : ℝ) / 4 = 0 by ring,
            Real.rpow_zero, one_mul]

end SpontaneousStochasticity.Energygood
