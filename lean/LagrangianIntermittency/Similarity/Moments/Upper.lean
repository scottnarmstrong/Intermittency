module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Moments.Lower
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Assemble
import LagrangianIntermittency.Cubes.Oscillation.Arith
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Oscillation.Sum.Sum
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# Step 2 of Theorem 3.9: Hölder's inequality for the upper bound (`04-similarity.tex:39-43`)

`Y ≤ C (1 + ℰ(B))⁴ M_{n+3}(Q)²`, `B = y + □_{n+3}`; Hölder's inequality with the exponents `h` and `h/(h-1)`,
(e.sim.err) at the order `4qh` and Proposition 4.3 at the order `r = 2qh/(h-1)` give
`E[Y^q] ≤ C^q 16^q E[M_{n+3}(Q)^r]^{2q/r}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Step 2: Hölder's inequality with the exponents `h` and `h/(h-1)`. -/
theorem limomA_holder_upper (M : ABKModel d) [NeZero d] {n m : ℤ} (hnm : n + 3 ≤ m - 2) (ξ : Vec d)
    {s : ℝ} (hs : 0 < s) {q h C₁ B₀ : ℝ} (hq : 1 ≤ q) (hh : 2 ≤ h) (hC₁ : 0 ≤ C₁) (hB₀ : 0 ≤ B₀)
    (hdis : ∀ (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      dissipation M m (cube (latticePt n y) n) ξ ω / s ≤ C₁ *
        (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2)
    (herr : ∀ z : Vec d, ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z (n + 3) (1 / 8) ω) ^ (4 * q * h))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (2 ^ (4 * q * h)))
    (hosc : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y (n + 3) ω ^ (2 * q * h / (h - 1))) ∂M.P.toMeasure) ^
          (1 / (2 * q * h / (h - 1))) ≤ ENNReal.ofReal B₀) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal (C₁ ^ q * (2 ^ (4 * q) * B₀ ^ (2 * q))) := by
  have := (finite_cellIndex d n (m - 2)).fintype
  have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hsub (y : cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (j := n) (by omega) y.2
  set E : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    cubeError M m (latticePt n y) (n + 3) (1 / 8) ω with hE
  have hE0 : ∀ y ω, 0 ≤ E y ω := fun y ω ↦ homogErrorS_nonneg (by norm_num) ..
  have hEm : ∀ y, Measurable (E y) := fun y ↦ limomA_measurable_cubeError M m _ (n + 3)
  have hMm : ∀ y : cellIndex d n (m - 2), Measurable fun ω ↦ chainOscillation M m ξ n y (n + 3) ω :=
    fun y ↦ limomA_measurable_chainOscillation M m ξ (by omega) y.2
  have hM0 : ∀ (y : cellIndex d n (m - 2)) ω, 0 ≤ chainOscillation M m ξ n y (n + 3) ω := fun y ω ↦
    exosc_cubeOscillation_nonneg _ _ _
  have hD0 : ∀ (y : cellIndex d n (m - 2)) ω,
      0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω / s := fun y ω ↦
    div_nonneg (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hs.le
  set r' : ℝ := 2 * q * h / (h - 1) with hr'
  have hr'0 : 0 < r' := by positivity
  have hqF : 0 < h / (h - 1) := by positivity
  have key := liosc_assemble M.P.toMeasure (cellIndex d n (m - 2)) ({0} : Finset ℕ)
    (w := fun _ ↦ C₁ ^ q) (L := C₁ ^ q) (by simp; positivity) (by simp)
    (A := fun _ y ω ↦ (1 + E y ω) ^ (4 * q))
    (F := fun _ y ω ↦ chainOscillation M m ξ n y (n + 3) ω ^ (2 * q))
    (fun _ _ y ↦ (Real.continuous_rpow_const (by positivity)).measurable.comp
      (measurable_const.add (hEm y)))
    (fun _ _ y ↦ (Real.continuous_rpow_const (by positivity)).measurable.comp (hMm y))
    (fun _ _ y ω ↦ Real.rpow_nonneg (by linarith [hE0 y ω]) _)
    (fun _ _ y ω ↦ Real.rpow_nonneg (hM0 y ω) _)
    (U := fun y ω ↦ (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q)
    (fun y ω ↦ Real.rpow_nonneg (hD0 y ω) _) ?_
    (r := 1) (p := h) (q := h / (h - 1)) (a := 2 ^ (4 * q)) (b := B₀ ^ (2 * q)) le_rfl hh0 hqF
    (by field_simp; ring) (by positivity) (by positivity) ?_ ?_
  · simpa only [Real.rpow_one, div_one, ENNReal.rpow_one, one_mul, mul_one] using key
  · intro y ω
    simp only [Finset.sum_singleton]
    have h1 := Real.rpow_le_rpow (hD0 y ω) (hdis y ω) hq0.le
    have hA0 : 0 ≤ 1 + E y ω := by linarith [hE0 y ω]
    have hMq : 0 ≤ chainOscillation M m ξ n y (n + 3) ω ^ 2 := sq_nonneg _
    rw [Real.mul_rpow (by positivity) hMq, Real.mul_rpow hC₁ (by positivity)] at h1
    have e1 : ((1 + E y ω) ^ 4) ^ q = (1 + E y ω) ^ (4 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]; norm_num
    have e2 : (chainOscillation M m ξ n y (n + 3) ω ^ 2) ^ q =
        chainOscillation M m ξ n y (n + 3) ω ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hM0 y ω)]; norm_num
    rw [e1, e2] at h1
    simpa only [mul_assoc] using h1
  · intro _ _
    have hpt (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
        ((1 + E y ω) ^ (4 * q)) ^ h = (1 + E y ω) ^ (4 * q * h) := by
      rw [← Real.rpow_mul (by linarith [hE0 y ω])]
    simp only [hpt]
    rw [← Real.rpow_mul (by norm_num)]
    have hE4 : 0 ≤ 4 * q * h := by positivity
    exact limomA_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
      (fun y ω ↦ (1 + E y ω) ^ (4 * q * h))
      (fun y ↦ (Real.continuous_rpow_const hE4).measurable.comp (measurable_const.add (hEm y)))
      (fun y ω ↦ Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + E y ω by linarith [hE0 y ω]) _)
      fun y ↦ herr _
  · intro _ _
    have hpt (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
        (chainOscillation M m ξ n y (n + 3) ω ^ (2 * q)) ^ (h / (h - 1)) =
          chainOscillation M m ξ n y (n + 3) ω ^ r' := by
      rw [← Real.rpow_mul (hM0 y ω), hr']; congr 1; ring
    simp only [hpt]
    have hI := ENNReal.rpow_le_rpow hosc hr'0.le
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr'0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hB₀ hr'0.le] at hI
    have e : (B₀ ^ (2 * q)) ^ (h / (h - 1)) = B₀ ^ r' := by
      rw [← Real.rpow_mul hB₀, hr']; congr 1; ring
    rw [e]
    exact hI

end LagrangianIntermittency
