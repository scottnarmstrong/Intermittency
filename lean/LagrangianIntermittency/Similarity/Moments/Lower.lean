module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.Moments.Cell
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Assemble
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# Step 1 of Theorem 3.9: Hölder's inequality for the columns (`04-similarity.tex:28-32`)

`|𝔹_Q ξ|² ≤ W Y` with `Y = D_Q[ξ]/σ̄_n`, `W = 2 (1 + ℰ(Q))²`; Hölder's inequality with the exponents `1/θ` and `h`
(`θ = 1 - 1/h`) and (e.sim.err) at the order `2q(h-1)` give
`E[|𝔹_Q ξ|^{2qθ}] ≤ E[Y^q]^θ 8^{qθ}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `x ^ (2 e) = (x ^ 2) ^ e` for `x ≥ 0`. -/
theorem limomA_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : x ^ (2 * e) = (x ^ 2) ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Step 1: Hölder's inequality with the exponents `1/θ` and `h`. -/
theorem limomA_holder_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hnm : n + 2 ≤ m) (ξ : Vec d) {q h : ℝ} (hq : 1 ≤ q)
    (hh : 2 ≤ h)
    (herr : ∀ z : Vec d, ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m z n (1 / 8) ω) ^ (2 * q * (h - 1)))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (2 ^ (2 * q * (h - 1))))
    (hZ : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure) ≠ ⊤) :
    haveI : NeZero d := ⟨by omega⟩
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hnm (z := 0) (z' := y)
          (by simp) ω) ξ) ^ (2 * (q * (1 - 1 / h)))) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure).toReal ^
          (1 - 1 / h) * 8 ^ (q * (1 - 1 / h))) := by
  have : NeZero d := ⟨by omega⟩
  have := (finite_cellIndex d n (m - 2)).fintype
  have hh0 : 0 < h := by linarith
  have hq0 : 0 < q := by linarith
  set θ : ℝ := 1 - 1 / h with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]; have : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
    linarith
  have hθh : θ * h = h - 1 := by rw [hθ]; field_simp
  have hσ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  set Z := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n) ^ q) ∂M.P.toMeasure with hZdef
  have hsub (y : cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (j := n) (by omega) y.2
  set Y : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M n with hY
  set E : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    cubeError M m (latticePt n y) n (1 / 8) ω with hE
  have hY0 : ∀ y ω, 0 ≤ Y y ω := fun y ω ↦
    div_nonneg (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hσ.le
  have hE0 : ∀ y ω, 0 ≤ E y ω := fun y ω ↦ homogErrorS_nonneg (by norm_num) ..
  have hYm : ∀ y, Measurable (Y y) := fun y ↦
    (liratio_measurable_dissipation M m n _ ξ (hsub y)).div_const _
  have hEm : ∀ y, Measurable (E y) := fun y ↦ limomA_measurable_cubeError M m _ n
  have hqθ : 0 ≤ q * θ := by positivity
  have : Nonempty (cellIndex d n (m - 2)) :=
    ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hU : ∀ (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hnm (z := 0) (z' := y)
          (by simp) ω) ξ) ^ (2 * (q * θ)) ≤
        ∑ i ∈ ({0} : Finset ℕ), (fun _ ↦ (1 : ℝ)) i *
          ((fun (_ : ℕ) y ω ↦ Y y ω ^ (q * θ)) i y ω *
            (fun (_ : ℕ) y ω ↦ (2 * (1 + E y ω) ^ 2) ^ (q * θ)) i y ω) := fun y ω ↦ by
    have h1 := limomA_col_sq_le d hd cstar hcstar γ M hM hRot hnm y.2 ξ ω
    have hEy := hE0 y ω
    have hD0 : 0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω :=
      compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
    have hW : 1 + Real.sqrt 2 * E y ω + 2 * E y ω ^ 2 ≤ 2 * (1 + E y ω) ^ 2 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    set v := Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hnm (z := 0) (z' := y)
        (by simp) ω) ξ) with hv
    have hv2 : v ^ 2 ≤ 2 * (1 + E y ω) ^ 2 * Y y ω := by
      calc v ^ 2 = (sigmaBar M n * v ^ 2) / sigmaBar M n := by field_simp
        _ ≤ ((1 + Real.sqrt 2 * E y ω + 2 * E y ω ^ 2) *
              dissipation M m (cube (latticePt n y) n) ξ ω) / sigmaBar M n :=
            div_le_div_of_nonneg_right h1 hσ.le
        _ ≤ (2 * (1 + E y ω) ^ 2 * dissipation M m (cube (latticePt n y) n) ξ ω) / sigmaBar M n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hD0) hσ.le
        _ = _ := by rw [hY]; ring
    simp only [Finset.sum_singleton, one_mul]
    rw [limomA_rpow_two_mul (Book.Ch02.vecNorm_nonneg _), mul_comm (Y y ω ^ (q * θ)),
      ← Real.mul_rpow (by positivity) (hY0 y ω)]
    exact Real.rpow_le_rpow (sq_nonneg _) hv2 hqθ
  have hA : ∀ i ∈ ({0} : Finset ℕ), (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      ((fun (_ : ℕ) y ω ↦ Y y ω ^ (q * θ)) i y ω) ^ (1 / θ)) ∂M.P.toMeasure) ≤
      ENNReal.ofReal ((Z.toReal ^ θ) ^ (1 / θ)) := fun i _ ↦ by
    have e : ∀ y ω, (Y y ω ^ (q * θ)) ^ (1 / θ) = Y y ω ^ q := fun y ω ↦ by
      rw [← Real.rpow_mul (hY0 y ω)]; congr 1; field_simp
    simp only [e]
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hθ0.ne', Real.rpow_one,
      ENNReal.ofReal_toReal hZ]
  have hF : ∀ i ∈ ({0} : Finset ℕ), (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      ((fun (_ : ℕ) y ω ↦ (2 * (1 + E y ω) ^ 2) ^ (q * θ)) i y ω) ^ h) ∂M.P.toMeasure) ≤
      ENNReal.ofReal ((8 ^ (q * θ)) ^ h) := fun i _ ↦ by
    have e8 : (8 : ℝ) ^ (q * (h - 1)) = 2 ^ (q * (h - 1)) * 2 ^ (2 * q * (h - 1)) := by
      rw [← Real.rpow_add (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have e8' : ((8 : ℝ) ^ (q * θ)) ^ h = 2 ^ (q * (h - 1)) * 2 ^ (2 * q * (h - 1)) := by
      rw [← Real.rpow_mul (by norm_num), mul_assoc, hθh, e8]
    rw [e8']
    refine limomA_lintegral_cellAvg_le M.P.toMeasure _ _ ?_ ?_ fun y ↦ ?_
    · exact fun y ↦ (Real.continuous_rpow_const hh0.le).measurable.comp
        ((Real.continuous_rpow_const hqθ).measurable.comp
          (measurable_const.mul ((measurable_const.add (hEm y)).pow_const 2)))
    · exact fun y ω ↦ Real.rpow_nonneg (Real.rpow_nonneg (by have := hE0 y ω; positivity) _) _
    · have hpt : ∀ ω, ((2 * (1 + E y ω) ^ 2) ^ (q * θ)) ^ h =
          2 ^ (q * (h - 1)) * (1 + E y ω) ^ (2 * q * (h - 1)) := fun ω ↦ by
        have hE1 : 0 ≤ 1 + E y ω := by linarith [hE0 y ω]
        rw [← Real.rpow_mul (by positivity), mul_assoc, hθh, Real.mul_rpow (by norm_num) (by positivity),
          ← limomA_rpow_two_mul hE1, mul_assoc]
      simp only [hpt]
      have h2 : (0 : ℝ) ≤ 2 ^ (q * (h - 1)) := by positivity
      simp only [ENNReal.ofReal_mul h2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (herr _) _
  have key := liosc_assemble M.P.toMeasure (cellIndex d n (m - 2)) ({0} : Finset ℕ)
    (w := fun _ ↦ (1 : ℝ)) (L := 1) (by simp) (by simp)
    (A := fun _ y ω ↦ Y y ω ^ (q * θ)) (F := fun _ y ω ↦ (2 * (1 + E y ω) ^ 2) ^ (q * θ))
    (fun _ _ y ↦ (Real.continuous_rpow_const hqθ).measurable.comp (hYm y))
    (fun _ _ y ↦ (Real.continuous_rpow_const hqθ).measurable.comp
      (measurable_const.mul ((measurable_const.add (hEm y)).pow_const 2)))
    (fun _ _ y ω ↦ Real.rpow_nonneg (hY0 y ω) _)
    (fun _ _ y ω ↦ Real.rpow_nonneg (by have := hE0 y ω; positivity) _)
    (U := fun y ω ↦ Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hnm (z := 0) (z' := y)
          (by simp) ω) ξ) ^ (2 * (q * θ)))
    (fun y ω ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) hU
    (r := 1) (p := 1 / θ) (q := h) (a := (Z.toReal) ^ θ) (b := 8 ^ (q * θ)) le_rfl (by positivity)
    hh0 (by rw [one_div_one_div]; field_simp; linarith [hθh]) (by positivity) (by positivity) hA hF
  simpa only [Real.rpow_one, div_one, ENNReal.rpow_one, one_mul] using key

end LagrangianIntermittency
