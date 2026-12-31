module

public import LagrangianIntermittency.Similarity.WingsGradient.Cells
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.log_columnMoment_sub_height_le
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Exponents.Conventions.Real

/-! # Theorem 3.11, Steps 1 and 2 for `Z = |𝔹_Q ξ|` (`sections/04:98-111`)

`liwa_cube` combines the moment bounds `(e.sim.input)` of *The intermittent field*'s Proposition
4.1(3) (`log_columnMoment_sub_height_le`, `F = A_d`, `(β, v) = (a, b)`, `δ = C/h`, `K₀ = K p`) with
Lemma 4.4 (`liwa_upper`, `liwa_lower`) on the uniform random cell, at `t₁ = 2p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.WingsGradient

noncomputable section

variable {d : ℕ}

/-- `ℙ[Z ≥ e]` for `Z = |𝔹_Q ξ|`, `Q` uniform in `𝒞_n(□_{m-2})` and independent of the shells. -/
@[expose] def cubeFrac [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (e : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ if e ≤ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) then 1 else 0)
      ∂M.P.toMeasure

private theorem cubeMatrix_zero_eq [NeZero d] (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m)
    (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω =
      cellMatrix M.nu_pos hnm (z := 0) (z' := y) (by simp) ω := by
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have := cubeMatrix_eq_cellMatrix M.nu_pos hnm (z := 0) (z' := y) (by simp) ω
  rwa [h0] at this

private theorem measurable_cubeNorm [NeZero d] (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m)
    (y : cellIndex d n (m - 2)) (ξ : Vec d) :
    Measurable fun ω ↦ Book.Ch02.vecNorm
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) := by
  refine Fresh.Vector.continuous_euclideanVecNorm.measurable.comp ?_
  simp only [cubeMatrix_zero_eq M hnm y]
  refine Measurable.of_eval fun i ↦ ?_
  simp only [matVecMul]
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_cellMatrix M.nu_pos hnm (by simp) i j).mul_const _

theorem growthExponent_eq (d : ℕ) (t : ℝ) :
    growthExponent d t = d / (2 * (d + 2)) * t + 1 / (d + 2) / 2 * t ^ 2 := by
  unfold growthExponent; field_simp; ring

/-- Steps 1-2 of the proof of Theorem 3.11 for `Z = |𝔹_Q ξ|`. -/
theorem liwa_cube (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, ∃ γhat C K : ℝ, 0 < γhat ∧ 1 ≤ C ∧ 0 ≤ K ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γhat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → 2 * p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      haveI : NeZero d := ⟨by omega⟩
      let a : ℝ := d / (2 * (d + 2))
      let b : ℝ := 1 / (d + 2)
      let H : ℝ := height M.nu γ cstar m n
      let δ : ℝ := C / blockLength κ γ
      0 < H →
      cubeFrac M m n ξ (Real.exp ((a + b * p) * H)) ≤
        ENNReal.ofReal (Real.exp (-(b / 2 - δ) * p ^ 2 * H + K * p)) ∧
      ∀ s : ℝ, 0 < s → 3 * s ≤ p →
        2 * δ * (p + 3 * s) ^ 2 * H + 2 * (K * p) + Real.log 4 ≤ b / 2 * s ^ 2 * H →
        ENNReal.ofReal (Real.exp (-(b / 2 * p ^ 2 + 3 * b * p * s + 4 * b * s ^ 2 +
          δ * (p + 2 * s) ^ 2) * H - K * p - Real.log 2)) ≤
        cubeFrac M m n ξ (Real.exp ((a + b * p) * H)) := by
  obtain ⟨c, γhat, C₀, Hstar, hc, hc1, hγ, hγ1, hC₀, hH1, hanch⟩ :=
    log_columnMoment_sub_height_le d hd cstar hcstar κ hκ
  refine ⟨c, hc, hc1, fun R ↦ ?_⟩
  obtain ⟨CR, hCR⟩ := hanch (max R 0) (le_max_right _ _)
  obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ.1 (Hstar * (1 + max R 0)) one_pos
  refine ⟨min γhat γ₀, max CR 1, 2 * C₀, lt_min hγ hγ₀, le_max_right _ _, by linarith, ?_⟩
  intro γ hγ0 hγm M hM hrot m n hnm hρ p hp hp2 ξ hξ
  have hγγ : γ ≤ γhat := hγm.trans (min_le_left _ _)
  have hHs := (hthr γ hγ0 (hγm.trans (min_le_right _ _))).1
  have : NeZero d := ⟨by omega⟩
  intro a b H δ hH
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ Hstar * (1 + max R 0) := by
      nlinarith [le_max_right R 0]
    linarith
  set T := cellIndex d n (m - 2) with hT
  have hfin : T.Finite := finite_cellIndex d n (m - 2)
  have : Fintype T := hfin.fintype
  have : Nonempty T := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  set Z : T → (ℤ → ShellField d) → ℝ := fun y ω ↦ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hZ
  have hZm : ∀ y : T, Measurable (Z y) := fun y ↦ measurable_cubeNorm M hnm y ξ
  have hZ0 : ∀ y ω, 0 ≤ Z y ω := fun y ω ↦ by
    exact Book.Ch02.vecNorm_nonneg _
  have hh0 : 0 < h := by linarith
  have hb : 0 < b := by positivity
  have hδ : 0 ≤ δ := div_nonneg (zero_le_one.trans (le_max_right _ _)) hh0.le
  have hK : 0 ≤ 2 * C₀ * p := by positivity
  have hmom : ∀ t, 2 ≤ t → t ≤ 2 * p →
      0 < ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure).toReal -
        (a * t + b / 2 * t ^ 2) * H| ≤ δ * t ^ 2 * H + 2 * C₀ * p := fun t ht1 ht2 ↦ by
    obtain ⟨h1, h2, h3⟩ := hCR γ hγ0 hγγ hHs M hM hrot n (hρ.trans (le_max_left _ _)) t ht1
      (ht2.trans hp2) ξ hξ m hnm
    simp only [hZ, cubeMatrix_zero_eq M hnm]
    refine ⟨h1, h2, ?_⟩
    rw [show (a * t + b / 2 * t ^ 2) * H = growthExponent d t * H by rw [growthExponent_eq]]
    refine h3.trans ?_
    have e1 : CR * t ^ 2 * H / h ≤ δ * t ^ 2 * H := by
      calc CR * t ^ 2 * H / h = CR * (t ^ 2 * H) / h := by ring
        _ ≤ max CR 1 * (t ^ 2 * H) / h := by gcongr; exact le_max_left _ _
        _ = δ * t ^ 2 * H := by simp only [δ]; ring
    nlinarith
  exact ⟨liwa_upper M.P.toMeasure T hZm hZ0 hb (by norm_num) (by linarith) hδ hK hH hmom
    ⟨hp, by linarith⟩, fun s hs hs3 hcond ↦ liwa_lower M.P.toMeasure T hZm hZ0 hb (by norm_num)
    (by linarith) hδ hK hH hmom hp hs (by linarith) hcond⟩

end

end LagrangianIntermittency.WingsGradient
