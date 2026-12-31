module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.dissipation_cube_le
import LagrangianIntermittency.Similarity.Moments.Cell
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Step 3 of Theorem 3.9: the dissipation of a cell by that of `□_m` (`04-similarity.tex:42`)

`D_Q[ξ] ≤ 3^{d(m-n)} D_{□_m}[ξ] ≤ 3^{d(m-n)} σ̄_m (1 + √2 ℰ(□_m))²`, hence
`E[(D_Q/s)^q] ≤ (8 · 3^{d(m-n)} σ̄_m/s)^q` when `E[(1 + ℰ(□_m))^{2q}] ≤ 2^{2q}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Step 3: the moment of the normalized dissipation of a random cell of `𝒞_n(□_{m-2})`. -/
theorem limomA_step3 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hnm : n + 2 ≤ m) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) {s : ℝ} (hs : 0 < s)
    {q : ℝ} (hq : 1 ≤ q)
    (herr : ∫⁻ ω, ENNReal.ofReal ((1 + cubeError M m 0 m (1 / 8) ω) ^ (2 * q)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 ^ (2 * q))) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((8 * (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m / s)) ^ q) := by
  have : NeZero d := ⟨by omega⟩
  have := (finite_cellIndex d n (m - 2)).fintype
  have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hq0 : 0 < q := by linarith
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set c : ℝ := (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m / s) with hc
  have hc0 : 0 < c := by positivity
  have hsub (y : cellIndex d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (j := n) (by omega) y.2
  have hD0 (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
      0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω / s :=
    div_nonneg (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hs.le
  have hE0 (ω : ℤ → ShellField d) : 0 ≤ cubeError M m 0 m (1 / 8) ω :=
    homogErrorS_nonneg (by norm_num) ..
  -- pointwise: `D_Q / s ≤ 2 c (1 + ℰ)²`
  have hpt (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
      dissipation M m (cube (latticePt n y) n) ξ ω / s ≤ 2 * c * (1 + cubeError M m 0 m (1 / 8) ω) ^ 2 := by
    have h1 := limomA_dissipation_le_cube M hnm y.2 ξ ω
    have h2 := dissipation_cube_le d hd cstar hcstar γ M hM hRot m ξ hξ ω
    set E := cubeError M m 0 m (1 / 8) ω with hE
    have h3 : (1 + Real.sqrt 2 * E) ^ 2 ≤ 2 * (1 + E) ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h4 : 1 ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [hE0 ω, mul_nonneg (hE0 ω) (sub_nonneg.2 h4)]
    rw [div_le_iff₀ hs]
    calc dissipation M m (cube (latticePt n y) n) ξ ω ≤ (3 : ℝ) ^ (d * (m - n).toNat) *
          dissipation M m (cube 0 m) ξ ω := h1
      _ ≤ (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m * (1 + Real.sqrt 2 * E) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m * (2 * (1 + E) ^ 2)) := by
        gcongr
      _ = 2 * c * (1 + E) ^ 2 * s := by rw [hc]; field_simp
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ q = x ^ (2 * q) := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hbound : ∀ y : cellIndex d n (m - 2), ∫⁻ ω, ENNReal.ofReal
      ((dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((8 * c) ^ q) := fun y ↦ by
    calc ∫⁻ ω, ENNReal.ofReal ((dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q) ∂M.P.toMeasure
        ≤ ∫⁻ ω, ENNReal.ofReal ((2 * c) ^ q) * ENNReal.ofReal
            ((1 + cubeError M m 0 m (1 / 8) ω) ^ (2 * q)) ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q
              ≤ (2 * c * (1 + cubeError M m 0 m (1 / 8) ω) ^ 2) ^ q :=
                Real.rpow_le_rpow (hD0 y ω) (hpt y ω) hq0.le
            _ = _ := by
              rw [Real.mul_rpow (by positivity) (by positivity), hpow _ (by linarith [hE0 ω])]
      _ = ENNReal.ofReal ((2 * c) ^ q) * ∫⁻ ω, ENNReal.ofReal
            ((1 + cubeError M m 0 m (1 / 8) ω) ^ (2 * q)) ∂M.P.toMeasure := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((2 * c) ^ q) * ENNReal.ofReal (2 ^ (2 * q)) := by gcongr
      _ = ENNReal.ofReal ((8 * c) ^ q) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : (2 : ℝ) ^ (2 * q) = 4 ^ q := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          rw [h4, ← Real.mul_rpow (by positivity) (by positivity)]
          ring_nf
  have := limomA_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
    (fun y ω ↦ (dissipation M m (cube (latticePt n y) n) ξ ω / s) ^ q)
    (fun y ↦ (Real.continuous_rpow_const hq0.le).measurable.comp
      ((liratio_measurable_dissipation M m n _ ξ (hsub y)).div_const s))
    (fun y ω ↦ Real.rpow_nonneg (hD0 y ω) _) hbound
  have e : 8 * (3 : ℝ) ^ (d * (m - n).toNat) * (sigmaBar M m / s) = 8 * c := by rw [hc]; ring
  rw [e]
  exact this

end LagrangianIntermittency
