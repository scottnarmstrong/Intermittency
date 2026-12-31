module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.chainOscillation
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Joining.Chain.Event
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Peclet.Faces.Arith
import LagrangianIntermittency.Peclet.Holder.Main

/-! # The oscillation of `u` on a cube, sample by sample (`sections/09-path.tex:115-120`)

`liholder_main` (SS, Propositions 2.2 and 3.12) at `α = 1/2` on the cube `y + □_{l+1}`,
`y = 3^n z`, gives `(e.mp.osc)` for the continuous representative `continuousSolution`:
`osc_{y+□_l} u ≤ √3 d^{1/4} C_reg 3^l 3^{X/4} M_{l+1}(Q)`, and the exponential moment of the scale
`X` bounds the moments of `3^{X/4}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The Hölder-`1/2` bound at the points of `y + □_l`, in the form `(e.mp.osc)`. -/
private theorem ljupA_holder_diam {Creg X M : ℝ} (hC : 0 ≤ Creg) (hM : 0 ≤ M) {y x x' : Vec d}
    {l : ℤ} (hx : x ∈ cube y l) (hx' : x' ∈ cube y l) :
    Creg * (3 : ℝ) ^ ((1 - 1 / 2) * X / 2) *
        ((3 : ℝ) ^ ((1 - 1 / 2) * ((l + 1 : ℤ) : ℝ)) * M) * vecNorm (x - x') ^ (1 / 2 : ℝ) ≤
      Real.sqrt 3 * (d : ℝ) ^ (1 / 4 : ℝ) * Creg * (3 : ℝ) ^ l * (3 : ℝ) ^ (X / 4) * M := by
  have hroot : (Real.sqrt d * (3 : ℝ) ^ l) ^ (1 / 2 : ℝ) =
      (d : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ ((l : ℝ) / 2) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num)]
    congr 2 <;> ring
  have h3 : (3 : ℝ) ^ ((1 - 1 / 2) * ((l + 1 : ℤ) : ℝ)) * (3 : ℝ) ^ ((l : ℝ) / 2) =
      Real.sqrt 3 * (3 : ℝ) ^ l := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hX : (3 : ℝ) ^ ((1 - 1 / 2) * X / 2) = (3 : ℝ) ^ (X / 4) := by
    congr 1; ring
  have hpow := Real.rpow_le_rpow (vecNorm_nonneg (x - x'))
    (vecNorm_sub_le_of_mem_cube y l hx hx') (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hroot] at hpow
  rw [hX]
  refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_of_eq ?_)
  linear_combination (Creg * (3 : ℝ) ^ (X / 4) * M * (d : ℝ) ^ (1 / 4 : ℝ)) * h3

/-- **`(e.mp.osc)` and the moments of `3^{X/4}`** (`sections/09-path.tex:116-120`). For `d`, `c*`
there are `C_reg ≥ 1` and `γ_SS ≤ 1/32` such that for every `γ ≤ γ_SS`, every law of
Definition 2.1 and every scale `l` there is an `ℕ`-valued scale `X y` (SS's minimal scale separation
`X_{l+1}(y, 1/2; ν)`) with `‖3^{X y/4}‖_{L^r} ≤ (1 + C_reg) 3^{(C_reg+2)/4}` for
`1 ≤ r ≤ (2 C_reg γ log 3)⁻¹`, and, for every cell `y = 3^n z` with `y + □_{l+1} ⊆ □_m`, almost
surely, for every slope, the oscillation of `u_m[ξ]` on `y + □_l` is at most
`√3 d^{1/4} C_reg 3^l 3^{X y/4} M_{l+1}(Q)`. -/
theorem ljupA_osc (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ l : ℤ,
      ∃ X : Vec d → (ℤ → ShellField d) → ℕ, (∀ y, Measurable (X y)) ∧
        (∀ y (r : ℝ), 1 ≤ r → r ≤ (2 * Creg * γ * Real.log 3)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (((3 : ℝ) ^ ((X y ω : ℝ) / 4)) ^ r) ∂M.P.toMeasure ≤
            ENNReal.ofReal (((1 + Creg) * (3 : ℝ) ^ ((Creg + 2) / 4)) ^ r)) ∧
        ∀ (m n : ℤ) (z : Fin d → ℤ), l + 1 ≤ m → cube (latticePt n z) (l + 1) ⊆ cube (0 : Vec d) m →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
            ∀ x ∈ cube (latticePt n z) l, ∀ x' ∈ cube (latticePt n z) l,
              |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x'| ≤
                Real.sqrt 3 * (d : ℝ) ^ (1 / 4 : ℝ) * Creg * (3 : ℝ) ^ l *
                  (3 : ℝ) ^ ((X (latticePt n z) ω : ℝ) / 4) *
                    chainOscillation M m ξ n z (l + 1) ω := by
  obtain ⟨kC, C1, Creg, γSS, -, -, hCreg, hγSS, hγ32, hcap, hmain⟩ := liholder_main d cstar hc
  refine ⟨Creg, γSS, hCreg, hγSS, hγ32, fun γ hγ M hM l ↦ ?_⟩
  have hα1 : (1 / 2 : ℝ) ≤ 1 - Creg * Real.sqrt γ := by
    have h1 : Creg * Real.sqrt γ ≤ Creg * Real.sqrt γSS :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by linarith)
    linarith
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hmeas, -, -, hpath, hexp⟩ := hmain γ hγ M hM (l + 1) (1 / 2) (by norm_num) hα1
  have hC0 : 0 < Creg := by linarith
  have hk : ((⌈Creg⌉₊ + 1 : ℕ) : ℝ) ≤ Creg + 2 := by
    push_cast; linarith [Nat.ceil_lt_add_one hC0.le]
  have hmom : ∀ X : (ℤ → ShellField d) → ℕ, (∀ lam : ℝ, 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((1 + Creg) * Real.exp (lam * ((⌈Creg⌉₊ + 1 : ℕ) : ℝ)))) →
      ∀ r : ℝ, 1 ≤ r → r ≤ (2 * Creg * γ * Real.log 3)⁻¹ →
        ∫⁻ ω, ENNReal.ofReal (((3 : ℝ) ^ ((X ω : ℝ) / 4)) ^ r) ∂M.P.toMeasure ≤
          ENNReal.ofReal (((1 + Creg) * (3 : ℝ) ^ ((Creg + 2) / 4)) ^ r) := by
    intro X hX r hr hrγ
    have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hlam : r * (Real.log 3 / 4) ≤ (8 * Creg * γ)⁻¹ := by
      have h1 : r * (2 * Creg * γ * Real.log 3) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hrγ (show 0 ≤ 2 * Creg * γ * Real.log 3 by positivity)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      rw [← one_div, le_div_iff₀ (by positivity)]
      linear_combination h1
    have := lifaces_scale_moment M.P.toMeasure (fun ω ↦ (X ω : ℝ)) (Creg := Creg) (K₀ := 1)
      (fun lam h0 hl ↦ (hX lam h0 hl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk h0)) (by linarith))))
      zero_le_one hC0.le hr hlam
    simp only [one_mul] at this
    rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3) ((Creg + 2) / 4),
      show Real.log 3 * ((Creg + 2) / 4) = Real.log 3 / 4 * (Creg + 2) by ring]
  refine ⟨_, hmeas, fun y r hr hrγ ↦ hmom _ (fun lam h0 hl ↦ hexp rfl y lam h0 hl) r hr hrγ,
    fun m n z hlm hsub ↦ ?_⟩
  filter_upwards [hpath (latticePt n z) m hlm hsub] with ω hω ξ x hx x' hx'
  obtain ⟨v, hvc, hvu, hv⟩ := hω ξ
  rw [add_sub_cancel_right] at hvc hvu hv
  obtain ⟨hcont, -, hae⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  have hUm : cube (latticePt n z) l ⊆ cube (0 : Vec d) m :=
    (compare_cube_mono _ (by omega)).trans hsub
  have heq : Set.EqOn (continuousSolution M m ξ ω) v (cube (latticePt n z) l) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hUm hae) hvu.symm)
      (cube_isDomain (latticePt n z) l).1 hcont.continuousOn hvc
  rw [heq hx, heq hx']
  have hosc : 0 ≤ chainOscillation M m ξ n z (l + 1) ω := by
    unfold chainOscillation cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On
    positivity
  exact ((hv x hx x' hx').2).trans (ljupA_holder_diam (by linarith) hosc hx hx')

end LagrangianIntermittency
