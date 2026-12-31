module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import AnomalousScaling.Frozen.Defs.cellIndex
import LagrangianIntermittency.Affine.Harmonic.Remainder
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Peclet.Holder.Main

/-! # (e.law.remainder) for all cells, with the Hölder estimate of SS (`11-law.tex:19-23`)

`affBind_pointwise` is the almost sure input of Step 3: `affHarm_remainder` on every cell
`Q ∈ 𝒞_n(□_{m-2})`, with the Hölder constant `C_reg 3^{X/4}` of `liholder_main`, together with the
exponential moment of the scale separation `X`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Affine

/-- There are `C, γ₀, C_reg`, depending only on `d` and `c*`, such that for `γ ≤ γ₀`, `K ≥ 1` and
`j = n + 3K ≤ m - 5`, each cell `y + □_n` has a random scale `Z` with
`E e^{λZ} ≤ (1+C_reg) e^{λ(⌈C_reg⌉+1)}` for `λ ≤ (8 C_reg γ)⁻¹`, and almost surely, on every cell,
`3^{-n} sup_{y+□_{n+K}} |u x - u x' - 𝔹_Qξ·(x-x')| ≤ C (3^{4K} a^θ (a + Hμ)^{1-θ} + 3^{-K} μ)`,
where `θ = 1/(d+1)`, `a = C ℰ_j (1+ℰ_{j+2})² M_{j+2}`, `μ = M_{j+2} + a`, `H = C_reg 3^{Z/4}`. -/
theorem affBind_pointwise (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γ₀ Creg : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ 1 ≤ Creg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
      haveI : NeZero d := ⟨by omega⟩
      ∀ (m n K : ℤ), 1 ≤ K → n + 3 * K + 3 ≤ m - 2 → ∀ ξ : Vec d,
      ∃ Z : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℕ,
        (∀ y, Measurable (Z y)) ∧
        (∀ y (lam : ℝ), 0 ≤ lam → lam ≤ (8 * Creg * γ)⁻¹ →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z y ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal ((1 + Creg) * Real.exp (lam * ((⌈Creg⌉₊ + 1 : ℕ) : ℝ)))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d n (m - 2),
          let N := chainOscillation M m ξ n y (n + 3 * K + 2) ω
          let a := C * cubeError M m (latticePt n y) (n + 3 * K) (1 / 32) ω *
            (1 + cubeError M m (latticePt n y) (n + 3 * K + 2) (1 / 32) ω) ^ 2 * N
          let H := Creg * (3 : ℝ) ^ ((1 - 1 / 2) * (Z y ω : ℝ) / 2)
          (3 : ℝ) ^ (-n) * (⨆ x ∈ cube (latticePt n y) (n + K),
              ⨆ x' ∈ cube (latticePt n y) (n + K),
              ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x' -
                vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
                  (x - x')|).toReal ≤
            C * ((3 : ℝ) ^ (4 * K) * (a ^ (1 / ((d : ℝ) + 1)) *
                (a + H * (N + a)) ^ (1 - 1 / ((d : ℝ) + 1))) + (3 : ℝ) ^ (-K) * (N + a)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γA, hC, hγA, hrem⟩ := affHarm_remainder d hd cstar hc
  obtain ⟨kC, C1, Creg, γS, -, -, hCreg, hγS, -, hcap, hhol⟩ := liholder_main d cstar hc
  refine ⟨C, min γA γS, Creg, hC, lt_min hγA hγS, hCreg, fun γ hγ hγ0 M hM m n K hK hjm ξ ↦ ?_⟩
  have hα : (1 : ℝ) / 2 ≤ 1 - Creg * Real.sqrt γ := by
    have h1 : Creg * Real.sqrt γ ≤ Creg * Real.sqrt γS := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hγ0.trans (min_le_right _ _))) (zero_le_one.trans hCreg)
    linarith
  obtain ⟨hZm, -, -, hHol, hexp⟩ :=
    hhol γ (hγ0.trans (min_le_right _ _)) M hM (n + 3 * K) (1 / 2) (by norm_num) hα
  refine ⟨_, fun y ↦ hZm (latticePt n y), fun y ↦ hexp rfl (latticePt n y), ?_⟩
  rw [ae_all_iff]
  intro y
  have hsubj : cube (latticePt n (y : Fin d → ℤ)) (n + 3 * K) ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (d := d) (n := n) (m := m) (j := n + 3 * K) (by omega) y.2
  have hsubj2 : cube (latticePt n (y : Fin d → ℤ)) (n + 3 * K + 2) ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (d := d) (n := n) (m := m) (j := n + 3 * K + 2) (by omega) y.2
  filter_upwards [hHol (latticePt n y) m (by omega) hsubj] with ω hω
  obtain ⟨v, hvc, hvae, hv⟩ := hω ξ
  intro N a H
  have hH1 : 1 ≤ H := by
    refine one_le_mul_of_one_le_of_one_le hCreg (Real.one_le_rpow (by norm_num) ?_)
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have key := hrem γ hγ (hγ0.trans (min_le_left _ _)) M hM m n K hK (latticePt n y) hsubj2 ω ξ H
    hH1 (affHarm_holder_of_rep M m ξ ω (latticePt n y) (n + 3 * K) H hsubj
      ⟨v, hvc, hvae, fun x hx z hz ↦ (hv x hx z hz).2⟩)
  rw [affHarm_chainOscillation M m ξ n y (n + 3 * K + 2) ω hsubj2] at key
  have eθ : (d : ℝ) / ((d : ℝ) + 1) = 1 - 1 / ((d : ℝ) + 1) := by
    field_simp
    ring
  rw [eθ] at key
  have h3n : (0 : ℝ) < (3 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hN0 : 0 ≤ N := mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have ha0 : 0 ≤ a := by
    have : 0 ≤ cubeError M m (latticePt n y) (n + 3 * K) (1 / 32) ω :=
      homogErrorS_nonneg (by norm_num) ..
    exact mul_nonneg (mul_nonneg (mul_nonneg hC this) (sq_nonneg _)) hN0
  have hμ0 := add_nonneg hN0 ha0
  set G : ℝ := C * ((3 : ℝ) ^ (4 * K) * (a ^ (1 / ((d : ℝ) + 1)) *
    (a + H * (N + a)) ^ (1 - 1 / ((d : ℝ) + 1))) + (3 : ℝ) ^ (-K) * (N + a)) with hGdef
  have hG0 : 0 ≤ G :=
    mul_nonneg hC (add_nonneg (mul_nonneg (zpow_pos (by norm_num) _).le
      (mul_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg
        (add_nonneg ha0 (mul_nonneg (zero_le_one.trans hH1) hμ0)) _)))
      (mul_nonneg (zpow_pos (by norm_num) _).le hμ0))
  have hSle : (⨆ x ∈ cube (latticePt n y) (n + K), ⨆ x' ∈ cube (latticePt n y) (n + K),
      ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x' -
        vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) (x - x')|) ≤
      ENNReal.ofReal (G / (3 : ℝ) ^ (-n)) := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun x' hx' ↦ ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ h3n, mul_comm]
    exact (key x hx x' hx').trans_eq (by rw [hGdef]; ring)
  have h1 := ENNReal.toReal_le_of_le_ofReal (div_nonneg hG0 h3n.le) hSle
  rw [le_div_iff₀ h3n, mul_comm] at h1
  exact h1

end LagrangianIntermittency.Affine
