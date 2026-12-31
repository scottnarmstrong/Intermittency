module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential

import IntermittentField.Frozen.markedMoment_witness

/-! # Proof of the theorem `exists_markedMoment_ne` (`sections/10-second.tex:142`)

By (e.F.witness), `|𝔐(A₀₁)| ≥ d₀₁ I₀₁ rᵈ - C r^{d+1}` and `|𝔐(C₀₁)|, |𝔐(C₁₀)| ≤ C r^{d+2}` with
`r = 3^{-k₀}`. Since `d₀₁ I₀₁ > 0` and `C r + C r² → 0` as `k₀ → ∞`, the two bounds are
incompatible with equality once `k₀` is large.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem exists_markedMoment_ne (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (ShellField d)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∃ kstar : ℕ, ∀ k₀ : ℕ, kstar ≤ k₀ → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
          fderiv ℝ (shellResponseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            shellResponseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂M.P.toMeasure
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂M.P.toMeasure
        𝔐A ≠ 𝔐C k₀ (k₀ + 1) ∧ 𝔐A ≠ 𝔐C (k₀ + 1) k₀ := by
  have : NeZero d := ⟨by omega⟩
  intro e₁ xstar hx 𝔥 h𝔥 h𝔥c h𝔥s haff
  obtain ⟨I, hI, H⟩ := IntermittentField.markedMoment_witness d hd μ₀
  obtain ⟨C, HC⟩ := H xstar hx 𝔥 h𝔥 h𝔥c h𝔥s haff
  set d₀₁ : ℝ := 2 * (d + 1) * (d + 3) / ((3 : ℝ) ^ d * d * (d + 2) * (d + 4)) with hd₀₁
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmain : 0 < d₀₁ * I := by
    have : 0 < d₀₁ := by
      rw [hd₀₁]
      exact div_pos (by positivity) (by positivity)
    positivity
  have hr : Tendsto (fun k : ℕ ↦ ((3 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have herr : Tendsto (fun k : ℕ ↦ C * ((3 : ℝ) ^ k)⁻¹ + C * (((3 : ℝ) ^ k)⁻¹) ^ 2) atTop
      (𝓝 0) := by
    simpa using (hr.const_mul C).add ((hr.pow 2).const_mul C)
  obtain ⟨kstar, hkstar⟩ := eventually_atTop.1 (herr.eventually_lt_const hmain)
  refine ⟨kstar, fun k₀ hk cstar hc hc' γ hγ M hM hR hlaw m ↦ ?_⟩
  intro J V L φ lap𝔥 𝔐A 𝔐C
  set r : ℝ := ((3 : ℝ) ^ k₀)⁻¹ with hrdef
  have hrpos : 0 < r := by positivity
  have hsmall : C * r + C * r ^ 2 < d₀₁ * I := hkstar k₀ hk
  have h : |𝔐A + d₀₁ * I * r ^ d| ≤ C * r ^ (d + 1) ∧
      |𝔐C k₀ (k₀ + 1)| + |𝔐C (k₀ + 1) k₀| ≤ C * r ^ (d + 2) :=
    HC k₀ cstar hc hc' γ hγ M hM hR hlaw m
  have key : ∀ B : ℝ, |B| ≤ C * r ^ (d + 2) → 𝔐A ≠ B := by
    intro B hB hAB
    have hlt := mul_lt_mul_of_pos_left hsmall (pow_pos hrpos d)
    have h1 := (abs_le.1 (hAB ▸ h.1)).2
    have h2 := (abs_le.1 hB).1
    rw [pow_succ] at h1
    rw [pow_add] at h2
    linarith
  exact ⟨key _ ((le_add_of_nonneg_right (abs_nonneg _)).trans h.2),
    key _ ((le_add_of_nonneg_left (abs_nonneg _)).trans h.2)⟩

end

end IntermittentField.Provider
