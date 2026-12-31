module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.inviscid_selection
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Paths.Cells.Rate

import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Frozen.path_exponents_fixed

/-!
# The upper rate of the cells, with the constants of the path theorem

Proposition 12.1 (`sections/12-paths.tex:9-15`), stated together with Theorem 3.20, with common constants `c` and `γ₀`
and the same exponents `ξ_p`. The conclusion of Theorem 3.20 is `ScalarMultifractal.path_exponents_fixed`; both
statements persist if the two constants are decreased.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- **Proposition 12.1 (upper rate of the cells), with the constants `c` and `γ₀` of Theorem 3.20**.

The first clause after the definitions of `J` and `Javg` is the proposition: for every law with `γ ≤ γ₀`, every
`p ∈ [2, c(γh)^{-1/2}]` and every unit vector `e'` (the paper's `𝒮_p` is formed with a fixed one), the structure functions
`𝒮_p(m; n)` are positive and finite at every `ν > 0` and `m ≥ n + 2`; the supremum `upperCellRate` of `log₃ 𝒮_p(m; n) / N` over
`m - n = N`, `ν > 0`, `ϱ_{n+2} ≤ 1/h`, taken in the extended reals, is a real number for every `N ≥ 2`; and it tends to `ξ_p` as
`N → ∞`. For `N < 2` the structure function is not defined, and the supremum is over the empty family. Every other clause is
the conclusion of Theorem 3.20, as in `path_exponents_fixed`, for the same `c`, `γ₀` and `ξ_p`. -/
theorem path_exponents_fixed_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let nuZero : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
    ∃ c γ0 : ℝ, ∃ hγ032 : γ0 ≤ 1 / 32, 0 < c ∧ 0 < γ0 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγ0 : γ ≤ γ0),
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγ0.trans hγ032⟩
      let h : ℝ := blockLength κ γ
      let pmax : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∃ κ' Csel : ℝ, 0 < κ' ∧ κ' < 1 ∧ 0 < Csel ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ s₀ : ℤ → ℝ,
        (∀ m, 0 < s₀ m ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) nuZero (𝓝 (s₀ m))) ∧
      let u : {v : ℝ // 0 < v} → ℤ → Vec d → (ℤ → ShellField d) → Vec d → ℝ :=
        fun ν m ξ ω ↦ TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
          (coeffField ν.1 m ω)
          (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0
      (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m →
        ∀ p : ℝ, 1 ≤ p →
          (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v})
              (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
            eLpNorm (fun x ↦ u t m ξ ω x - u t' m ξ ω x) ⊤
              (volume.restrict (cube 0 m))) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
            ENNReal.ofReal (Csel * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ *
              (ν.1 / s₀ m) ^ (κ' / p))) ∧
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pmax, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ p ∈ Set.Icc 2 pmax,
      let J : Fin 3 → ABKModel d → ℤ → ℤ → Vec d → ℝ≥0∞ := fun i M' m n ξ ↦
        ![lagStructureFn M' hd hγ' p m n ξ, lagMaxStructureFn M' hd hγ' p m n ξ,
          lagDissipationFn M' hd hγ' p m n ξ] i
      let Javg : Fin 3 → ABKModel d → ℤ → ℤ → ℝ≥0∞ := fun i M' m n ↦
        ![lagStructureFnAvg M' hd hγ' p m n, lagMaxStructureFnAvg M' hd hγ' p m n,
          lagDissipationFnAvg M' hd hγ' p m n] i
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ (m n : ℤ) (hl : n + 2 ≤ m) (ν : {v : ℝ // 0 < v}),
          0 < structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl ∧
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hl < ⊤) ∧
        (∀ N : ℤ, 2 ≤ N → ∃ r : ℝ, upperCellRate M κ γ cstar e' p N = r) ∧
        Tendsto (upperCellRate M κ γ cstar e' p) atTop (𝓝 (ξe p : EReal))) ∧
      (∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ),
        Tendsto (fun k ↦ m k - n k) atTop atTop →
        (∀ k, ν k ≤ s₀ (m k)) →
        Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ (κ' / p)) atTop (𝓝 0) →
        let Mk : ℕ → ABKModel d := fun k ↦ { M with nu := ν k, nu_pos := hν k }
        (∀ᶠ k in atTop,
          0 < diffusiveTime (Mk k) (n k) ∧
          0 < diffusiveTime (Mk k) (m k) ∧
          diffusiveTime (Mk k) (n k) ≠ diffusiveTime (Mk k) (m k)) ∧
        (∀ᶠ k in atTop,
          ∀ (π : Measure (Vec d)) [IsFiniteMeasure π],
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagStructureFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π) ∧
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagMaxStructureFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π) ∧
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagDissipationFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π)) ∧
        ∀ i : Fin 3,
          (∀ᶠ k in atTop, (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
              0 < J i (Mk k) (m k) (n k) ξ ∧ J i (Mk k) (m k) (n k) ξ < ⊤) ∧
            0 < Javg i (Mk k) (m k) (n k) ∧ Javg i (Mk k) (m k) (n k) < ⊤) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            |Real.logb 3 ((3 : ℝ) ^ (-(n k : ℝ) * p) * (J i (Mk k) (m k) (n k) ξ).toReal) /
              ((m k - n k : ℤ) : ℝ) - ξe p| ≤ ε) ∧
          Tendsto (fun k ↦ Real.logb 3 ((3 : ℝ) ^ (-(n k : ℝ) * p) *
            (Javg i (Mk k) (m k) (n k)).toReal) / ((m k - n k : ℤ) : ℝ)) atTop (𝓝 (ξe p)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            |Real.log ((3 : ℝ) ^ (-(m k : ℝ) * p) * (J i (Mk k) (m k) (n k) ξ).toReal) /
              Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k)) -
                (p - ξe p) / (2 - γ)| ≤ ε) ∧
          Tendsto (fun k ↦ Real.log ((3 : ℝ) ^ (-(m k : ℝ) * p) *
              (Javg i (Mk k) (m k) (n k)).toReal) /
              Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k))) atTop
            (𝓝 ((p - ξe p) / (2 - γ)))) ∧
      ∀ i : Fin 3,
        let Jsup : ℕ → Vec d → ℝ≥0∞ := fun N ξ ↦ limsup (fun ν : {v : ℝ // 0 < v} ↦
          J i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ)) ξ) nuZero
        let Jinf : ℕ → Vec d → ℝ≥0∞ := fun N ξ ↦ liminf (fun ν : {v : ℝ // 0 < v} ↦
          J i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ)) ξ) nuZero
        let Jsupavg : ℕ → ℝ≥0∞ := fun N ↦ limsup (fun ν : {v : ℝ // 0 < v} ↦
          Javg i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ))) nuZero
        let Jinfavg : ℕ → ℝ≥0∞ := fun N ↦ liminf (fun ν : {v : ℝ // 0 < v} ↦
          Javg i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ))) nuZero
        (∀ᶠ N : ℕ in atTop, (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            0 < Jsup N ξ ∧ Jsup N ξ < ⊤ ∧ 0 < Jinf N ξ ∧ Jinf N ξ < ⊤) ∧
          0 < Jsupavg N ∧ Jsupavg N < ⊤ ∧ 0 < Jinfavg N ∧ Jinfavg N < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsup N ξ).toReal) / N - ξe p| ≤ ε ∧
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinf N ξ).toReal) / N - ξe p| ≤ ε) ∧
        Tendsto (fun N : ℕ ↦ Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsupavg N).toReal) / N)
          atTop (𝓝 (ξe p)) ∧
        Tendsto (fun N : ℕ ↦ Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinfavg N).toReal) / N)
          atTop (𝓝 (ξe p)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, γ₁, hγ₁32, hc₁, hγ₁, H₁⟩ := path_exponents_fixed d hd cstar hcstar κ hκ
  obtain ⟨c₂, γ₂, hc₂, hγ₂, H₂⟩ := tendsto_upperCellRate d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, -, HB⟩ := exconv_blockLength_threshold hκ.1 0 one_pos
  refine ⟨min c₁ c₂, min γ₁ (min γ₂ γ₃), (min_le_left _ _).trans hγ₁32, lt_min hc₁ hc₂, lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun γ hγ hle ↦ ?_⟩
  have hle₂ := hle.trans (min_le_right _ _)
  have hR : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (HB γ hγ (hle₂.trans (min_le_right _ _))).1) _
  obtain ⟨κ', Csel, h₁, h₂, h₃, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _))
  refine ⟨κ', Csel, h₁, h₂, h₃, fun M hM hrot ↦ ?_⟩
  obtain ⟨s₀, hs₀, hsel, ξe, hξ, H₁⟩ := H₁ M hM hrot
  have hsub : ∀ p ∈ Set.Icc 2 (min c₁ c₂ * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ))),
      p ∈ Set.Icc 2 (c₁ * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ))) := fun p hp ↦
    ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)⟩
  exact ⟨s₀, hs₀, hsel, ξe, fun p hp ↦ hξ p (hsub p hp), fun p hp ↦
    ⟨H₂ γ hγ (hle₂.trans (min_le_left _ _)) M hM hrot p hp.1
      (hp.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)) (ξe p) (hξ p (hsub p hp)).1, H₁ p (hsub p hp)⟩⟩

end ScalarMultifractal
