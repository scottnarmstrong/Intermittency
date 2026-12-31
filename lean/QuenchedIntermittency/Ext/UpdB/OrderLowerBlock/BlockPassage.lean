module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OneBlock
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Descent

/-! # One block and the spacer below it, for fixed fields

Section 11, Step 6e (`12-order.tex:343–346`), the deterministic part of (e.ord6.step): the passage
through one block (`OrderBlock.exists_block_inner`), from `x + □_{l+2}` to the inner cube `x + □_v`,
followed by the descent through the spacer to `x + □_c`. The slope is multiplied by `1 + T` and the
excess decays by `3^{-(v-c)/4}`, up to the errors.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderBlock

namespace QuenchedIntermittency.OrderLowerBlock

/-- **The deterministic step.** The constants `g₀`, `ε₀`, `C₉` depend only on the dimension; the
volume factor of the depth `N` of the block occurs only in `C₅`, in front of a product of two small
quantities. The error `R` collects the defects of the responses, the drifts and the sums of the
homogenization errors: those of `a` over the block, those of `a + F` over the spacer. -/
theorem exists_block_passage (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (g₀ : ℕ) (ε₀ C₉ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ C₉ ∧ ∀ N : ℕ, ∃ C₅ : ℝ, 1 ≤ C₅ ∧
      ∀ (x : Vec d) (l v c m' : ℤ), l = v + N → c + g₀ ≤ v → l + 2 ≤ m' →
      ∀ (a : CoeffField d) (F Fa Fb Fo : Vec d → Mat d),
      (∀ i j, ContDiff ℝ 2 fun y ↦ F y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fa y i j) →
      (∀ i j, ContDiff ℝ 2 fun y ↦ Fb y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fo y i j) →
      (∀ y, matTranspose (F y) = -F y) → (∀ y, F y = Fa y + Fb y + Fo y) →
      IsUniformlyElliptic (cube x l) a → IsUniformlyElliptic (cube x m') (fun y ↦ a y + F y) →
      ∀ ν : ℝ, 0 < ν → (∀ p, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ p, symmPart (a p + F p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℤ → ℝ, (∀ r, 0 < s r) → s (l + 2) ≤ 2 * s l →
      ∀ H : ℤ → Mat d, (∀ r, matTranspose (H r) = -H r) →
      homogErrorS (1 / 64) 1 x l (fun y ↦ a y + F y - H l) (s l) ≤ 1 →
      homogErrorS (1 / 64) 1 x (l + 2) (fun y ↦ a y + F y - H (l + 2)) (s (l + 2)) ≤ 1 →
      let S := ∑ r ∈ Finset.Icc v l, homogErrorS (1 / 64) 1 x r a σ
      let S' := ∑ r ∈ Finset.Icc c v, homogErrorS (1 / 64) 1 x r (fun y ↦ a y + F y - H r) (s r)
      ∀ β βo : ℝ, 0 ≤ β → 0 ≤ βo → C₅ * β ≤ 1 →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv F y) ≤ σ * β * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ cube x l, ∀ z ∈ cube x l, vecNorm (skewFieldDiv F y - skewFieldDiv F z) ≤
        σ * β * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv Fo y) ≤ σ * βo * (3 : ℝ) ^ (-l)) →
      ∀ ψa ψb : Fin d → H10Function (cube x l),
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψa i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fa y) (basisVec i))) →
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψb i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fb y) (basisVec i))) →
      ∀ (T : Mat d) (R : ℝ), R ≤ ε₀ →
      activeDefect x v T (fun i ↦ (ψa i).toH1Function.toFun) +
          bufferDefect x v (fun i ↦ (ψb i).toH1Function.toFun) +
          innerOscillation x l (fun i ↦ (ψa i).toH1Function.toFun)
            (fun i ↦ (ψb i).toH1Function.toFun) + βo +
          C₅ * (homogErrorS (1 / 64) 1 x l a σ * β) + S + S' ≤ R →
      ∀ u : H1Function (cube x m'), IsDivFormWeakSolutionOn (fun y ↦ a y + F y) (cube x m') u 0 →
      let ξ := cubeSlope x (l + 2) u.toFun
      let E := cubeExcess x (l + 2) u.toFun
      vecNorm (matVecMul T ξ) ≤ vecNorm ξ →
      vecNorm (cubeSlope x c u.toFun - matVecMul (1 + T) ξ) ≤ C₉ * E + C₉ * R * (vecNorm ξ + E) ∧
        cubeExcess x c u.toFun ≤
          C₉ * (3 : ℝ) ^ (-(((v : ℝ) - c) / 4)) * E + C₉ * R * (vecNorm ξ + E) := by
  obtain ⟨ε₁, C₁, hε₁, hε₁', hC₁, hinner⟩ := exists_block_inner d hd
  obtain ⟨k, ε₂, C₂, hε₂, hε₂', hC₂, hdesc⟩ := exists_centred_descent d
  have hC₁₀ := zero_le_one.trans hC₁
  have hC₂₀ := zero_le_one.trans hC₂
  refine ⟨k, min ε₁ ε₂, C₁ + C₂ * (2 + 3 * C₁), lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁', ?_, ?_⟩
  · have : 0 ≤ C₂ * (2 + 3 * C₁) := by positivity
    linarith only [this, hC₁]
  intro N
  obtain ⟨C₅, hC₅, hinner⟩ := hinner N
  refine ⟨C₅, hC₅, ?_⟩
  intro x l v c m' hlv hcv hlm a F Fa Fb Fo hF hFa hFb hFo hsk hsum ha haF ν hν hsa hsF σ hσ s hs hss
    H hH hEl hEl' S S' β βo hβ hβo hβ₁ hb hbL hbo ψa ψb hψa hψb T R hRε hR u hu ξ E hT
  have hC₅₀ := zero_le_one.trans hC₅
  have hsub : cube x (l + 2) ⊆ cube x m' := compare_cube_mono x hlm
  have he (r : ℤ) : 0 ≤ homogErrorS (1 / 64) 1 x r a σ := homogErrorS_nonneg (by norm_num) ..
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ he r
  have hS₀' : 0 ≤ S' := Finset.sum_nonneg fun r _ ↦ homogErrorS_nonneg (by norm_num) ..
  have hA₀ := activeDefect_nonneg x v T fun i ↦ (ψa i).toH1Function.toFun
  have hτ₀ := bufferDefect_nonneg x v fun i ↦ (ψb i).toH1Function.toFun
  have hm₀ := innerOscillation_nonneg x l (fun i ↦ (ψa i).toH1Function.toFun)
    fun i ↦ (ψb i).toH1Function.toFun
  have hp₀ : 0 ≤ C₅ * (homogErrorS (1 / 64) 1 x l a σ * β) :=
    mul_nonneg hC₅₀ (mul_nonneg (he l) hβ)
  have hR₁ : R ≤ ε₁ := hRε.trans (min_le_left _ _)
  have hR₂ : R ≤ ε₂ := hRε.trans (min_le_right _ _)
  have hR₀ : 0 ≤ R := by linarith only [hR, hS₀, hS₀', hA₀, hτ₀, hm₀, hp₀, hβo]
  have hR1 : R ≤ 1 := hR₁.trans hε₁'
  -- the block
  let w := u.restrict (cube_isDomain x (l + 2)).1 hsub
  have hw := isDivFormWeakSolutionOn_restrict (cube_isDomain x (l + 2)).1 hsub hu
  have h₁ := hinner x l v hlv a F Fa Fb Fo hF hFa hFb hFo hsk hsum ha
    (compare_isUniformlyElliptic_mono haF hsub) ν hν (.of_forall hsa) (.of_forall hsF) σ (s l)
    (s (l + 2)) hσ (hs l) (hs (l + 2)) hss (H l) (H (l + 2)) (hH l) (hH (l + 2)) hEl hEl'
    (show S ≤ ε₁ by linarith only [hR, hR₁, hS₀', hA₀, hτ₀, hm₀, hp₀, hβo]) β βo hβ hβo hβ₁
    (by linarith only [hR, hR1, hS₀, hS₀', hA₀, hτ₀, hm₀, hp₀]) hb hbL hbo ψa ψb hψa hψb T
    (by linarith only [hR, hR1, hS₀, hS₀', hA₀, hτ₀, hβo, hp₀]) w hw
  have hξ₀ : 0 ≤ vecNorm ξ := vecNorm_nonneg _
  have hE₀ : 0 ≤ E := cubeExcess_nonneg _ _ _
  set Φ := vecNorm ξ + E with hΦ
  have hΦ₀ : 0 ≤ Φ := add_nonneg hξ₀ hE₀
  have hfit : cubeFit 1 x (l + 2) u.toFun = Φ := by rw [cubeFit, one_mul]
  set ξv := cubeSlope x v u.toFun with hξv
  set Ev := cubeExcess x v u.toFun with hEv
  have hEv₀ : 0 ≤ Ev := cubeExcess_nonneg _ _ _
  have h₂ : vecNorm (ξv - matVecMul (1 + T) ξ) + Ev ≤ C₁ * (E + R * Φ) := by
    refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC₁₀)
    change _ * cubeFit 1 x (l + 2) u.toFun ≤ _
    rw [hfit]
    refine mul_le_mul_of_nonneg_right ?_ hΦ₀
    change _ + S ≤ R
    linarith only [hR, hS₀']
  have hd₀ := vecNorm_nonneg (ξv - matVecMul (1 + T) ξ)
  -- the slope on the inner cube
  have hTξ : matVecMul (1 + T) ξ = ξ + matVecMul T ξ := by
    rw [add_matVecMul]
    exact congrArg (· + _) (Matrix.one_mulVec ξ)
  have hRΦ : R * Φ ≤ Φ := mul_le_of_le_one_left hΦ₀ hR1
  let α := (2 + 2 * C₁) * Φ
  have hα : cubeFit 1 x v u.toFun ≤ α := by
    rw [cubeFit, one_mul]
    have h3 := chain_vecNorm_add_le (ξv - matVecMul (1 + T) ξ) (matVecMul (1 + T) ξ)
    rw [sub_add_cancel] at h3
    have h4 := chain_vecNorm_add_le ξ (matVecMul T ξ)
    rw [← hTξ] at h4
    have h5 : C₁ * (E + R * Φ) ≤ C₁ * (2 * Φ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hRΦ, hΦ, hξ₀]) hC₁₀
    change vecNorm ξv + Ev ≤ (2 + 2 * C₁) * Φ
    linarith only [h₂, h3, h4, h5, hT, hΦ, hE₀]
  -- the spacer
  have h₃ := hdesc x c v m' (by exact_mod_cast hcv) (by omega) (fun y ↦ a y + F y) haF s
    (fun r _ ↦ hs r) H (fun r _ ↦ hH r) u hu
    (show S' ≤ ε₂ by linarith only [hR, hR₂, hS₀, hA₀, hτ₀, hm₀, hp₀, hβo]) α hα
  obtain ⟨h₄, h₅⟩ := h₃
  change _ ≤ C₂ * (Ev + α * S') at h₄
  change _ ≤ C₂ * (_ * Ev + α * S') at h₅
  have hS'R : S' ≤ R := by linarith only [hR, hS₀, hA₀, hτ₀, hm₀, hp₀, hβo]
  have hα₀ : 0 ≤ α := by positivity
  have hαS : α * S' ≤ (2 + 2 * C₁) * (R * Φ) := by
    refine (mul_le_mul_of_nonneg_left hS'R hα₀).trans_eq ?_
    dsimp only [α]; ring
  have hEv₁ : Ev ≤ C₁ * (E + R * Φ) := by linarith only [h₂, hd₀]
  have hRΦ₀ : 0 ≤ R * Φ := mul_nonneg hR₀ hΦ₀
  constructor
  · have h6 := chain_vecNorm_add_le (cubeSlope x c u.toFun - ξv) (ξv - matVecMul (1 + T) ξ)
    rw [sub_add_sub_cancel] at h6
    have h7 : C₂ * (Ev + α * S') ≤ C₂ * (C₁ * (E + R * Φ) + (2 + 2 * C₁) * (R * Φ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hEv₁ hαS) hC₂₀
    have h8 : 0 ≤ C₂ * (2 + 2 * C₁) * E := by positivity
    linarith only [h6, h₄, h7, h₂, hEv₀, h8]
  · set ρ := (3 : ℝ) ^ (-(((v : ℝ) - c) / 4)) with hρ
    have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg three_pos.le _
    have hρ₁ : ρ ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : (c : ℝ) ≤ v := by exact_mod_cast (show c ≤ v by omega)
      linarith only [this]
    have h7 : ρ * Ev ≤ C₁ * (ρ * E) + C₁ * (R * Φ) := by
      have h8 := mul_le_mul_of_nonneg_left hEv₁ hρ₀
      have h9 := mul_le_mul_of_nonneg_right hρ₁ (mul_nonneg hC₁₀ hRΦ₀)
      linarith only [h8, h9]
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h7 hαS) hC₂₀
    have h9 : 0 ≤ C₂ * (2 + 2 * C₁) * (ρ * E) := by positivity
    have h10 : 0 ≤ C₁ * (ρ * E) := by positivity
    have h11 : 0 ≤ C₁ * (R * Φ) := by positivity
    linarith only [h₅, h8, h9, h10, h11]

end QuenchedIntermittency.OrderLowerBlock
