module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.HomogDet.Transport
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Descent
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The inner chain and the readout of one block

Step 5d(v) of Section 11 (`sections/12-order.tex:211–213`): the homogeneous part of
the splitting is read on the inner cube, compared with the affine function of the
large cube. The second statement is the algebra that turns the two bounds at
`sections/12-order.tex:216–217` into the block bound.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

/-- A solution at oscillation distance `Y` from an affine function of slope `ξ` keeps this
slope on the smaller cubes, up to `Y` and the error sum. The constant does not see the depth. -/
theorem exists_inner_chain (d : ℕ) [NeZero d] :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ C ∧ ∀ (x : Vec d) (v l : ℤ), v ≤ l →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube x l) a → ∀ σ : ℝ, 0 < σ →
      ∀ w : H1Function (cube x l), IsDivFormWeakSolutionOn a (cube x l) w 0 →
      let S := ∑ r ∈ Finset.Icc v l, homogErrorS (1 / 64) 1 x r a σ
      S ≤ ε → ∀ (κ : ℝ) (ξ : Vec d) (Y α : ℝ),
      cubeOscillation (cube x l) l (fun y ↦ w.toFun y + (-1 : ℝ) * affineEval κ ξ y) ≤ Y →
      vecNorm ξ + 15 * Y ≤ α →
      vecNorm (cubeSlope x v w.toFun - ξ) + cubeExcess x v w.toFun ≤ C * (Y + α * S) := by
  obtain ⟨k, ε, C, hε, hε₁, hC, hdesc⟩ := exists_centred_descent d
  let D := ((3 : ℝ) ^ (d + 1)) ^ k
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hC₀ := zero_le_one.trans hC
  refine ⟨ε, 30 * D + 45 * C, hε, hε₁, by linarith only [hD, hC], ?_⟩
  intro x v l hvl a ha σ hσ w hw S hS κ ξ Y α hY hα
  let f := fun y ↦ w.toFun y + (-1 : ℝ) * affineEval κ ξ y
  have hf : MemLp f 2 (volume.restrict (cube x l)) :=
    w.memL2.add ((memLp_affine x l κ ξ).const_mul (-1))
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ homogErrorS_nonneg (by norm_num) ..
  have hY₀ : 0 ≤ Y := (oscillation_nonneg _ _ _).trans hY
  have hα₀ : 0 ≤ α := le_trans (by linarith only [vecNorm_nonneg ξ, hY₀]) hα
  -- the affine function does not change the readout
  have hread {r : ℤ} (hr : r ≤ l) : cubeSlope x r w.toFun - ξ = cubeSlope x r f ∧
      cubeExcess x r w.toFun ≤ cubeExcess x r f := by
    have hℓ := memLp_affine x r κ ξ
    have hw' : MemLp w.toFun 2 (volume.restrict (cube x r)) := memLp_child hr w.memL2
    constructor
    · rw [cubeSlope_add hw' (hℓ.const_mul (-1)), cubeSlope_smul (-1) hℓ, cubeSlope_affine]
      module
    · have h := cubeExcess_add_le (memLp_child hr hf) hℓ
      rw [cubeExcess_affine, add_zero] at h
      refine le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_)) h
      change _ = w.toFun y + (-1 : ℝ) * affineEval κ ξ y + affineEval κ ξ y
      ring
  by_cases hk : v + k ≤ l
  · obtain ⟨h₁, h₂⟩ := hread (le_refl l)
    have hfit := cubeFit_le_oscillation hf
    unfold cubeFit at hfit
    rw [one_mul] at hfit
    have hslope : vecNorm (cubeSlope x l w.toFun - ξ) + cubeExcess x l w.toFun ≤ 15 * Y := by
      rw [h₁]
      linarith only [hfit, h₂, hY]
    have hE := cubeExcess_nonneg x l w.toFun
    have htri := chain_vecNorm_add_le (cubeSlope x l w.toFun - ξ) ξ
    rw [sub_add_cancel] at htri
    have h := hdesc x v l l hk le_rfl a ha (fun _ ↦ σ) (fun _ _ ↦ hσ) (fun _ ↦ 0)
      (fun _ _ ↦ by simp [matTranspose]) w hw
    simp only [sub_zero] at h
    change S ≤ ε → ∀ α : ℝ, _ → _ ≤ C * (_ + α * S) ∧ _ ≤ C * (_ + α * S) at h
    obtain ⟨h₃, h₄⟩ := h hS α (by
      unfold cubeFit
      linarith only [hslope, htri, hα])
    have hθ : (3 : ℝ) ^ (-(((l : ℝ) - v) / 4)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : (v : ℝ) ≤ l := Int.cast_le.2 hvl
      linarith only [this]
    have h₅ := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hθ hE) (α * S)) hC₀
    have h₆ := chain_vecNorm_add_le (cubeSlope x v w.toFun - cubeSlope x l w.toFun)
      (cubeSlope x l w.toFun - ξ)
    rw [sub_add_sub_cancel] at h₆
    have hαS := mul_nonneg hα₀ hS₀
    have hslope' := vecNorm_nonneg (cubeSlope x l w.toFun - ξ)
    have h₇ : C * cubeExcess x l w.toFun ≤ C * (15 * Y) :=
      mul_le_mul_of_nonneg_left (by linarith only [hslope, hslope']) hC₀
    have h₈ := mul_nonneg (sub_nonneg.2 hD) hY₀
    have h₉ := mul_nonneg hC₀ hY₀
    have h₁₀ := mul_nonneg (zero_le_one.trans hD) hαS
    have h₁₁ := mul_nonneg hC₀ hαS
    linarith only [h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hslope, hE, hY₀]
  · obtain ⟨h₁, h₂⟩ := hread hvl
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hvl)
    have hnk : n ≤ k := by omega
    have h₃ := oscillation_child_le (x := x) (v := v) (n := n) (by omega : l = v + n) hf
    have h₄ : ((3 : ℝ) ^ (d + 1)) ^ n ≤ D := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hnk
    have hfit := cubeFit_le_oscillation (memLp_child hvl hf)
    unfold cubeFit at hfit
    rw [h₁]
    have h₅ := mul_le_mul h₄ hY (oscillation_nonneg _ _ _) (zero_le_one.trans hD)
    have h₆ := mul_nonneg (zero_le_one.trans hD) hY₀
    have h₇ := mul_nonneg hC₀ hY₀
    have h₈ : 0 ≤ (30 * D + 45 * C) * (α * S) := by positivity
    linarith only [hfit, h₂, h₃, h₅, h₆, h₇, h₈]

/-- **The local readout** of one block: with `Φ = |ξ| + K E`, a bound of the new slope and
excess by `K E + R Φ` gives the block factor `|1 + T| e^R`. -/
theorem block_readout {d : ℕ} (T : Mat d) (hT : 1 ≤ matrixOperatorNorm (1 + T)) {K R E E' : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hE : 0 ≤ E) (ξ ξ' : Vec d)
    (h : vecNorm (ξ' - matVecMul (1 + T) ξ) + K * E' ≤ K * E + R * (vecNorm ξ + K * E)) :
    vecNorm ξ' + K * E' ≤
      matrixOperatorNorm (1 + T) * Real.exp R * (vecNorm ξ + K * E) := by
  have hξ := vecNorm_nonneg ξ
  have hKE := mul_nonneg hK hE
  have h₁ := chain_vecNorm_add_le (ξ' - matVecMul (1 + T) ξ) (matVecMul (1 + T) ξ)
  rw [sub_add_cancel] at h₁
  have h₂ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (1 + T) ξ
  have h₃ := mul_le_mul_of_nonneg_right hT hKE
  have h₄ : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
  have hΦ : 0 ≤ matrixOperatorNorm (1 + T) * (vecNorm ξ + K * E) :=
    mul_nonneg (zero_le_one.trans hT) (add_nonneg hξ hKE)
  have h₅ := mul_le_mul_of_nonneg_right h₄ hΦ
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (add_nonneg hξ hKE)) hR
  linarith only [h, h₁, h₂, h₃, h₅, h₆]

end QuenchedIntermittency.OrderBlock
