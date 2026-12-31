module

public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.pathIncrement_martingale
import LagrangianIntermittency.PathMoments.Parameters.Consequences

/-! # `S^L_p` and `D^L_p` against the maximal structure function (`sections/09:144`)

At a fixed slope: `S^L_p ≤ S^{L,*}_p` since `|𝖬_t| ≤ 𝖬*_t`, and `D^L_p ≤ (2p)^{p/2} S^{L,*}_p`
for a unit slope, by (e.process.gn) with `q = p/2` (Proposition 4.4(d)); and the `(2p)^{p/2}` step
of the upper bounds of Theorem 3.1(b) and Corollary 3.3(a), with `C ≥ √2 C_u`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `S^L_p(m,n;ξ) ≤ S^{L,*}_p(m,n;ξ)`, pointwise in the path. -/
theorem ljmom_lagStructureFn_le_max (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 0 ≤ p) (m n : ℤ) (ξ : Vec d) :
    lagStructureFn M hd hγ p m n ξ ≤ lagMaxStructureFn M hd hγ p m n ξ := by
  refine lintegral_mono fun ω ↦ mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono fun w ↦ ?_) _
  dsimp only
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
  refine ENNReal.rpow_le_rpow ?_ hp
  exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ≥0) (diffusiveTime M n).toNNReal) ↦
    ENNReal.ofReal |pathIncrement (cube 0 m) (continuousSolution M m ξ ω) s w|)
    (diffusiveTime M n).toNNReal ⟨zero_le, le_rfl⟩

/-- `D^L_p(m,n;ξ) ≤ (2p)^{p/2} S^{L,*}_p(m,n;ξ)` for `p ≥ 2` and a unit slope. -/
theorem ljmom_lagDissipationFn_le_max (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) {p : ℝ} (hp : 2 ≤ p)
    (m n : ℤ) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    lagDissipationFn M hd hγ p m n ξ ≤
      ENNReal.ofReal ((2 * p) ^ (p / 2)) * lagMaxStructureFn M hd hγ p m n ξ := by
  have : NeZero d := ⟨by omega⟩
  have h := IntermittentField.ivbridge_regEvent_properties M hM hc
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  rw [lagMaxStructureFn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hΩ.mono fun ω hω ↦ ?_)
  unfold quenchedLagDissipationFn quenchedLagMaxStructureFn startAverage
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  have hgn := (LagrangianIntermittency.pathIncrement_martingale hd hγ M m hω ξ hξ).2.2.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (cube_sub_two_subset 0 m) hgn] with x hx
  have hq := (hx.2.2 (diffusiveTime M n).toNNReal (p / 2) (by linarith)).2
  rwa [show 4 * (p / 2) = 2 * p by ring, show 2 * (p / 2) = p by ring] at hq

/-- Both upper bounds from (e.mp.upper) for `S` and `D ≤ (2p)^{p/2} S`, where `s = 3^{-np}`. -/
theorem ljmom_upper_of_max {cstar γ R Cu C p : ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    {n m : ℤ} (hnm : n + 2 ≤ m) (hR : molecularRatio M.nu γ cstar (n + 2) ≤ R) (hp : 2 ≤ p)
    (hCu0 : 0 ≤ Cu) (hC : Real.sqrt 2 * Cu ≤ C) {S D : ℝ≥0∞}
    (hD : D ≤ ENNReal.ofReal ((2 * p) ^ (p / 2)) * S)
    (hS : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * S ≤
      ENNReal.ofReal ((Cu * Real.sqrt p) ^ p * Real.exp (growthExponent d p *
        height M.nu γ cstar m n + Cu / blockLength κ γ * growthExponent d p *
          heightError R (height M.nu γ cstar m n)))) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * S ≤
        ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p *
          height M.nu γ cstar m n + C / blockLength κ γ * growthExponent d p *
            heightError R (height M.nu γ cstar m n))) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * D ≤
        ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p *
          height M.nu γ cstar m n + C / blockLength κ γ * growthExponent d p *
            heightError R (height M.nu γ cstar m n))) := by
  have hp0 : 0 ≤ p := by linarith
  have hCuC' : Cu ≤ C :=
    (le_mul_of_one_le_left hCu0 (Real.one_le_sqrt.2 one_le_two)).trans hC
  obtain ⟨-, hH, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
    (ν := M.nu) (h := 1) (Crow := 0) (R := R) hcstar ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le
    hnm hR one_pos le_rfl (by simp)
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have hh : (0 : ℝ) ≤ (blockLength κ γ : ℝ) := Int.cast_nonneg
    (Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg _)))
  have hE : Cu / blockLength κ γ * growthExponent d p * heightError R (height M.nu γ cstar m n) ≤
      C / blockLength κ γ * growthExponent d p * heightError R (height M.nu γ cstar m n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hCuC' hh) hA) (le_trans hH hHB)
  refine ⟨hS.trans (ENNReal.ofReal_le_ofReal ?_), (mul_le_mul_right hD _).trans ?_⟩
  · exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg hCu0 (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right hCuC' (Real.sqrt_nonneg _)) hp0)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (Real.rpow_nonneg (mul_nonneg (hCu0.trans hCuC') (Real.sqrt_nonneg _)) _)
  · rw [mul_left_comm]
    refine (mul_le_mul_right hS _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (2 * p) ^ (p / 2) = Real.sqrt (2 * p) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), one_div_mul_eq_div]
    have hprod : Real.sqrt (2 * p) * (Cu * Real.sqrt p) = Real.sqrt 2 * Cu * p := by
      rw [Real.sqrt_mul zero_le_two]
      linear_combination Real.sqrt 2 * Cu * Real.mul_self_sqrt hp0
    rw [← mul_assoc, hsq, ← Real.mul_rpow (Real.sqrt_nonneg _)
      (mul_nonneg hCu0 (Real.sqrt_nonneg _)), hprod]
    exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCu0) hp0)
        (mul_le_mul_of_nonneg_right hC hp0) hp0)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (Real.rpow_nonneg (mul_nonneg (hCu0.trans hCuC') hp0) _)

end LagrangianIntermittency.PathMoments
