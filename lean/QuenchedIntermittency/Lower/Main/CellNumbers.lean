module

public import QuenchedIntermittency.Lower.Main.CellBudget
public import QuenchedIntermittency.Lower.Main.LocalExcess
import QuenchedIntermittency.Lower.Main.GoodScale
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Second.Det

import QuenchedIntermittency.Ext.Good.Ceiling

/-! # The numbers attached to a good cell

`05-lower.tex:38-40`: for a good cell `Q` the actual solution `u = u_m[ξ]` has the slope `ζ_Q` and the
oscillation `M_Q` on the enlarged cube with the local energy bound of `Q`, the overlap bound of the
enlarged cube, and, if `M_Q² ≤ A |ζ_Q|²`, the moment bound of the cells of `Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The constants `B, C_c` of the local energy, `C_f, C', Γ, H` of the forcing budget, then (for the
excess tolerance `ε₁`) the depth `b` and the top tolerance `ε_max`: for a good cell `Q` of scale `l`
with `l + 2 + b ≤ m` and `x_Q + □_{l+2+b} ⊆ □_m`, the actual solution `u_m[ξ]` has numbers `r = |ζ_Q|`
and `M_Q` with the local energy bound, the overlap bound and, for `M_Q² ≤ A r²`, the moment bound. -/
theorem qilowC_cell_numbers_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ B Cc Cf C' Γ H : ℝ, 0 < B ∧ 0 < Cc ∧ 0 < Cf ∧ 0 < C' ∧ 0 < Γ ∧ 8 ≤ H ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ (b : ℕ) (εmax : ℝ), 4 ≤ b ∧ εmax ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' ξ : Vec d) {p : ℝ}, 1 ≤ p →
    ∀ {m l n : ℤ} (zQ : Fin d → ℤ) {cw Cδ K2 ε₂ A : ℝ},
      l + 2 + b ≤ m → ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 < ε₂ → ε₂ ≤ εmax → 0 ≤ A →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (ε₁ * Real.sqrt A + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + ε₁ * Real.sqrt A)) ≤ cw / (4 * Real.sqrt d * K2) →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M (l + 2 + b) →
      cube (latticePt l zQ) (l + 2 + b) ⊆ cube 0 m →
      (∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl zQ) →
      let g := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
      ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
        r ^ 2 ≤ 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * Mq ^ 2 ∧
        (∫ x in cube (latticePt l zQ) l, M.nu * vecNormSq (g x)) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε₁ ^ 2 * Mq ^ 2)) ∧
        sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in cube (latticePt l zQ) (l + 2 + b),
          M.nu * vecNormSq (g x)) / ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
        (Mq ^ 2 ≤ A * r ^ 2 →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) := by
  obtain ⟨B, Cc, hB, hCc, Hloc⟩ := qilowC_local_energy d
  obtain ⟨Γ, H, Cf, C', hΓ, hH, hCf, hC', Hbud⟩ := qilowC_cell_budget_of_one_le hd hc htriple hCX
  refine ⟨B, Cc, Cf, C', Γ, H, hB, hCc, hCf, hC', hΓ, hH, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨b, εmax, hb, hεm, Hex⟩ := qilowC_actual_excess d hε₁
  refine ⟨b, εmax, hb, hεm, fun {γ} M hM hγ {h} hh ω e' ξ {p} hp {m l n} zQ {cw Cδ K2 ε₂ A}
    hlm hn hcw hK2 hCδ hε₂ hε₂m hA hbud hσ hVm hgood ↦ ?_⟩
  intro g
  obtain ⟨hnl, htop, hskew, uJ, -, hB1, hB2, hB3⟩ := hgood
  have hε₂1 : ε₂ ≤ 1 := hε₂m.trans (hεm.2.trans (by norm_num))
  set x := latticePt l zQ with hx
  have hWV : cube x (l + 2) ⊆ cube x (l + 2 + b) := TwoLevel.chainA_cube_subset x (by omega)
  have hQW : cube x l ⊆ cube x (l + 2) := TwoLevel.chainA_cube_subset x (by omega)
  -- the solution in `□_m`, restricted to the enlarged cube and to the window
  obtain ⟨u0, -, hu0g, hu0, -⟩ := TwoLevel.exists_twoLevel_affine_h1
    (LocalStability.isOpenBoundedConvexDomain_cube (0 : Vec d) m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ
  have hVo := (cube_isDomain x (l + 2 + b)).1
  have hWo := (cube_isDomain x (l + 2)).1
  have huV := isDivFormWeakSolutionOn_restrict hVo hVm hu0
  have huW := isDivFormWeakSolutionOn_restrict hWo (hWV.trans hVm) hu0
  obtain ⟨c, ζ, hmin⟩ : ∃ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2))
      (u0.restrict hWo (hWV.trans hVm)).toFun c ζ := by
    obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (TwoLevel.isBox_cube x (l + 2)).affineDomain
      (u0.restrict hWo (hWV.trans hVm)).memL2
    exact ⟨c, _, hc⟩
  have hloc := Hloc M ω hlm hε₂1 htop (u0.restrict hVo hVm) huV c ζ hmin hσ
  have hexc := Hex M ω hlm ⟨hε₂, hε₂m⟩ htop (u0.restrict hVo hVm) huV
  have hex0 : 0 ≤ affineExcessScaled (l + 2) (cube x (l + 2)) u0.toFun :=
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hMq0 : 0 ≤ cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) u0.toFun :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  -- energies of `u0` are those of the solution
  have hint (s : ℤ) (hs : cube x s ⊆ cube x (l + 2 + b)) :
      M.nu * volumeAverage (cube x s) (fun p ↦ vecNormSq (u0.grad p)) =
        (∫ y in cube x s, M.nu * vecNormSq (g y)) / ((3 : ℝ) ^ s) ^ d := by
    have hae : ∀ᵐ y ∂volume.restrict (cube x s), u0.grad y = g y :=
      ae_restrict_of_ae_restrict_of_subset (hs.trans hVm) hu0g
    unfold volumeAverage
    rw [TwoLevel.chain_volume_cube, integral_const_mul,
      integral_congr_ae (g := fun y ↦ vecNormSq (g y)) (by
        filter_upwards [hae] with y hy using by rw [hy])]
    field_simp
  refine ⟨vecNorm ζ, cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) u0.toFun, vecNorm_nonneg ζ,
    hMq0, qgood_affine_slope_sq_le x l b (u0.restrict hVo hVm).memL2 hmin, ?_, ?_, fun hMA ↦ ?_⟩
  · have hP : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := by positivity
    have hσ0 : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
    have h1 : (∫ y in cube x l, M.nu * vecNormSq (g y)) / ((3 : ℝ) ^ l) ^ d ≤
        16 * Cc * sigmaBar M (l + 2) * (vecNormSq ζ / 12 +
          affineExcessScaled (l + 2) (cube x (l + 2)) u0.toFun ^ 2) := by
      rw [← hint l (hQW.trans hWV)]
      exact hloc.2
    rw [div_le_iff₀ hP, ← vecNorm_sq_eq_vecNormSq] at h1
    refine h1.trans ?_
    calc _ ≤ 16 * Cc * sigmaBar M (l + 2) * (vecNorm ζ ^ 2 / 12 +
          (ε₁ * cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) u0.toFun) ^ 2) *
          ((3 : ℝ) ^ l) ^ d := by gcongr; exact hexc
      _ = _ := by ring
  · rw [← hint (l + 2 + b) subset_rfl]
    exact hloc.1
  · have hMq : cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) u0.toFun ≤ Real.sqrt A * vecNorm ζ :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hA]; exact hMA)
        (mul_nonneg (Real.sqrt_nonneg A) (vecNorm_nonneg ζ))
    have hexc' : affineExcessScaled (l + 2) (cube x (l + 2)) u0.toFun ≤
        ε₁ * Real.sqrt A * vecNorm ζ :=
      hexc.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMq hε₁.le)
    have key := Hbud M hM hγ hh ω e' hp zQ uJ hn hcw hK2 hCδ hε₂.le hε₂1
      (mul_nonneg hε₁.le (Real.sqrt_nonneg A)) hbud htop hskew hB1 hB2 hB3 x rfl
      (u0.restrict hWo (hWV.trans hVm)) huW c ζ hmin hexc'
    have hQ (z : lowCellsOf n l zQ) : cube (latticePt n z.1) n ⊆ cube 0 m :=
      (qilowC_aligned_subcell (by omega : n ≤ l) z.2).trans (hQW.trans (hWV.trans hVm))
    refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 1
    funext z
    rw [extwo_cubeMatrix_eq_volumeAverage M m 0 ω ξ (hQ z)
      (ae_restrict_of_ae_restrict_of_subset (hQ z) hu0g)]
    rfl

/-- The constants `B, C_c` of the local energy, `C_f, C', Γ, H` of the forcing budget, then (for the
excess tolerance `ε₁`) the depth `b` and the top tolerance `ε_max`: for a good cell `Q` of scale `l`
with `l + 2 + b ≤ m` and `x_Q + □_{l+2+b} ⊆ □_m`, the actual solution `u_m[ξ]` has numbers `r = |ζ_Q|`
and `M_Q` with the local energy bound, the overlap bound and, for `M_Q² ≤ A r²`, the moment bound. -/
theorem qilowC_cell_numbers (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ B Cc Cf C' Γ H : ℝ, 0 < B ∧ 0 < Cc ∧ 0 < Cf ∧ 0 < C' ∧ 0 < Γ ∧ 8 ≤ H ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ (b : ℕ) (εmax : ℝ), 4 ≤ b ∧ εmax ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' ξ : Vec d) {p : ℝ}, 2 ≤ p →
    ∀ {m l n : ℤ} (zQ : Fin d → ℤ) {cw Cδ K2 ε₂ A : ℝ},
      l + 2 + b ≤ m → ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 < ε₂ → ε₂ ≤ εmax → 0 ≤ A →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (ε₁ * Real.sqrt A + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + ε₁ * Real.sqrt A)) ≤ cw / (4 * Real.sqrt d * K2) →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M (l + 2 + b) →
      cube (latticePt l zQ) (l + 2 + b) ⊆ cube 0 m →
      (∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl zQ) →
      let g := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
      ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
        (∫ x in cube (latticePt l zQ) l, M.nu * vecNormSq (g x)) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε₁ ^ 2 * Mq ^ 2)) ∧
        sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in cube (latticePt l zQ) (l + 2 + b),
          M.nu * vecNormSq (g x)) / ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
        (Mq ^ 2 ≤ A * r ^ 2 →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) := by
  obtain ⟨B, Cc, Cf, C', Γ, H, hB, hCc, hCf, hC', hΓ, hH, Hcell⟩ :=
    qilowC_cell_numbers_of_one_le d hd hc htriple hCX
  refine ⟨B, Cc, Cf, C', Γ, H, hB, hCc, hCf, hC', hΓ, hH, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨b, εmax, hb, hεmax, Hcell⟩ := Hcell ε₁ hε₁
  refine ⟨b, εmax, hb, hεmax, fun {γ} M hM hγ {h} hh ω e' ξ {p} hp
    {m l n} zQ {cw Cδ K2 ε₂ A} hlm hn hcw hK2 hCδ hε₂ hε₂m hA hbud hσ hVm hgood ↦ ?_⟩
  intro g
  obtain ⟨r, Mq, hr, hMq, _, hE, hO, hmoment⟩ :=
    Hcell M hM hγ hh ω e' ξ (by linarith only [hp]) zQ hlm hn hcw hK2 hCδ hε₂ hε₂m hA hbud hσ hVm hgood
  exact ⟨r, Mq, hr, hMq, hE, hO, hmoment⟩

end QuenchedIntermittency
