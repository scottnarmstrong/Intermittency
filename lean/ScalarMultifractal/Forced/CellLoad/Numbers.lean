module

public import AnomalousScaling.Prelim.RegAB.Triple
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Forced.CellLoad.Budget
import ScalarMultifractal.Forced.CellLoad.Fit

/-! # The numbers attached to a good cell, with a load (Lemma 13.5(a))

Source: `sections/14-forced.tex:149-156`, the paragraphs "The comparison on a cell" and "From the
energy to the slopes", for a finite top `m`. For a good cell `Q = x_Q + □_l` of *Quenched
intermittency* and any solution `u` of `-∇·a_m∇u = ∇·F` on `V_Q = x_Q + □_{l+2+b}` with a load of
size at most `Φ`, the slope `r` of `u` on `x_Q + □_{l+2}` and `M_Q = M(V_Q; u)` satisfy the local
energy bound, the overlap bound and, if `M_Q² ≤ A r²` and `Φ ≤ ε₂ r`, the moment bound of the cells
of `Q`. This is `qilowC_cell_numbers` of *Quenched intermittency* with a load and without a boundary
value. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **The numbers of a good cell with a load.** The constants `B, C_c` of the energy,
`C_f, C', Γ, H` of the budget depend only on `d`, `c_*`, `ε₀`, `δ_cnt` and `C_X`; then come (for the
excess tolerance `ε₁`) the depth `b` and the top tolerance `ε_max`: a solution `u` with load `F` on
the enlarged cube of a good cell has numbers `r` (its slope) and `M_Q` (its oscillation) with the
local energy bound, the overlap bound and, for `M_Q² ≤ A r²` and `Φ ≤ ε₂ r`, the moment bound. The
inequality between the tolerances and `c_w/(4 √d K₂)`, and `σ̄_{l+2} ≤ 2 σ̄_{l+2+b}`, are
hypotheses. -/
theorem loadedCell_numbers (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ B Cc Cf C' Γ H : ℝ, 0 < B ∧ 0 < Cc ∧ 0 < Cf ∧ 0 < C' ∧ 0 < Γ ∧ 8 ≤ H ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ (b : ℕ) (εmax : ℝ), 4 ≤ b ∧ εmax ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}, 2 ≤ p →
    ∀ {m l n : ℤ} (zQ : Fin d → ℤ) {cw Cδ K2 ε₂ A : ℝ},
      l + 2 + b ≤ m → ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 < ε₂ → ε₂ ≤ εmax → 0 ≤ A →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (ε₁ * (Real.sqrt A + 1) + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + ε₁ * (Real.sqrt A + 1)) + C' * ε₂) ≤
          cw / (4 * Real.sqrt d * K2) →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M (l + 2 + b) →
      (∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl zQ) →
      let W := cube (latticePt l zQ) (l + 2 + b)
      ∀ (u : H1Function W) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 W F →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) W u F →
      (∀ r ∈ Finset.Icc (l - 3) (l + 2 + b), ∀ x, cube x r ⊆ W →
        sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
      ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
        (∫ x in cube (latticePt l zQ) l, M.nu * vecNormSq (u.grad x)) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d *
            (1 / 12 * r ^ 2 + ε₁ ^ 2 * (Mq + ε₂⁻¹ * Φ) ^ 2)) ∧
        sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in W, M.nu * vecNormSq (u.grad x)) /
          ((3 : ℝ) ^ (l + 2 + b)) ^ d + sigmaBar M (l + 2) * Φ ^ 2) ∧
        (Mq ^ 2 ≤ A * r ^ 2 → Φ ≤ ε₂ * r →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
              vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p)) := by
  obtain ⟨B, Cc, Γ₁, hB, hCc, hΓ₁, Hfit⟩ := loadedCell_fit d hc
  obtain ⟨Γ₂, H, Cf, C', hΓ₂, hH, hCf, hC', Hmoment⟩ := loadedCell_moment d hd hc htriple hCX
  refine ⟨B, Cc, Cf, C', min Γ₁ Γ₂, H, hB, hCc, hCf, hC', lt_min hΓ₁ hΓ₂, hH, fun ε₁ hε₁ ↦ ?_⟩
  obtain ⟨b, εmax, hb, hεmax, Hfit⟩ := Hfit ε₁ hε₁
  refine ⟨b, εmax, hb, hεmax, ?_⟩
  intro γ M hM hγ h hh ω e' p hp m l n zQ cw Cδ K2 ε₂ A hlm hn hcw hK2 hCδ hε₂ hε₂m hA
    hbudget _ hgood W u F Φ
    hΦ hF hu hload
  obtain ⟨hnl, hgood⟩ := hgood
  set x := latticePt l zQ with hx
  have hsub := TwoLevel.chainA_cube_subset x (show l + 2 ≤ l + 2 + b by omega)
  have hopen := (compare_cube_domain x (l + 2)).1.isOpen
  obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (TwoLevel.isBox_cube x (l + 2)).affineDomain
    (u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl))
  generalize affineSlope _ _ _ = ζ at hc
  obtain ⟨hover, hexc, hen⟩ := Hfit M hM (hγ.trans (min_le_left ..)) hε₂ hε₂m ω hlm hgood.1 u
    F Φ hΦ hF hu
    fun r hr ↦ hload r (Finset.Icc_subset_Icc_left (by omega) hr) x
      (TwoLevel.chainA_cube_subset x (Finset.mem_Icc.1 hr).2)
  have hmean (r : ℤ) : volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (u.grad y)) =
      (∫ y in cube x r, M.nu * vecNormSq (u.grad y)) / ((3 : ℝ) ^ r) ^ d := by
    rw [volumeAverage, (compare_cube_domain x r).2.2.2, div_eq_inv_mul]
  rw [hmean] at hover
  refine ⟨vecNorm ζ, cubeOscillation W (l + 2 + b) u.toFun, vecNorm_nonneg ζ,
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _), ?_, hover,
      fun hA' hΦζ ↦ ?_⟩
  · have h1 := hen c ζ hc
    rw [hmean, div_le_iff₀ (by positivity)] at h1
    exact h1.trans_eq (by ring)
  · have hMq : cubeOscillation W (l + 2 + b) u.toFun ≤ Real.sqrt A * vecNorm ζ :=
      le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hA])
        (mul_nonneg (Real.sqrt_nonneg A) (vecNorm_nonneg ζ))
    have hΦ' : ε₂⁻¹ * Φ ≤ vecNorm ζ := (inv_mul_le_iff₀ hε₂).2 hΦζ
    exact Hmoment M hM (hγ.trans (min_le_right ..)) hh ω e' hp zQ hn hcw hK2 hCδ hε₂.le
      (hε₂m.trans (hεmax.2.trans (by norm_num)))
        (by positivity) hbudget hgood (u.restrict hopen hsub) F Φ hΦ
      (hF.mono_measure (Measure.restrict_mono hsub le_rfl))
        (isDivFormWeakSolutionOn_restrict hopen hsub hu)
      (fun r hr y hy ↦ hload r (Finset.Icc_subset_Icc_right (by omega) hr) y (hy.trans hsub)) c ζ hc
      (hexc.trans ((mul_le_mul_of_nonneg_left (add_le_add hMq hΦ') hε₁.le).trans_eq (by ring))) hΦζ

end ScalarMultifractal.Forced
