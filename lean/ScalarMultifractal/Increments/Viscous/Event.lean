module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Corollaries.DissPair.Energy
import IntermittentField.Zero.Cells.Seq
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodEvent
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.MomentConstant
import QuenchedIntermittency.Lower.Main.MomentScale
import QuenchedIntermittency.Lower.Main.ScaleMoment
import QuenchedIntermittency.Lower.Main.SigmaRatio
import ScalarMultifractal.Increments.Viscous.CellTail
import ScalarMultifractal.Increments.Viscous.Parent
import ScalarMultifractal.Increments.Viscous.Path

/-! # The event of the lower bound (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 2: good cells" and "Step 4: conclusion". Outside an event of
small probability the good cells of one scale carry a fixed part of the energy of the inner cube, and the moments on
them give the lower bound. The depth `k` of the path is still free. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ} [NeZero d]

/-- The energy of the solution in the inner cube, from the energy tensor. -/
private theorem energy_ge (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {f : Vec d → ℝ} {η : ℝ}
    (hf : f = fun x ↦ M.nu * vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x))
    (hη : η ≤ vecDot ξ (matVecMul (energyTensor M 0 (cube 0 (-2)) ω) ξ)) :
    IntegrableOn f (cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)) ∧ η * (sigmaBar M 0 * ((3 : ℝ) ^ (-2 : ℤ)) ^ d) ≤
      ∫ x in cube (latticePt (-2) (0 : Fin d → ℤ)) (-2), f x := by
  have h₀ : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePt]
  rw [h₀]
  have hσ := (Annealed.sigmaBar M 0).2
  have hfe : f = fun x ↦ sigmaBar M 0 * dpairF M 0 ξ ω x := by
    rw [hf]
    funext x
    exact (mul_inv_cancel_left₀ hσ.ne' _).symm
  have hsub : cube (0 : Vec d) (-2) ⊆ cube 0 0 := chainA_cube_subset 0 (by norm_num)
  rw [hfe]
  refine ⟨((dpairF_integrableOn M 0 ξ ω).mono_set hsub).const_mul _, ?_⟩
  rw [integral_const_mul, dpairF_setIntegral M 0 ξ ω hsub, mul_comm η, mul_assoc]
  gcongr

/-- **The event for a path of depth `k`.** -/
theorem exists_direction_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ}
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (δ c cflat c₀ C₁ Cα K₆ : ℝ) (Δ k₀ b : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 0 < cflat ∧ 0 < c₀ ∧ 1 ≤ C₁ ∧
      0 < Cα ∧ 0 < K₆ ∧ 4 ≤ Δ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      1 ≤ blockLength κ γ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (n : ℤ) (hn : n + 2 ≤ 0), molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) →
      ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 → ∀ k : ℤ, (k₀ : ℤ) ≤ k →
      n + (max 2 ⌈K₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2) + (k + ⌊(γ * Real.log 3)⁻¹⌋ + b) ≤ 0 →
      ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
        ∀ ω ∈ G, ∀ ξ v : Vec d, vecNorm ξ = 1 → vecNorm v = 1 → vecNorm (v - e) ≤ δ → ∀ η : ℝ, 0 < η →
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * 2) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) + (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          η ≤ vecDot ξ (matVecMul (energyTensor M 0 (cube 0 (-2)) ω) ξ) →
          ENNReal.ofReal (c ^ p * η ^ (p / 2) *
              (3 : ℝ) ^ (-(2 * γ * growthExponent d p * ((k + ⌊(γ * Real.log 3)⁻¹⌋ + b : ℤ) : ℝ)))) *
              structureFn M e' p 0 n hn ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n (-2) (0 : Fin d → ℤ)) fun z ↦
              |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ)| ^ p) := by
  obtain ⟨T, hT, hreg, hδ, hδ1, -, cf₁, K₆, hcf₁, hK₆, Ht⟩ := exists_largeCell_tail d hd hcstar hκ
  obtain ⟨B, Cc, cw, ε₁, b, bQ, ε, εQ, γ₁, H, hB, hCc, hε₁, hcw, -, hε, hεQ, hγ₁, Hc⟩ :=
    exists_cell_numbers hd hcstar hT hreg
  obtain ⟨γ₂, hγ₂, Ht⟩ := Ht b ε hε
  obtain ⟨Cα, C₁, _, γ₃, hCα, hC₁, -, hγ₃, He⟩ := qilowC_event_with_energy_budget d hcstar.1
  obtain ⟨Cv, γ₄, hCv, hγ₄, Hv⟩ := exists_good_volume hd hcstar.1 (ε := εQ) ⟨hεQ.1, hεQ.2.trans (by norm_num)⟩
  obtain ⟨γ₅, hγ₅, Hσ⟩ := qilowC_sigma_scales d hd hcstar
  obtain ⟨cf₂, Cexp, Cr, hcf₂, -, hCexp, hCr, Hm⟩ := qilowC_moment_scale d hd hcstar hκ
  obtain ⟨γ₆, hγ₆, Hm⟩ := Hm 1 zero_le_one
  obtain ⟨jd, hjd⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt (d : ℝ))) (by norm_num : (1 : ℝ) < 3)
  let Δ : ℕ := bQ + jd + 20
  have hb0 : (0 : ℝ) < 2 * (b + 3) := by positivity
  obtain ⟨γ₀, hγ₀, hγ₀', Hγ⟩ := qilowC_choose_disorder (κ := κ) (cflat := 1) (Cα := Cα) (Ct := Cv) (Cb := 1) (δcnt := 1)
    (CX := 1) (P := 1) (q₁ := 1) (q₂ := 1) (H := max H Cexp) hκ.1 one_pos
    (lt_min (lt_min hγ₁ (lt_min hγ₂ hγ₃)) (lt_min (lt_min hγ₄ (lt_min hγ₅ hγ₆.1)) (one_div_pos.2 hb0)))
    (zero_lt_one.trans_le hCα) (zero_lt_one.trans_le hCv) one_pos one_pos one_pos one_pos one_pos one_pos
    (show 0 < Δ by omega)
  let c₁ : ℝ := 3 / (200 * Cc)
  have hc₁ : 0 < c₁ := by positivity
  let c₃ : ℝ := min 1 (4 / 5 * (cw / 2) * Real.sqrt (c₁ / (2 * Real.sqrt (1 + 1))) / 3)
  have hc₃ : 0 < c₃ := lt_min one_pos (by positivity)
  have hCr0 : 0 < Cr := zero_lt_one.trans_le hCr
  refine ⟨T.δ, c₃ / Cr, min cf₁ cf₂, lowC0 Δ, C₁, Cα, K₆, Δ, 25 * Δ + (2 * bQ + 20), b + 7, hδ, hδ1, div_pos hc₃ hCr0,
    (div_le_one hCr0).2 ((min_le_left ..).trans hCr), lt_min hcf₁ hcf₂, lowC0_pos (by omega), hC₁,
    zero_lt_one.trans_le hCα, by linarith only [hK₆], by omega, γ₀, hγ₀, ?_⟩
  intro γ hγ hγ'
  obtain ⟨hHh, hh5, -, hdis, htop, -⟩ := Hγ γ hγ hγ'
  have hγm := hγ'.trans hγ₀'
  simp only [le_min_iff] at hγm
  obtain ⟨⟨g₁, g₂, g₃⟩, ⟨g₄, g₅, g₆⟩, g₇⟩ := hγm
  have hh5' : 5 ≤ blockLength κ γ := by exact_mod_cast hh5
  refine ⟨by omega, ?_⟩
  intro M hM hR p hp hpf n hn hν e e' he he' k hk hnk
  set h := blockLength κ γ
  set t := ⌊(γ * Real.log 3)⁻¹⌋
  set kin : ℤ := max 2 ⌈K₆ * p / h⌉ * h + 2
  have hγh : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 3 < 2 := by
    linarith only [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num) (by norm_num)]
  have ht2 : (b : ℤ) + 2 ≤ t := by
    refine Int.le_floor.2 ?_
    rw [le_inv_comm₀ (by push_cast; positivity) (by positivity)]
    push_cast
    have := (le_div_iff₀ hb0).1 g₇
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [this, mul_le_mul_of_nonneg_left hlog2.le (show 0 ≤ γ * ((b : ℝ) + 2) by positivity), hγ]
  have htγ : γ * (t : ℝ) ≤ 1 := by
    have h₁ : (t : ℝ) ≤ (γ * Real.log 3)⁻¹ := Int.floor_le _
    have h₂ : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith only [Real.exp_one_lt_d9])
    calc γ * (t : ℝ) ≤ γ * (γ * Real.log 3)⁻¹ := mul_le_mul_of_nonneg_left h₁ hγ.le
      _ = (Real.log 3)⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ h₂
  have hkin : 2 * h + 2 ≤ kin := by
    have := mul_le_mul_of_nonneg_right (le_max_left 2 ⌈K₆ * p / (h : ℝ)⌉) (show 0 ≤ h by omega)
    simp only [kin]
    omega
  -- the failure events of the tests
  let κl (l : ℤ) : ℤ := l - 5 - b - t
  let S (l : ℤ) : ℝ≥0∞ := if hl : n + 2 ≤ κl l + 2 then structureFn M e' p (κl l + 2) n hl else 0
  have hfam (l : ℤ) (w : Fin d → ℤ) : ∃ f : Vec d, vecNorm f = 1 ∧ (-2 - k + Δ ≤ l →
      M.P.toMeasure {ω | ¬ LargeCell T M ε b h.toNat p n (l + 2) (κl l) (l - 5 - b) e f (S l) w ω} ≤ 1 / 100) := by
    by_cases hl : -2 - k + Δ ≤ l
    · have hnl : n + 2 ≤ κl l + 2 := by simp only [κl]; omega
      obtain ⟨f, hf, H⟩ := Ht γ hγ g₂ M hM hR p hp (hpf.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hγh)) n hν
        (k := κl l) (l := l - 5 - b) (L := l + 2) rfl (by change n + kin ≤ _; simp only [κl]; omega) hnl (by omega)
        e e' he he' w
      exact ⟨f, hf, fun _ ↦ by simpa only [S, dite_eq_left hnl] using H⟩
    · exact ⟨e, he, fun h ↦ absurd h hl⟩
  choose f hf hfail using hfam
  let bad (l : ℤ) (w : Fin d → ℤ) : Set (ℤ → ShellField d) :=
    {ω | ¬ LargeCell T M ε b h.toNat p n (l + 2) (κl l) (l - 5 - b) e (f l w) (S l) w ω}
  have hU0 : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePt]
  have hS0 : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hSk : lowS k ≤ k := Int.ediv_le_self _ (by omega)
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells (L := -2 - k) (s := -2 - lowS k) (m' := -2) (by omega) (by omega)
    (0 : Fin d → ℤ)
  have htopT := lowScale_top_le (Δ := Δ) (m' := -2) (k := k) (b := bQ) (by omega) (by omega)
  have hsc (r : ℕ) : lowScale (-2 - k) 0 Δ r = lowScale (-2) k Δ r := by simp only [lowScale, sub_zero]
  have hvol := Hv γ M hM hR g₄ bQ b Δ jd (lowT Δ k) (by omega) (by omega)
    (by rw [zpow_natCast]; linarith only [hjd]) htop (-2 - k) (by rw [hsc]; omega) bad
    (fun l hl _ w ↦ hfail l w hl) hfin hbase (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  obtain ⟨G, hG, HG⟩ := He γ g₃ M hM hR 0 (-2) 0 (by rw [hU0]; exact subset_rfl) (by norm_num) Δ (by omega) k (by omega)
    (by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hdis]) (goodEvent M εQ bQ b bad) hvol
  refine ⟨G, hG, fun ω hω ξ v hξ hv hve η hη hbud hEξ ↦ ?_⟩
  obtain ⟨-, -, hE, -⟩ := HG ω hω ξ hξ
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  let F : Vec d → ℝ := fun x ↦ M.nu * vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x)
  have hF0 (x : Vec d) : 0 ≤ F x := mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  obtain ⟨hfint, hfη⟩ := energy_ge M ω ξ (f := F) rfl hEξ
  have hsel := hE.trans (show _ ≤ 1 / 5 * ∫ x in cube (latticePt (-2) (0 : Fin d → ℤ)) (-2), F x by
    rw [show volume.real (cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)) = ((3 : ℝ) ^ (-2 : ℤ)) ^ d from chain_volume_cube _ _,
      show ((0 - -2 : ℤ) : ℝ) = 2 by norm_num]
    have h₁ := mul_le_mul_of_nonneg_left hbud (show 0 ≤ sigmaBar M 0 * ((3 : ℝ) ^ (-2 : ℤ)) ^ d by positivity)
    refine le_trans (le_of_eq (by ring)) (h₁.trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hfη (show (0 : ℝ) ≤ 1 / 5 by norm_num)))
  have hT0 : 0 < lowT Δ k := by
    have := le_mul_lowT (Δ := Δ) (by omega) (k := k) (by omega)
    by_contra! h0
    rw [Nat.le_zero.1 h0] at this
    simp only [Nat.cast_zero, mul_zero] at this
    omega
  have hle (r : Fin (lowT Δ k)) : lowScale (-2 - k) 0 Δ (r.val + 1) + 2 + bQ ≤ -2 - lowS k := by
    refine le_trans ?_ htopT
    rw [hsc]
    have : ((r.val + 1 : ℕ) : ℤ) * Δ ≤ (lowT Δ k : ℤ) * Δ := by
      exact_mod_cast Nat.mul_le_mul_right Δ r.isLt
    simp only [lowScale]
    omega
  obtain ⟨r, J, hJ, hJE⟩ := qilowC_select_energy_scale ω (0 : Fin d → ℤ) hT0 (by omega) (by omega)
    (fun r ↦ by have := hle r; omega) (goodEvent M εQ bQ b bad) F hF0 hfint hsel
  have hl₂ := hle r
  have hl₁ : -2 - k + Δ ≤ lowScale (-2 - k) 0 Δ (r.val + 1) := by
    have : (0 : ℤ) ≤ (r.val : ℤ) * Δ := by positivity
    simp only [lowScale]
    push_cast
    linarith only [this]
  generalize lowScale (-2 - k) 0 Δ (r.val + 1) = l at hJ hJE hl₂ hl₁
  have hnl : n + 2 ≤ κl l + 2 := by simp only [κl]; omega
  have huniv : cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) ≠ Set.univ := by
    intro h
    have h₁ : (fun _ ↦ 1 : Vec d) ∈ cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) := h ▸ Set.mem_univ _
    rw [hU0, mem_cube_iff_norm_sub_lt, sub_zero, pi_norm_const] at h₁
    norm_num at h₁
  have hJU (j) (hj : j ∈ J) : cube (latticePt l j) (l + 2 + bQ) ⊆ cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) :=
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior huniv hl₂ (hJ j hj).1)
  have hU00 : cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) ⊆ cube 0 0 := by
    rw [hU0]; exact chainA_cube_subset 0 (by norm_num)
  obtain ⟨Hσ₁, Hσ₂⟩ := Hσ γ hγ g₅ M hM hR
  have hh0 : ((h.toNat : ℕ) : ℝ) = h := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ h by omega)
  have hmom := qilowC_scale_moment (n := n) (l := l) (m' := -2) (L := l + 2 + bQ) (k := bQ + 2) (by omega) (by omega)
    (by push_cast; ring) (0 : Fin d → ℤ) hF0 hfint
    (fun z ↦ |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ)| ^ p)
    (fun z ↦ Real.rpow_nonneg (abs_nonneg _) _) (S l) hB hCc rfl hε₁ hp hcw.le (Annealed.sigmaBar M (l + 2)).2 hσ0.le hη.le
    J hJU hJE hfη fun j hj ↦ Hc γ M hM g₁ (h := h.toNat) (by rw [hh0]; exact (le_max_left ..).trans hHh) hp (e := e)
      (n := n) (k := κl l) (bad := bad) (by omega) (by simp only [κl]; omega)
      (by simp only [κl]; push_cast; rw [sub_sub_cancel]; exact htγ) (by omega) (Hσ₁ _ _ (by omega))
      ((hJU j hj).trans hU00) (hJ j hj).2 (fun w ω' hw ↦ ⟨f l w, hf l w, not_not.1 hw⟩) ξ v hv hve
  -- the constants
  have hmol : molecularRatio M.nu γ cstar (l + 2) ≤ 1 :=
    (zcells_molecularRatio_mono hγ hcstar.1 (show n ≤ l by omega)).trans
      (hν.trans ((div_le_one (by linarith only [hh5])).2 (by linarith only [hh5])))
  have hρ := Hσ₂ 1 zero_le_one (l + 2) 0 (by omega) hmol
  replace hρ := (le_div_iff₀ (Annealed.sigmaBar M (l + 2)).2).2 hρ
  rw [show ((0 - (l + 2) : ℤ) : ℝ) = -(l : ℝ) - 2 by push_cast; ring] at hρ
  have hγ1 : γ ≤ 1 := g₆.trans (hγ₆.2.trans (by norm_num))
  have hconst := qilowC_moment_constant (c := c₃) hp hγ1 hη.le hcw.le hc₁ zero_le_one hρ hc₃.le (min_le_right ..)
  have hl0 : 0 ≤ -(l : ℝ) := by
    have : (l : ℝ) ≤ 0 := by exact_mod_cast (show l ≤ 0 by omega)
    linarith only [this]
  have hconst' : c₃ ^ p * η ^ (p / 2) ≤
      4 / 5 * (cw / 2) ^ p * (c₁ * η * (sigmaBar M 0 / sigmaBar M (l + 2))) ^ (p / 2) :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))).trans hconst
  have hscale := Hm ⟨hγ, g₆, hp, hpf.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hγh)⟩ M hM hR n hν e' he'
    (m := 0) (l := κl l) (kin := kin) hn hnl (by simp only [κl]; omega) (by simp only [κl]; omega) (by omega)
  have hS : S l = structureFn M e' p (κl l + 2) n hnl := dite_eq_left hnl
  rw [← hS] at hscale
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hexp : γ * growthExponent d p * (1 + Cexp / h) * ((0 - κl l : ℤ) : ℝ) ≤
      2 * γ * growthExponent d p * ((k + t + (b + 7 : ℕ) : ℤ) : ℝ) := by
    have h₁ : Cexp / h ≤ 1 := (div_le_one (by linarith only [hh5])).2 ((le_max_right ..).trans hHh)
    have h₂ : ((0 - κl l : ℤ) : ℝ) ≤ ((k + t + (b + 7 : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast (show 0 - κl l ≤ k + t + (b + 7 : ℕ) by simp only [κl]; push_cast; omega)
    have h₃ : (0 : ℝ) ≤ ((0 - κl l : ℤ) : ℝ) := by
      exact_mod_cast (show 0 ≤ 0 - κl l by simp only [κl]; omega)
    calc _ ≤ γ * growthExponent d p * 2 * ((k + t + (b + 7 : ℕ) : ℤ) : ℝ) := by
          gcongr
          linarith only [h₁]
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal (c₃ ^ p * η ^ (p / 2)) * (ENNReal.ofReal (Cr ^ (-p) *
          (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * ((0 - κl l : ℤ) : ℝ)))) * structureFn M e' p 0 n hn) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [Real.div_rpow hc₃.le hCr0.le, Real.rpow_neg hCr0.le, div_eq_mul_inv]
        refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (neg_le_neg hexp)) (by positivity)) (le_of_eq (by ring))
    _ ≤ ENNReal.ofReal (c₃ ^ p * η ^ (p / 2)) * S l := mul_le_mul' le_rfl hscale
    _ ≤ _ := (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst') le_rfl).trans hmom

end ScalarMultifractal.Viscous
