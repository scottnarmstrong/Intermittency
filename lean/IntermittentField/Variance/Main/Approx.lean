module

public import IntermittentField.Genealogy.Descent.Tile
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Block.Remainders.Main
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Combine
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Descent.Startup

/-! # `E ⨍ |𝔹_m - 𝔹_{V_z} (Id + 𝐓_z)|² ≤ Cγ` (`06-genealogy.tex:176`)

The remainders `R^d` and `𝔹_{V'} Σ` of Theorem 4.3(4), for the fresh matrices `bkobjT`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `|X|² ≤ 3 (|X - W|² + (|Z|² + |W|²))`. -/
theorem crvar2_matInner_split (X W Z : Mat d) :
    matInner X X ≤ 3 * (matInner (X - W) (X - W) + (matInner Z Z + matInner W W) + 0) := by
  have h := gndesc_matInner_add2_le (X - W) W
  rw [sub_add_cancel] at h
  nlinarith [gndesc_matInner_self_nonneg Z, gndesc_matInner_self_nonneg W,
    gndesc_matInner_self_nonneg (X - W)]

theorem crvar2_approx (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n m : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    n + 2 + j₁ * blockLength κ γ ≤ m → height M.nu γ cstar m n ≤ T →
      haveI := neZero_of_model M
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y)
              (cube (latticePt n y) n) ω *
              (1 + bkobjT M m (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y) ω))
          (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y)
              (cube (latticePt n y) n) ω *
              (1 + bkobjT M m (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y) ω)))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ) := by
  obtain ⟨Hb, hHb, J₁, Hbk⟩ := bkrem_remainders d hd cstar hcstar κ hκ
  obtain ⟨Hs, hHs, Cs, γs, hγs, Hsf⟩ := gndesc_structureFn_le d hd cstar hcstar κ hκ T 2 le_rfl
  refine ⟨max Hb Hs, le_max_of_le_left hHb, J₁, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Cb, γb, hγb, Hbl⟩ := Hbk J j₀ j₁ hJ₁ hJ hj₀ hj₁
  refine ⟨6 * max Cb 0 * max Cs 0, min (min γb γs) 1, by positivity,
    fun R hR γ hγ hγ0 hh M hM hRot n m hϱ hm hT ↦ ?_⟩
  have hγb' : γ ≤ γb := hγ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ1 : γ ≤ 1 := hγ0.trans (min_le_right _ _)
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by
    have : (1 : ℝ) ≤ max Hb Hs := le_max_of_le_left hHb
    nlinarith
  have hhb : Hb * (1 + R) ≤ blockLength κ γ := le_trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hh
  have hhs : Hs * (1 + R) ≤ blockLength κ γ := le_trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hh
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have := neZero_of_model M
  have hs := bkfac_scale_le (h := blockLength κ γ) (n := n) (m := m) (j₀ := j₀) (j₁ := j₁)
    (by omega) (by omega) hm
  set L := m - blockLength κ γ with hL
  set L' := L - j₀ * blockLength κ γ with hL'
  obtain ⟨e0, he0⟩ : ∃ e0 : Vec d, vecNorm e0 = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, bkrem_vecNorm_single _⟩
  obtain ⟨k1, k2⟩ := Hbl R hR γ hγ hγb' hhb M hM hRot n hϱ m hm e0 he0 n le_rfl hm hs.1
  have hHL : height M.nu γ cstar L' n ≤ T :=
    (gndesc_height_mono hγ hcstar.1 hs.1 (by omega)).trans hT
  have hst := (Hsf R hR γ hγ hγs' hhs M hM hRot n L' hϱ hHL hs.1 e0 he0).trans (ENNReal.ofReal_le_ofReal (le_max_left Cs 0))
  have aL I y := (gndesc_aemeasurable_pairCells (L := L) (m := m) M hs I y).1
  have aL' I y := (gndesc_aemeasurable_pairCells (L := L) (m := m) M hs I y).2
  have aM (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) : AEMeasurable (fun ω ↦
      cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω) M.P.toMeasure := by
    refine gndesc_aemeasurable_cubeMatrix M m 0 (cube_isDomain _ _).1.measurableSet ?_
    have := (gndesc_cell_subset (n := n) (s := m) (x := 0) (by omega)
      (by simpa using gndesc_pair_mem hs I y)).2
    rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this
  have aT (I : pairIndex d n L' L m) : AEMeasurable (bkobjT M m L (latticePt n I.1.1))
    M.P.toMeasure := (bkobj_measurable_T M m L _).aemeasurable
  have aP (I : pairIndex d n L' L m) : AEMeasurable
    (bkobjP M m L L' (latticePt n I.1.1, latticePt n I.1.2)) M.P.toMeasure :=
    (bkobj_measurable_P M m L L' _).aemeasurable
  have aS (I : pairIndex d n L' L m) : AEMeasurable
    (bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2)) M.P.toMeasure :=
    (bkobj_measurable_Sig M m L L' _).aemeasurable
  have hsq {X : (ℤ → ShellField d) → Mat d} (hX : AEMeasurable X M.P.toMeasure) :
      AEMeasurable (fun ω ↦ matInner (X ω) (X ω)) M.P.toMeasure :=
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable hX
  have aX (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) : AEMeasurable (fun ω ↦
      cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω) M.P.toMeasure :=
    (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_add_sub (aM I y)
      (gndesc_aemeasurable_mul (aL I y) (gndesc_aemeasurable_add_sub aemeasurable_const (aT I)).1)).2
      (gndesc_aemeasurable_mul (aL' I y) (aS I))).2
  have aW (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) : AEMeasurable (fun ω ↦
      cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          bkobjP M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω) M.P.toMeasure :=
    (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_mul (aL I y)
      (gndesc_aemeasurable_add_sub aemeasurable_const (aT I)).1)
      (gndesc_aemeasurable_mul (aL' I y) (aP I))).2
  have hB := gndesc_lintegral_pairCellAvg_le3 (n := n) (L' := L') (L := L) (m := m)
    (μ := M.P.toMeasure)
    (F := fun I y ω ↦ matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω))
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω)))
    (f₁ := fun I y ω ↦ matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω)
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω))
    (f₂ := fun I y ω ↦ matInner (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjP M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω)
      (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n y) n) ω *
          (1 + bkobjT M m L (latticePt n I.1.1) ω) -
        cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjP M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω) +
      matInner (cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω)
        (cubeMatrix M.nu_pos L' (latticePt n I.1.2) (cube (latticePt n y) n) ω *
          bkobjSig M m L L' (latticePt n I.1.1, latticePt n I.1.2) ω))
    (f₃ := fun _ _ _ ↦ 0) (fun I y ↦ hsq (aX I y)) (fun I y ↦ by
      have h1 := hsq (aW I y)
      have h2 := hsq (gndesc_aemeasurable_mul (aL' I y) (aS I))
      exact h1.add h2)
    (fun I y ω ↦ crvar2_matInner_split _ _ _) (fun I y ω ↦ gndesc_matInner_self_nonneg _)
    (fun I y ω ↦ add_nonneg (gndesc_matInner_self_nonneg _) (gndesc_matInner_self_nonneg _))
    (fun _ _ _ ↦ le_rfl) (b₁ := ENNReal.ofReal (max Cb 0 * γ ^ 2) * ENNReal.ofReal (max Cs 0))
    (b₂ := ENNReal.ofReal (max Cb 0 * γ) * ENNReal.ofReal (max Cs 0)) (b₃ := 0)
    (k2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _))) hst))
    (k1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      hγ.le)) hst))
    (by simp [pairCellAvg])
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (hB.trans ?_)
  · exact congrArg ENNReal.ofReal (gndesc_cellAvg_descentCentre_eq hs (fun c y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω * (1 + bkobjT M m L c ω))
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω * (1 + bkobjT M m L c ω))))
  · rw [add_zero, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ max Cb 0 * max Cs 0 := by positivity
    nlinarith [mul_nonneg h0 hγ.le, mul_nonneg h0 (mul_nonneg hγ.le (sub_nonneg.2 hγ1))]

end IntermittentField
