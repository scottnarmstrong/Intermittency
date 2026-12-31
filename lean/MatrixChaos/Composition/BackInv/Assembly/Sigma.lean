module

public import MatrixChaos.Composition.BackInv.Telescope
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Composition.BackInv.Step.Defs
import MatrixChaos.Composition.Moments.Steps

/-! # Measurability of the Euler maps for the interval σ-algebras

The increments of `W` on `[a, b] ⊆ [r, t]` are `𝓕_{r,t}`-measurable, `𝓕_{r,t}` decreases in `r`,
and the one-step error `e_j(Z)` at an `𝓕_{t_{j+1},t}`-measurable point is `𝓕_{t_j,t}`-measurable.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}

theorem measurable_compSigma_increment {a b t : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W a t] fun ω => W b ω x - W a ω x := by
  refine (comap_measurable _).mono ?_ le_rfl
  exact le_sup_of_le_left (le_iSup_of_le b (le_iSup_of_le ⟨hab, hbt⟩
    (le_iSup (fun y : EuclideanSpace ℝ (Fin d) =>
      MeasurableSpace.comap (fun ω => W b ω y - W a ω y) inferInstance) x)))

theorem compSigma_anti_left {a a' t : ℝ≥0} (ha : a ≤ a') :
    compSigma P W a' t ≤ compSigma P W a t := by
  by_cases h : a' ≤ t
  · refine sup_le (iSup_le fun r => iSup_le fun hr => iSup_le fun x => ?_) le_sup_right
    have H := (measurable_compSigma_increment (P := P) (W := W) (ha.trans hr.1) hr.2 x).sub
      (measurable_compSigma_increment (P := P) (W := W) ha h x)
    exact (show Measurable[compSigma P W a t] (fun ω => W r ω x - W a' ω x) by
      simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using H).comap_le
  · refine sup_le (iSup_le fun r => iSup_le fun hr => iSup_le fun x => ?_) le_sup_right
    exact absurd (hr.1.trans hr.2) h

theorem measurable_backInvStep_comp (hW : IsCompNoise P W Q) {s t : ℝ≥0} {N j : ℕ}
    (hab : s + j * (t - s) / N ≤ s + (j + 1) * (t - s) / N) (hbt : s + (j + 1) * (t - s) / N ≤ t)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[compSigma P W (s + j * (t - s) / N) t] Z) :
    Measurable[compSigma P W (s + j * (t - s) / N) t]
      fun ω => backInvStep W g s t N j ω (Z ω) := by
  have hev {X : Ω → EuclideanSpace ℝ (Fin d)}
      (hX : Measurable[compSigma P W (s + j * (t - s) / N) t] X) :
      Measurable[compSigma P W (s + j * (t - s) / N) t]
        fun ω => W (s + (j + 1) * (t - s) / N) ω (X ω) - W (s + j * (t - s) / N) ω (X ω) :=
    flowDriver_measurable_eval (m := compSigma P W (s + j * (t - s) / N) t)
      (fun ω y => W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)
      (fun ω => ((hW.smooth _ ω).continuous).sub (hW.smooth _ ω).continuous)
      (fun y => (measurable_compSigma_increment hab hbt y).stronglyMeasurable) hX
  have h1 : Measurable[compSigma P W (s + j * (t - s) / N) t]
      fun ω => eulerBwdStep W g s t N j ω (Z ω) :=
    hZ.add (Measurable.const_smul (hev hZ) (Real.sqrt (g (s + j * (t - s) / N))) :)
  have h2 := hev h1
  simp only [backInvStep, eulerFwdStep]
  exact (h1.sub (Measurable.const_smul h2 (Real.sqrt (g (s + j * (t - s) / N))))).sub hZ
