module

public import IntermittentField.Variance.Main.Cells
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Genealogy.Descent.Startup
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Stationarity of the cell matrices of a child (`06-genealogy.tex:180`)

The expected cell average of `|𝔹_{V_I, Q}|_F²` over the cells `Q` of the child `I` does not depend on `I`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem crvar2_latticePt_fine (n k : ℤ) (I r : Fin d → ℤ) (hnk : n ≤ k) :
    latticePt n (crvar2Fine n k I r) = latticePt k I + latticePt n r := by
  rw [crvar2Fine]
  ext i
  have := congrFun (crvar2_latticePt_smul (d := d) hnk I) i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
  push_cast at this ⊢
  linarith

/-- The cells of the child `I` lie in its cube of scale `k + 2`. -/
theorem crvar2_cell_subset {n k : ℤ} (hnk : n ≤ k) (I : Fin d → ℤ) {r : Fin d → ℤ}
    (hr : r ∈ cellIndex d n k) :
    cube (latticePt n (crvar2Fine n k I r)) n ⊆ cube (latticePt k I) (k + 2) := by
  have hsub : cube (latticePt n r) n ⊆ cube 0 (k + 2) := by
    have := (gndesc_cell_subset (n := n) (s := k + 2) (x := 0) (by omega)
      (by simpa using hr)).2
    rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this
  rw [crvar2_latticePt_fine n k I r hnk]
  intro p hp
  have hp' : p - latticePt k I ∈ cube (latticePt n r) n := by
    rw [gndesc_mem_cube_iff] at hp ⊢
    intro i
    simpa [sub_sub] using hp i
  have := hsub hp'
  rw [gndesc_mem_cube_iff] at this ⊢
  intro i
  simpa using this i

/-- The cell matrices `𝔹_{V_I, Q_r}` of the child `I` of scale `k`, indexed by its cells. -/
@[expose] noncomputable def crvar2Cell (M : ABKModel d) [NeZero d] (n k : ℤ) (I : Fin d → ℤ)
    (ω : ℤ → ShellField d) (r : cellIndex d n k) : Mat d :=
  cubeMatrix M.nu_pos (k + 2) (latticePt k I) (cube (latticePt n (crvar2Fine n k I r)) n) ω

/-- The average over the cells of the child `I` of `w_Q ψ(𝔹_{V_I, Q} (Id + a))`. -/
@[expose] noncomputable def crvar2Avg (n k : ℤ) (w : (Fin d → ℤ) → ℝ) (ψ : Mat d → ℝ)
    (I : Fin d → ℤ) (U : cellIndex d n k → Mat d) (a : Mat d) : ℝ :=
  cellAvg (cellIndex d n k) fun r ↦ w (crvar2Fine n k I r) * ψ (U r * (1 + a))

/-- Stationarity of one cell: the cell `r` of the child `I` has the law of the cell `r` of the origin child. -/
theorem crvar2_child_stat (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {n k : ℤ}
    (hnk : n ≤ k) (I r : Fin d → ℤ) (hr : r ∈ cellIndex d n k) {G : Mat d → ℝ≥0∞} (hG : Measurable G) :
    haveI := neZero_of_model M
    ∫⁻ ω, G (cubeMatrix M.nu_pos (k + 2) (latticePt k I)
        (cube (latticePt n (crvar2Fine n k I r)) n) ω) ∂M.P.toMeasure =
      ∫⁻ ω, G (cubeMatrix M.nu_pos (k + 2) 0 (cube (latticePt n r) n) ω) ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hsub : cube (latticePt n r) n ⊆ cube 0 (k + 2) := by
    have := (gndesc_cell_subset (n := n) (s := k + 2) (x := 0) (by omega)
      (by simpa using hr)).2
    rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this
  have h := gndesc_lintegral_translate d hd cstar γ hcstar M hM hRot (latticePt k I) 0 0
    (latticePt n r) hsub hsub (G := fun p ↦ G p.1) (hG.comp measurable_fst)
  simp only [add_zero] at h
  rw [crvar2_latticePt_fine n k I r hnk]
  exact h

/-- The average over the cells of the child of the expected `|𝔹|_F²` is the same for every child. -/
theorem crvar2_child_cellAvg (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n k : ℤ} (hnk : n ≤ k) (I : Fin d → ℤ) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun r ↦
        matInner (cubeMatrix M.nu_pos (k + 2) (latticePt k I)
          (cube (latticePt n (crvar2Fine n k I r)) n) ω)
          (cubeMatrix M.nu_pos (k + 2) (latticePt k I)
            (cube (latticePt n (crvar2Fine n k I r)) n) ω)) ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun r ↦
        matInner (cubeMatrix M.nu_pos (k + 2) 0 (cube (latticePt n r) n) ω)
          (cubeMatrix M.nu_pos (k + 2) 0 (cube (latticePt n r) n) ω)) ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hmeas : ∀ y : Fin d → ℤ, MeasurableSet (cube (latticePt n y) n) := fun y ↦
    (cube_isDomain _ _).1.measurableSet
  have hG : Measurable fun A : Mat d ↦ ENNReal.ofReal (matInner A A) :=
    gndesc_continuous_matInner_self.measurable.ennreal_ofReal
  have hmem (r : cellIndex d n k) : (r : Fin d → ℤ) - 0 ∈ cellIndex d n (k + 2 - 2) := by
    simp
  have hsub (r : cellIndex d n k) : cube (latticePt n (r : Fin d → ℤ)) n ⊆ cube 0 (k + 2) := by
    have := (gndesc_cell_subset (n := n) (s := k + 2) (x := 0) (by omega) (hmem r)).2
    rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this
  have hsubI (r : cellIndex d n k) : cube (latticePt n (crvar2Fine n k I r)) n ⊆
      cube (latticePt k I) (k + 2) := crvar2_cell_subset hnk I r.2
  have aF₁ (r : cellIndex d n k) : AEMeasurable (fun ω ↦ matInner
      (cubeMatrix M.nu_pos (k + 2) (latticePt k I) (cube (latticePt n (crvar2Fine n k I r)) n) ω)
      (cubeMatrix M.nu_pos (k + 2) (latticePt k I) (cube (latticePt n (crvar2Fine n k I r)) n) ω))
      M.P.toMeasure :=
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M (k + 2) _ (hmeas _) (hsubI r))
  have aF₂ (r : cellIndex d n k) : AEMeasurable (fun ω ↦ matInner
      (cubeMatrix M.nu_pos (k + 2) 0 (cube (latticePt n (r : Fin d → ℤ)) n) ω)
      (cubeMatrix M.nu_pos (k + 2) 0 (cube (latticePt n (r : Fin d → ℤ)) n) ω)) M.P.toMeasure :=
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M (k + 2) _ (hmeas _) (hsub r))
  rw [gndesc_lintegral_cellAvg (finite_cellIndex d n k) _ aF₁ (fun r ω ↦ gndesc_matInner_self_nonneg _),
    gndesc_lintegral_cellAvg (finite_cellIndex d n k) _ aF₂ (fun r ω ↦ gndesc_matInner_self_nonneg _)]
  congr 1
  refine finsum_congr fun r ↦ ?_
  exact crvar2_child_stat d hd cstar γ hcstar M hM hRot hnk I r r.2 hG

end IntermittentField
