module

public import IntermittentField.Genealogy.Descent.Tile
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.block_decomposition
import IntermittentField.Block.Factors.Scales
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Combine
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Descent.Stat
import AnomalousScaling.Frozen.cube_isDomain

/-! # Lemma 9.1(2) for one block (`06:29`)

`E ⨍_{Q ∈ 𝒞_n(□_{m-2})} |𝔹_{□_m,Q} - 𝔹_{W_{m-h}(Q),Q}|_F² ≤ Cγh` when `m ≥ n + 2 + j₁h` and `H_m(n) ≤ T`: from the
decomposition `𝔹_m - 𝔹_L = 𝔹_L 𝐓 + 𝔹_{L'} Σ + R` of Theorem 4.3, stationarity and Lemma 9.1(1).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- A fourth-moment bound `E r⁴ ≤ C a²` gives `E r² ≤ (C + 1) a`. -/
theorem gndesc_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Ω → ℝ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (h : ∫⁻ ω, ENNReal.ofReal (r ω ^ 4) ∂μ ≤ ENNReal.ofReal (C * a ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (r ω ^ 2) ∂μ ≤ ENNReal.ofReal ((C + 1) * a) := by
  have hpt : ∀ ω, ENNReal.ofReal (r ω ^ 2) ≤
      ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (r ω ^ 4) + ENNReal.ofReal (a / 2) := fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, one_mul, ← sub_nonneg]
    have : (r ω ^ 4 / (2 * a) + a / 2) - r ω ^ 2 = (r ω ^ 2 - a) ^ 2 / (2 * a) := by field_simp; ring
    rw [this]
    positivity
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (r ω ^ 4) + ENNReal.ofReal (a / 2) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (2 * a)) * ∫⁻ ω, ENNReal.ofReal (r ω ^ 4) ∂μ + ENNReal.ofReal (a / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (C * a ^ 2) + ENNReal.ofReal (a / 2) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 1 / (2 * a) * (C * a ^ 2) = C * a / 2 := by field_simp
        rw [this]
        nlinarith

variable {d : ℕ}

/-- `gndesc_lintegral_mul_indep` for the evaluation of an independent family at one index. -/
theorem gndesc_lintegral_mul_indep_eval {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Ω → ι → Mat d} {Tf : Ω → Mat d} (hT : Measurable Tf) (i₀ : ι)
    (hB : AEMeasurable (fun ω ↦ Φ ω i₀) μ) (hind : ProbabilityTheory.IndepFun Tf Φ μ) :
    ∫⁻ ω, ENNReal.ofReal (matInner (Φ ω i₀ * Tf ω) (Φ ω i₀ * Tf ω)) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (matInner (Φ ω i₀) (Φ ω i₀)) ∂μ) *
        ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Tf ω) ^ 2) ∂μ :=
  gndesc_lintegral_mul_indep hT (ψ := fun F : ι → Mat d ↦ F i₀) (measurable_pi_apply _) hB hind

/-- The term `𝔹_L 𝐓` of the decomposition: independence of `𝐓_z` from the cells of `I_z` and stationarity give
`E ⨍ |𝔹_{V_z,Q} 𝐓_z|² ≤ C_L · E|𝐓|²` where `C_L` bounds `E ⨍_{Q ∈ 𝒞_n(□_{L-2})} |𝔹_{□_L,Q}|²`. -/
theorem gndesc_oneBlock_A (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (Tf : Vec d → (ℤ → ShellField d) → Mat d)
    (hTm : ∀ z, Measurable (Tf z)) {c Cm : ℝ}
    (hind : ∀ I : pairIndex d n L' L m, ProbabilityTheory.IndepFun (Tf (latticePt n I.1.1))
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // n ≤ c.1 ∧
          cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt n I.1.1) (L - 2)}) ↦
        cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω) M.P.toMeasure)
    (hT2 : ∀ I : pairIndex d n L' L m, ∫⁻ ω, ENNReal.ofReal
      (matrixOperatorNorm (Tf (latticePt n I.1.1) ω) ^ 2) ∂M.P.toMeasure ≤ ENNReal.ofReal c)
    (hmom : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (L - 2)) fun y ↦
        matInner (cubeMatrix M.nu_pos L 0 (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos L 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤ ENNReal.ofReal Cm) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)) ∂M.P.toMeasure ≤ ENNReal.ofReal Cm * ENNReal.ofReal c := by
  have hmeas : ∀ y : Fin d → ℤ, MeasurableSet (cube (latticePt n y) n) := fun y ↦
    (cube_isDomain _ _).1.measurableSet
  have aL : ∀ (I : pairIndex d n L' L m) (y : pairCells d n L' I.1), AEMeasurable (fun ω ↦
      cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω)
      M.P.toMeasure := fun I y ↦ gndesc_aemeasurable_cubeMatrix M L _ (hmeas _)
    (gndesc_cell_subset (by omega) (gndesc_pair_sub_mem hs I y)).2
  have hmat : ∀ (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) (U : Mat d → ℝ),
      Continuous U → AEMeasurable (fun ω ↦ U (cubeMatrix M.nu_pos L (latticePt n I.1.1)
        (cube (latticePt n (y : Fin d → ℤ)) n) ω)) M.P.toMeasure := fun I y U hU ↦
    hU.measurable.comp_aemeasurable (aL I y)
  have hf : ∀ (I : pairIndex d n L' L m) (y : pairCells d n L' I.1), AEMeasurable (fun ω ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)) M.P.toMeasure := fun I y ↦
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable
      (gndesc_aemeasurable_mul (aL I y) (hTm _).aemeasurable)
  have hg : ∀ (I : pairIndex d n L' L m) (y : pairCells d n L' I.1), AEMeasurable (fun ω ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω))
      M.P.toMeasure := fun I y ↦ hmat I y (fun X ↦ matInner X X) gndesc_continuous_matInner_self
  have hterm : ∀ (I : pairIndex d n L' L m) (y : pairCells d n L' I.1), ∫⁻ ω, ENNReal.ofReal
      (matInner (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω *
          Tf (latticePt n I.1.1) ω)) ∂M.P.toMeasure ≤
      (∫⁻ ω, ENNReal.ofReal (matInner
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n I.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω))
        ∂M.P.toMeasure) * ENNReal.ofReal c := fun I y ↦ by
    have hsub := gndesc_cube_subset_cell (n := n) (by omega) (gndesc_pair_sub_mem hs I y)
    have h0 := gndesc_lintegral_mul_indep_eval (hTm _) ⟨(n, (y : Fin d → ℤ)), le_rfl, hsub⟩
      (by exact aL I y) (hind I)
    exact h0.trans (mul_le_mul' le_rfl (hT2 I))
  have step := gndesc_lintegral_pairCellAvg_le (n := n) (L' := L') (L := L) (m := m) (μ := M.P.toMeasure)
    hf hg (fun _ _ _ ↦ gndesc_matInner_self_nonneg _) (fun _ _ _ ↦ gndesc_matInner_self_nonneg _)
    (ENNReal.ofReal c) hterm
  refine step.trans (mul_le_mul' ?_ le_rfl)
  have hG : Measurable fun p : Mat d × Mat d ↦ matInner p.1 p.1 :=
    gndesc_continuous_matInner_self.measurable.comp measurable_fst
  calc _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matInner (cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)
            (cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure :=
        lintegral_congr fun ω ↦ by
          rw [gndesc_cellAvg_descentCentre_eq hs (fun c y ↦
            matInner (cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)
              (cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω))]
    _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (L - 2)) fun y ↦
          matInner (cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)
            (cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure :=
        gndesc_lintegral_cellAvg_descent d hd cstar γ hcstar M hM hRot (G := fun p ↦ matInner p.1 p.1)
          (by omega) (by omega) le_rfl (by omega) hG fun _ ↦ gndesc_matInner_self_nonneg _
    _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (L - 2)) fun y ↦
          matInner (cubeMatrix M.nu_pos L 0 (cube (latticePt n y) n) ω)
            (cubeMatrix M.nu_pos L 0 (cube (latticePt n y) n) ω)) ∂M.P.toMeasure :=
        lintegral_congr fun ω ↦ by
          congr 2
          funext y
          rw [gndesc_descentCentre_zero (by omega) y.2]
    _ ≤ _ := hmom

/-- Sums and differences of a.e. measurable random matrices are a.e. measurable. -/
theorem gndesc_aemeasurable_add_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → Mat d}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) :
    AEMeasurable (fun ω ↦ U ω + V ω) μ ∧ AEMeasurable (fun ω ↦ U ω - V ω) μ := by
  have e : ∀ (a b : Fin d), AEMeasurable (fun ω ↦ U ω a b) μ ∧ AEMeasurable (fun ω ↦ V ω a b) μ :=
    fun a b ↦ ⟨(measurable_pi_apply b).comp_aemeasurable (aemeasurable_pi_iff.1 hU a),
      (measurable_pi_apply b).comp_aemeasurable (aemeasurable_pi_iff.1 hV a)⟩
  exact ⟨aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦ (e a b).1.add (e a b).2,
    aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦ (e a b).1.sub (e a b).2⟩

/-- The combination step: `|𝔹_m - 𝔹_L|² ≤ 3(|𝔹_L 𝐓|² + |𝔹_{L'} Σ|² + |R|²)` and the bounds of Theorem 4.3(4). -/
theorem gndesc_oneBlock_B {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n L' L m : ℤ}
    (BM BL BL' : ∀ I : pairIndex d n L' L m, pairCells d n L' I.1 → Ω → Mat d)
    (Tf Pf Sf : pairIndex d n L' L m → Ω → Mat d)
    (aL : ∀ I y, AEMeasurable (BL I y) μ)
    (aL' : ∀ I y, AEMeasurable (BL' I y) μ) (aT : ∀ I, AEMeasurable (Tf I) μ)
    (aP : ∀ I, AEMeasurable (Pf I) μ) (aS : ∀ I, AEMeasurable (Sf I) μ) {b₁ b₂ b₃ : ℝ≥0∞}
    (e₁ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun I y ↦
      matInner (BL I y ω * Tf I ω) (BL I y ω * Tf I ω)) ∂μ ≤ b₁)
    (e₂ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun I y ↦
      matInner (BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω)
        (BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω) +
      matInner (BL' I y ω * Sf I ω) (BL' I y ω * Sf I ω)) ∂μ ≤ b₂)
    (e₃ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun I y ↦
      matInner (BM I y ω - BL I y ω * (1 + Tf I ω) - BL' I y ω * Sf I ω)
        (BM I y ω - BL I y ω * (1 + Tf I ω) - BL' I y ω * Sf I ω)) ∂μ ≤ b₃) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun I y ↦
      matInner (BM I y ω - BL I y ω) (BM I y ω - BL I y ω)) ∂μ ≤ 3 * (b₁ + b₂ + b₃) := by
  have sq : ∀ {X : Ω → Mat d}, AEMeasurable X μ → AEMeasurable (fun ω ↦ matInner (X ω) (X ω)) μ :=
    fun hX ↦ gndesc_continuous_matInner_self.measurable.comp_aemeasurable hX
  have aX : ∀ I y, AEMeasurable (fun ω ↦ BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω) μ := fun I y ↦
    (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_mul (aL I y)
      (gndesc_aemeasurable_add_sub aemeasurable_const (aT I)).1)
      (gndesc_aemeasurable_mul (aL' I y) (aP I))).2
  refine gndesc_lintegral_pairCellAvg_le3 (F := fun I y ω ↦ matInner (BM I y ω - BL I y ω)
    (BM I y ω - BL I y ω)) (f₁ := fun I y ω ↦ matInner (BL I y ω * Tf I ω) (BL I y ω * Tf I ω))
    (f₂ := fun I y ω ↦ matInner (BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω)
        (BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω) +
      matInner (BL' I y ω * Sf I ω) (BL' I y ω * Sf I ω))
    (f₃ := fun I y ω ↦ matInner (BM I y ω - BL I y ω * (1 + Tf I ω) - BL' I y ω * Sf I ω)
      (BM I y ω - BL I y ω * (1 + Tf I ω) - BL' I y ω * Sf I ω))
    (fun I y ↦ sq (gndesc_aemeasurable_mul (aL I y) (aT I)))
    (fun I y ↦ (sq (aX I y)).add (sq (gndesc_aemeasurable_mul (aL' I y) (aS I))))
    (fun I y ω ↦ ?_) (fun _ _ _ ↦ gndesc_matInner_self_nonneg _)
    (fun _ _ _ ↦ add_nonneg (gndesc_matInner_self_nonneg _) (gndesc_matInner_self_nonneg _))
    (fun _ _ _ ↦ gndesc_matInner_self_nonneg _) e₁ e₂ e₃
  have := gndesc_matInner_decomp_le (BM I y ω) (BL I y ω) (BL' I y ω) (Tf I ω) (Sf I ω)
  have := gndesc_matInner_self_nonneg (BL I y ω * (1 + Tf I ω) - BL' I y ω * Pf I ω)
  linarith

/-- The block matrices of the two scales of a pair are a.e. measurable on the cells of the pair. -/
theorem gndesc_aemeasurable_pairCells {d : ℕ} (M : ABKModel d) [NeZero d] {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (I : pairIndex d n L' L m) (y : pairCells d n L' I.1) :
    AEMeasurable (fun ω ↦ cubeMatrix M.nu_pos L (latticePt n I.1.1)
        (cube (latticePt n (y : Fin d → ℤ)) n) ω) M.P.toMeasure ∧
      AEMeasurable (fun ω ↦ cubeMatrix M.nu_pos L' (latticePt n I.1.2)
        (cube (latticePt n (y : Fin d → ℤ)) n) ω) M.P.toMeasure :=
  have hmeas := (cube_isDomain (latticePt n (y : Fin d → ℤ)) n).1.measurableSet
  ⟨gndesc_aemeasurable_cubeMatrix M L _ hmeas
      (gndesc_cell_subset (by omega) (gndesc_pair_sub_mem hs I y)).2,
    gndesc_aemeasurable_cubeMatrix M L' _ hmeas (gndesc_cell_subset (by omega) y.2).2⟩

/-- **Lemma 9.1(2), one block** (`06:29`). -/
theorem gndesc_oneBlock (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
              (cube (latticePt n y) n) ω)
          (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
            cubeMatrix M.nu_pos (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y)
              (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ * blockLength κ γ) := by
  obtain ⟨Hb, hHb, J₁, Hbd⟩ := block_decomposition d hd cstar hcstar κ hκ
  obtain ⟨Hs, hHs, Cs, γs, hγs, Hsf⟩ := gndesc_structureFn_le d hd cstar hcstar κ hκ T 2 le_rfl
  obtain ⟨Hm, hHm, Cm, γm, hγm, Hmf⟩ := gndesc_moment d hd cstar hcstar κ hκ T 2 le_rfl
  refine ⟨max (max Hb Hs) Hm, le_max_of_le_left (le_max_of_le_left hHb), J₁,
    fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Cb, γb, hγb, Hbl⟩ := Hbd J j₀ j₁ hJ₁ hJ hj₀ hj₁
  refine ⟨3 * ((max Cb 0 + 1) * max Cm 0 + 2 * max Cb 0 * max Cs 0), min (min γb γs) (min γm 1),
    by positivity, fun R hR γ hγ hγ0 hh M hM hRot n m hϱ hm hT ↦ ?_⟩
  have hγb' : γ ≤ γb := hγ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγm' : γ ≤ γm := hγ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ1 : γ ≤ 1 := hγ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by
    have : (1 : ℝ) ≤ max (max Hb Hs) Hm := le_max_of_le_left (le_max_of_le_left hHb)
    nlinarith
  have hmax : ∀ x, x ≤ max (max Hb Hs) Hm → x * (1 + R) ≤ blockLength κ γ := fun x hx ↦
    le_trans (mul_le_mul_of_nonneg_right hx (by linarith)) hh
  have hHb' := hmax Hb (le_max_of_le_left (le_max_left _ _))
  have hHs' := hmax Hs (le_max_of_le_left (le_max_right _ _))
  have hHm' := hmax Hm (le_max_right _ _)
  have := neZero_of_model M
  obtain ⟨Tf, P, Sig, hTm, hPm, hSm, h1, h2, h3, h4, h5, h5', h6⟩ :=
    Hbl R hR γ hγ hγb' hHb' M hM hRot n hϱ m hm
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have hs := bkfac_scale_le (h := blockLength κ γ) (n := n) (m := m) (j₀ := j₀) (j₁ := j₁)
    (by omega) (by omega) hm
  set L := m - blockLength κ γ with hL
  set L' := L - j₀ * blockLength κ γ with hL'
  have hH : ∀ s, n + 2 ≤ s → s ≤ m → height M.nu γ cstar s n ≤ T := fun s h1 h2 ↦
    (gndesc_height_mono hγ hcstar.1 h1 h2).trans hT
  have hT2 : ∀ I : pairIndex d n L' L m, ∫⁻ ω, ENNReal.ofReal
      (matrixOperatorNorm (Tf (latticePt n I.1.1) ω) ^ 2) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((max Cb 0 + 1) * (γ * blockLength κ γ)) := fun I ↦
    gndesc_lintegral_sq_le (le_max_right _ _) (by positivity)
      ((h2 I.1 I.2).2.1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
  have hmom := Hmf R hR γ hγ hγm' hHm' M hM hRot n L (by omega) hϱ (hH L (by omega) (by omega))
  simp only [div_self (two_ne_zero' ℝ), Real.rpow_one] at hmom
  have e₁ := gndesc_oneBlock_A d hd cstar γ hcstar M hM hRot hs Tf hTm (Cm := max Cm 0)
    (fun I ↦ (h1 I.1 I.2).1) hT2
    (hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨e0, he0⟩ : ∃ e0 : Vec d, vecNorm e0 = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by simp [vecNorm]⟩
  obtain ⟨k1, k2⟩ := h4 e0 he0 n le_rfl hm hs.1
  have hst := Hsf R hR γ hγ hγs' hHs' M hM hRot n L' hϱ (hH L' hs.1 (by omega)) hs.1 e0 he0
  have hst' := hst.trans (ENNReal.ofReal_le_ofReal (le_max_left Cs 0))
  have hγh : γ * 1 ≤ γ * blockLength κ γ := mul_le_mul_of_nonneg_left hh1 hγ.le
  have hb0 : 0 ≤ max Cb 0 * max Cs 0 := by positivity
  have e₂ := k1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left Cb 0) hγ.le)) hst')
  have e₃ := k2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left Cb 0) (sq_nonneg γ))) hst')
  rw [← ENNReal.ofReal_mul (by positivity)] at e₂ e₃
  have hB := gndesc_oneBlock_B _ _ _ _ _ _ (fun I y ↦ (gndesc_aemeasurable_pairCells M hs I y).1)
    (fun I y ↦ (gndesc_aemeasurable_pairCells M hs I y).2)
    (fun I ↦ (hTm _).aemeasurable) (fun I ↦ (hPm _).aemeasurable) (fun I ↦ (hSm _).aemeasurable)
    e₁ e₂ e₃
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (hB.trans ?_)
  · exact congrArg ENNReal.ofReal (gndesc_cellAvg_descentCentre_eq hs (fun c y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)))
  · rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ max Cb 0 * max Cs 0 := by positivity
    nlinarith [mul_nonneg h0 hγ.le, mul_nonneg (mul_nonneg h0 hγ.le) hγ.le, mul_nonneg
      (mul_nonneg (mul_nonneg h0 hγ.le) hγ.le) (sub_nonneg.2 hγh),
      mul_nonneg (mul_nonneg h0 hγ.le) (sub_nonneg.2 hγ1)]

end IntermittentField
