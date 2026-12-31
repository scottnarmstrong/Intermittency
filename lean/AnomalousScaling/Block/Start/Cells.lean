module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Block.Defect12.Pathwise
import AnomalousScaling.Fresh.Inner.Structure
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# The base moment and cell averaging

At the starting scale the translated child has one cell. At a positive
gap the Haar identity reduces the structure function to the mean of the
integrable parent cell moments.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

variable {d : ℕ}

theorem firstScales_child_moment (M : ABKModel d) {γ cstar : ℝ} (hd : 2 ≤ d)
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n : ℤ) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (z : Fin d → ℤ)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p (n + 2) < ⊤) :
    let _ := neZero_of_model M
    let f ω := vecNorm (matVecMul (matTranspose (innerMatrix M.nu_pos (n + 2) (latticePt n z) ω)) e') ^ p
    Integrable f M.P.toMeasure ∧ (∫ ω, f ω ∂M.P.toMeasure) = (structureFunction M n e e' p (n + 2)).toReal := by
  let : NeZero d := neZero_of_model M
  let f (z : Fin d → ℤ) ω :=
    vecNorm (matVecMul (matTranspose (innerMatrix M.nu_pos (n + 2) (latticePt n z) ω)) e') ^ p
  have hzero : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  have htranslate (ω : ℤ → ShellField d) : f z ω = f 0 (envPull 1 (latticePt n z) ω) := by
    have hz : z - z ∈ cellIndex d n (n + 2 - 2) := by
      rw [sub_self]
      exact AnomalousScaling.Proof.recurrence_zero_mem_cellIndex d _ _
    have hz₀ : (0 : Fin d → ℤ) - 0 ∈ cellIndex d n (n + 2 - 2) := by
      rw [sub_self]
      exact AnomalousScaling.Proof.recurrence_zero_mem_cellIndex d _ _
    have h := cellMatrix_translate M.nu_pos (n := n) (l := n + 2) le_rfl z hz₀
      (show z + 0 - z ∈ cellIndex d n (n + 2 - 2) by simpa only [add_zero] using hz) ω
    have hcongr (w : Fin d → ℤ) (hw : w = z) (hw' : w - z ∈ cellIndex d n (n + 2 - 2)) :
        cellMatrix M.nu_pos (le_rfl : n + 2 ≤ n + 2) hw' ω =
          cellMatrix M.nu_pos (le_rfl : n + 2 ≤ n + 2) hz ω := by
      subst w
      rfl
    rw [hcongr _ (add_zero z) _] at h
    change _ = cellMatrix M.nu_pos (le_rfl : n + 2 ≤ n + 2) hz₀ (envPull 1 (latticePt n z) ω) at h
    rw [blk_cellMatrix_child _ _ _ _ _ _, blk_cellMatrix_child _ _ _ _ _ _] at h
    unfold f
    rw [h]
  have hf (w : Fin d → ℤ) : Measurable (f w) :=
    (AnomalousScaling.Proof.continuous_recurrence_cell_power e' (show 0 ≤ p by linarith only [hp])).measurable.comp
      (AnomalousScaling.Fresh.measurable_innerMatrix _ _ _)
  have heq : (∫⁻ ω, ENNReal.ofReal (f z ω) ∂M.P.toMeasure) = structureFunction M n e e' p (n + 2) := by
    simp_rw [htranslate]
    rw [← lintegral_map (hf 0).ennreal_ofReal (measurable_envPull 1 (latticePt n z)),
      map_envPull M hR (one_mem _)]
    simpa only [f, hzero] using
      (AnomalousScaling.Fresh.structureFunction_base_eq_inner_power d hd cstar hcstar γ hγ M hM hR n he he' hp).symm
  have hnonneg : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ f z ω :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hint : Integrable (f z) M.P.toMeasure :=
    ⟨(hf z).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 (by rw [heq]; exact hS)⟩
  exact ⟨hint, (integral_eq_lintegral_of_nonneg_ae hnonneg hint.1).trans (congrArg ENNReal.toReal heq)⟩

theorem firstScales_average_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set (Fin d → ℤ)} [Finite s] [Nonempty s] {f : Ω → s → ℝ} {a b : ℝ}
    (hf : ∀ y, Integrable (fun ω ↦ f ω y) μ)
    (h0 : ∀ ω y, 0 ≤ f ω y) (herr : ∀ y, |(∫ ω, f ω y ∂μ) - a| ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ |t - a| ≤ b ∧
      (∫⁻ ω, ENNReal.ofReal (cellAvg s (f ω)) ∂μ) = ENNReal.ofReal t := by
  classical
  let t := ∫ ω, cellAvg s (f ω) ∂μ
  have hnn : ∀ ω, 0 ≤ cellAvg s (f ω) :=
    fun ω ↦ div_nonneg (finsum_nonneg (h0 ω)) (Nat.cast_nonneg _)
  refine ⟨t, integral_nonneg hnn, ?_,
    (ofReal_integral_eq_lintegral_ofReal (AnomalousScaling.Proof.recurrence_integrable_cellAvg hf)
      (ae_of_all _ hnn)).symm⟩
  let : Fintype s := Fintype.ofFinite s
  have hcard : 0 < (Fintype.card s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change |(∫ ω, cellAvg s (f ω) ∂μ) - a| ≤ b
  rw [AnomalousScaling.Proof.recurrence_integral_cellAvg hf, cellAvg, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, abs_le]
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun y _ ↦
        (show a - b ≤ ∫ ω, f ω y ∂μ from by linarith only [(abs_le.mp (herr y)).1])
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm] at h
    linarith only [(le_div_iff₀ hcard).mpr h]
  · have h := Finset.sum_le_sum (s := Finset.univ) fun y _ ↦
        (show (∫ ω, f ω y ∂μ) ≤ a + b from by linarith only [(abs_le.mp (herr y)).2])
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm] at h
    linarith only [(div_le_iff₀ hcard).mpr h]

end AnomalousScaling.Block
