module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Splitting off one coordinate

`ℝ^{n+1} ≃ ℝ × ℝ^n` (the `i`-th coordinate and the others) preserves volume, so a Bochner integral over `ℝ^{n+1}` is
an integral over `t` of an integral over `y`, where the point is `Fin.insertNth i t y`.
-/

public section

open MeasureTheory

namespace IntermittentField

variable {n : ℕ} (i : Fin (n + 1))

theorem ivcells_measurePreserving_insertNth :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℝ))
      volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm

theorem ivcells_integrable_split {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Integrable F) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.insertNth i p.1 p.2)) := by
  have := (ivcells_measurePreserving_insertNth i).integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.measurableEmbedding |>.2 hF
  exact this

/-- Splitting off the `i`-th coordinate, the line variable outermost. -/
theorem ivcells_integral_split {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ t, ∫ y, F (Fin.insertNth i t y) := by
  rw [← (ivcells_measurePreserving_insertNth i).integral_comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.measurableEmbedding F]
  exact integral_prod (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.insertNth i p.1 p.2)) (ivcells_integrable_split i hF)

theorem ivcells_mem_box (a b : Fin (n + 1) → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    (Fin.insertNth i t y : Fin (n + 1) → ℝ) ∈ Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)) ↔
      t ∈ Set.Ioo (a i) (b i) ∧
        y ∈ Set.pi Set.univ (fun j : Fin n ↦ Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))) := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  rw [Fin.forall_iff_succAbove i]
  simp

/-- The integral over a box, split along the `i`-th coordinate. -/
theorem ivcells_setIntegral_box (a b : Fin (n + 1) → ℝ) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF : IntegrableOn F (Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)))) :
    ∫ x in Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)), F x =
      ∫ t in Set.Ioo (a i) (b i), ∫ y in Set.pi Set.univ
        (fun j : Fin n ↦ Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))), F (Fin.insertNth i t y) := by
  have hmp := ivcells_measurePreserving_insertNth (n := n) i
  have hemb := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.measurableEmbedding
  have hpre : (fun p : ℝ × (Fin n → ℝ) ↦ (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℝ)) ⁻¹'
      Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)) = Set.Ioo (a i) (b i) ×ˢ Set.pi Set.univ
        (fun j : Fin n ↦ Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))) := by
    ext ⟨t, y⟩
    exact ivcells_mem_box i a b t y
  rw [← hmp.setIntegral_preimage_emb hemb F, hpre]
  have hint := (hmp.integrableOn_comp_preimage hemb).2 hF
  rw [hpre] at hint
  exact setIntegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.insertNth i p.1 p.2)) hint

end IntermittentField
