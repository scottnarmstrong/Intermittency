module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Exports.ABKInputsP3

/-!
# `M(U; ·)` is Lipschitz for the normalized `L²(U)` distance (08:180)

`|M(U; f) - M(U; g)| ≤ 3^{-l} ‖f - g‖_{L̲²(U)}`, since the mean minimizes the `L̲²` deviation. This gives the
continuity of `M(U; ·)` in `L²` and in the sup norm, for the limit `ν ↓ 0` of `(e.ex.oscsum)`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
  Algsuperdiff.Section4.Provider.ExcessDecay

namespace IntermittentField

variable {d : ℕ}

private theorem exoscl_osc_le {U : Set (Vec d)} (hm : MeasurableSet U) (hpos : 0 < (volume U).toReal)
    (hfin : volume U ≠ ⊤) (l : ℤ) {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    cubeOscillation U l f ≤ cubeOscillation U l g + (3 : ℝ) ^ (-l) * normalizedL2On U (fun x ↦ f x - g x) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hfin.lt_top⟩
  have h1 := normalizedL2On_sub_volumeAverage_le hm hpos hfin (hf.integrable one_le_two) hf.integrable_sq
    (volumeAverage U g)
  have h2 : normalizedL2On U (fun x ↦ f x - volumeAverage U g) ≤
      normalizedL2On U (fun x ↦ f x - g x) + normalizedL2On U (fun x ↦ g x - volumeAverage U g) := by
    have e : (fun x ↦ f x - volumeAverage U g) =
        fun x ↦ (f x - g x) + (g x - volumeAverage U g) := by funext x; ring
    rw [e]
    exact normalizedL2On_add_le (f := fun x ↦ f x - g x) (g := fun x ↦ g x - volumeAverage U g)
      (hf.sub hg) (hg.sub (memLp_const (volumeAverage U g)))
  unfold cubeOscillation
  calc _ ≤ (3 : ℝ) ^ (-l) * (normalizedL2On U (fun x ↦ g x - volumeAverage U g) +
        normalizedL2On U (fun x ↦ f x - g x)) :=
        mul_le_mul_of_nonneg_left (by linarith) (zpow_nonneg (by norm_num) _)
    _ = _ := by ring

/-- `M(U; ·)` is `3^{-l}`-Lipschitz for the normalized `L²(U)` distance, on `L²(U)`. -/
theorem exosc_oscillation_sub_le {U : Set (Vec d)} (hm : MeasurableSet U) (hpos : 0 < (volume U).toReal)
    (hfin : volume U ≠ ⊤) (l : ℤ) {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    |cubeOscillation U l f - cubeOscillation U l g| ≤
      (3 : ℝ) ^ (-l) * normalizedL2On U (fun x ↦ f x - g x) := by
  rw [abs_le]
  have h1 := exoscl_osc_le hm hpos hfin l hf hg
  have h2 := exoscl_osc_le hm hpos hfin l hg hf
  rw [normalizedL2On_sub_comm] at h2
  constructor <;> linarith

end IntermittentField
