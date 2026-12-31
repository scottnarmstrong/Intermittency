module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Tree.Backward.Adapted
public import MatrixChaos.Tree.Backward.Reverse
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Ito.Exist.Right
import MatrixChaos.Common.Euler.Moments.Martingale
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Process.Exist.Drivers
import MatrixChaos.Tree.Backward.Version

/-! # The right Euler limits of the reversed driver: the adapted continuous solution

`sections/06-pf-brownian.tex:71`. For a Step-1 driver `B` on `[0, Λ]`, the right Euler limits of the reversed
driver `B̌ = backRev B Λ` have a version `Y` which is continuous, constant after `Λ`, adapted to the augmented
filtration of `B̌`, and solves `Y_t = 1 + ∫_0^t Y dB̌` (limit in probability of the dyadic Itô sums).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- **The solution of the equation for the reversed driver.** -/
theorem IsEulerDriver.exists_backward_version (h : IsEulerDriver P Λ C₀ B Sig) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ (∀ t, Y t = Y (min t Λ)) ∧
      (∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProductRight (backRev B Λ) s (2 ^ n)) atTop (Y s)) ∧
      (∀ s ≤ Λ, Measurable[augmentedFiltration P (backRev B Λ) (measurable_backRev h.measurable) s]
        (Y s)) ∧
      ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
        (fun n ω => stochSum 0 (backRev B Λ) Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
        (fun ω => (Y t ω - 1) i j) := by
  have hr := h.reverse
  obtain ⟨Y, hYm, hYc, hYk, hYL⟩ := hr.exists_continuousVersion_right
  refine ⟨Y, hYm, hYc, hYk, hYL, fun s hs => ?_, fun t ht i j =>
    tendstoInMeasure_stochSum_zero_right hr hYL ht i j⟩
  let 𝓕 := augmentedFiltration P (backRev B Λ) (measurable_backRev h.measurable)
  have hT : Measurable (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_id.matrix_transpose.measurable
  have hZ : TendstoInL2 P (fun n : ℕ => eulerProd (fun t ω => (backRev B Λ t ω)ᵀ)
      (uniformPartition s (2 ^ n))) atTop (fun ω => (Y s ω)ᵀ) := by
    have e (n : ℕ) (ω : Ω) : (eulerProductRight (backRev B Λ) s (2 ^ n) ω)ᵀ =
        eulerProd (fun t ω => (backRev B Λ t ω)ᵀ) (uniformPartition s (2 ^ n)) ω := by
      rw [transpose_eulerProductRight, eulerProduct_eq_eulerProd]
      simp only [one_smul]
    simpa only [e] using tendstoInL2_transpose (hYL s hs)
  have hind : ∀ s ≤ Λ, Indep (MeasurableSpace.comap
      (fun ω (v : Set.Icc s Λ) => (backRev B Λ v ω)ᵀ - (backRev B Λ s ω)ᵀ) inferInstance) (𝓕 s) P := by
    intro s hs
    refine indep_of_indep_of_le_left (hr.indep_augmentedFiltration hs) ?_
    have hφ : Measurable (fun (f : Set.Icc s Λ → Matrix (Fin d) (Fin d) ℝ) v => (f v)ᵀ) :=
      Measurable.of_eval fun v => hT.comp (measurable_pi_apply v)
    have e : (fun ω (v : Set.Icc s Λ) => (backRev B Λ v ω)ᵀ - (backRev B Λ s ω)ᵀ) =
        (fun (f : Set.Icc s Λ → Matrix (Fin d) (Fin d) ℝ) v => (f v)ᵀ) ∘
          (fun ω (v : Set.Icc s Λ) => backRev B Λ v ω - backRev B Λ s ω) := by
      funext ω v
      simp only [Function.comp_apply, transpose_sub]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have := measurable_limit_eulerProd hr.transpose 𝓕
    (fun u hu => hT.comp (hr.measurable_augmentedFiltration u)) hind (fun s => le_sup_right) hs
    (hT.comp (hYm s)) hZ
  have e : Y s = (Matrix.transpose ∘ Matrix.transpose) ∘ Y s := by
    funext ω
    simp
  rw [e]
  exact hT.comp this

end MatrixChaos
