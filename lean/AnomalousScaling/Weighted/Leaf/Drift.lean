module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Model.Core.Model
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.RegC.Forcing
import AnomalousScaling.Prelim.RegC.SkewForcing
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Size of the skew forcing

The skew-field clause of localized regularity (AZ 05:325–329), applied
on the child window with the same scale for the forcing and its estimate.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Prelim

/-- The Hölder estimate and the two derivative bounds control the forcing
of a skew perturbation, with the window radius measured before dividing by `σ̄`. -/
theorem exists_leaf_sizeDelta_skew (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ),
      ∀ {γ : ℝ} (model : ABKModel d), IsShellModel model γ cstar → γ ≤ γ₀ →
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (z : Vec d) (l : ℤ),
      let W := rotCube R z l
      ∀ (u : Vec d → ℝ), ContinuousOn u (closure W) →
      ∀ (q : Vec d → Mat d), IsSkewW2Infty W q →
      ∀ {A Z : ℝ}, 0 ≤ A → 0 ≤ Z →
      (∀ x ∈ W, ∀ y ∈ W, |u x - u y| ≤
        A * (3 : ℝ) ^ ((l : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) →
      (∀ᵐ x ∂volume.restrict W, |u x - volumeAverage W u| ≤ A * (3 : ℝ) ^ (l : ℝ)) →
      skewSize 1 l W q ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * l) * Z) →
      sizeDelta (sigmaBar model) l W (fun x ↦ (u x - volumeAverage W u) • skewFieldDiv q x) ≤
        ENNReal.ofReal (C * Real.sqrt γ * Z * A) := by
  obtain ⟨γ₀, hγ₀, C₀, hC₀, hprod⟩ := exists_regularity_sizeDelta_product d hcstar
  let B : ℝ := (d : ℝ) ^ (3 / 2 : ℝ)
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_neZero d) (by norm_num)
  refine ⟨γ₀, hγ₀, C₀ * B, one_le_mul_of_one_le_of_one_le hC₀ hB, ?_⟩
  intro γ model hm hγ R hR z l W u hu q hq A Z hA hZ hh huB hsize
  have hW := rotCube_isDomain hR z l
  obtain ⟨_, F, D, hF₀, hD₀, hF, hD, hsize'⟩ :=
    perturb_skewSize_bounds hW.1 hW.2.1 hq one_pos l
  have hFD : (3 : ℝ) ^ (l : ℝ) * F + (3 : ℝ) ^ (2 * l : ℝ) * D ≤
      (3 : ℝ) ^ (γ * l) * Z := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsize
    rw [ENNReal.toReal_ofReal (by positivity), ← one_mul (skewSize 1 l W q).toReal,
      ← hsize'] at H
    rw [Real.rpow_intCast, mul_comm 2 (l : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_two, Real.rpow_intCast]
    exact H
  obtain ⟨hf, hG, hweak, hfb, hGb, _⟩ := regularity_skewDiv_forcing_data
    hW.1 hq hF₀ hD₀ hF hD γ l
  have hscale : (3 : ℝ) ^ (l : ℝ) * (B * F) + (3 : ℝ) ^ (2 * l : ℝ) * (B * D) ≤
      (3 : ℝ) ^ (γ * l) * (B * Z) := by
    calc
      _ = B * ((3 : ℝ) ^ (l : ℝ) * F + (3 : ℝ) ^ (2 * l : ℝ) * D) := by ring
      _ ≤ B * ((3 : ℝ) ^ (γ * l) * Z) := mul_le_mul_of_nonneg_left hFD (zero_le_one.trans hB)
      _ = _ := by ring
  have H := hprod γ model hm hγ R hR z l u hu _ _ hf hG hweak A (B * Z) (B * F)
    (B * D) hA (by positivity) (by positivity) (by positivity) hh huB hfb hGb hscale
    R hR z l le_rfl (subset_refl _)
  have hσ : sigmaBar model = fun k ↦ (Annealed.sigmaBar model k : ℝ) := rfl
  change _ ≤ ENNReal.ofReal (C₀ * B * Real.sqrt γ * Z * A)
  rw [hσ]
  refine H.trans_eq ?_
  rw [sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one]
  congr 1
  ring

end AnomalousScaling.Weighted
