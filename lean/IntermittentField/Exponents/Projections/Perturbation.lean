module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Weighted.TransferB.BadPrelim

/-!
# Error bound after centering a band of shells

The deterministic step in the proof of Lemma 8.2(a). The same centering
cube can be used for each observation cube in the surrounding set.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- On a small cube contained in a bounded convex set, subtract the mean shell band
over another cube in the same set. The error on the observation cube then obeys the
cubic perturbation bound of Lemma 8.2(a). -/
theorem exproj_centered_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i m : ℤ}, ∀ {U : Set (Vec d)}, IsOpen U →
      Bornology.IsBounded U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∀ {x x₁ : Vec d}, rotCube 1 x i ⊆ U → rotCube 1 x₁ i ⊆ U →
      ∀ {ν σ : ℝ}, 0 < ν → 0 < σ → ∀ ω : ℤ → ShellField d,
      let K := shellBand ω i m
      let E := homogErrorS (1 / 32) 1 x i (coeffField ν i ω).toFun σ
      let B := (skewSize σ i U K).toReal
      skewSize σ i U K ≠ ∞ ∧
      homogErrorS (1 / 32) 1 x i
          (fun y ↦ coeffField ν m ω y - volumeAverageMat (rotCube 1 x₁ i) K) σ ≤
        C * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨A, hA, HA⟩ := familyError_add_smooth_skew_le (d := d) hd C₀
  refine ⟨A * (1 / 32 : ℝ)⁻¹, by positivity, ?_⟩
  intro i m U hU hUb hconv hdiam x x₁ hx hx₁ ν σ hν hσ ω K E B
  let G := rotCube (1 : Mat d) x₁ i
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hG := rotCube_isDomain h₁ x₁ i
  have hGpos : 0 < (volume G).toReal :=
    ENNReal.toReal_pos (hG.1.measure_pos volume hG.2.2).ne' hG.2.1.measure_lt_top.ne
  have ha := coeffField_isUniformlyElliptic hν i ω hUb
  have hK : IsSkewW2Infty U K := by
    have heq : K = fun y ↦ (coeffField ν m ω y - coeffField ν i ω y : Mat d) := by
      funext y
      rw [coeffField_eq_add_shellBand ν ω i m y, add_sub_cancel_left]
    rw [heq]
    exact Root.rootNear_isSkewW2Infty ν m i ω hconv hUb
  have hs : (0 : ℝ) < 1 / 32 := by norm_num
  have hsub : ∀ k, ∀ Q ∈ subcubeFamily (1 : Mat d) x i k, Q ⊆ U := by
    intro k Q hQ
    by_cases hk : k ≤ i
    · simp only [subcubeFamily, ite_eq_left hk] at hQ
      exact (Weighted.subset_of_mem_triadicSubcubes hk hQ).trans hx
    · simp [subcubeFamily, hk] at hQ
  have htop : ∀ k > i + 2, subcubeFamily (1 : Mat d) x i k = ∅ := by
    intro k hk
    exact ite_eq_right (by omega)
  have hw : ∀ k, (subcubeFamily (1 : Mat d) x i k).Nonempty →
      scaleWeight (1 / 32) i k = (1 - (3 : ℝ) ^ (-(2 * (1 / 32 : ℝ)))) *
        (3 : ℝ) ^ (-(2 * (1 / 32 : ℝ)) * ((i - k : ℤ) : ℝ)) := by
    intro k hk
    by_cases hki : k ≤ i
    · exact ite_eq_left hki
    · simp [subcubeFamily, hki] at hk
  have h := (HA (l := i) hs le_rfl hσ hU hUb hconv hdiam hG.1.measurableSet hGpos hx₁
    (FirstOrder.foFamily_isWeighted hs x i) (FirstOrder.foFamily_isSubdivisionClosed x i)
    htop hw hsub ha hK).2
  have hfield : (fun y ↦ (coeffField ν i ω).toFun y + (K y - volumeAverageMat G K)) =
      fun y ↦ (coeffField ν m ω y - volumeAverageMat G K : Mat d) := by
    funext y
    rw [coeffField_eq_add_shellBand ν ω i m y, add_sub_assoc]
  have hc := Weighted.continuous_symm_subtractedField ν m i hG.1.measurableSet ω
  have hb := Root.isUniformlyElliptic_rotCube_of_continuousOn h₁ (x := x) (l := i)
    hν hc.1.continuousOn (fun y _ ↦ hc.2 y)
  rw [hfield, ← homogErrorS_eq_familyError h₁ (perturb_elliptic_restrict ha hx) hs hσ,
    ← homogErrorS_eq_familyError h₁ hb hs hσ] at h
  exact ⟨(perturb_skewSize_bounds hU hUb hK hσ i).1, h⟩

end IntermittentField
