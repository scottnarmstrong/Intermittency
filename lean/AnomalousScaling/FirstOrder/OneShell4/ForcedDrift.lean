module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.OneShell4.DriftProduct

/-!
# The drift times the child response

AZ 13:403 bounds the drift term by the energy and fractional forcing
of the child response. The shell amplitude controls the fractional
forcing and introduces the small fractional-order loss.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The drift bound in AZ 13:403 on a cube of the lower chain. `B` bounds
the drift at scale (L) after dividing by the comparator diffusivity;
`Γ` bounds the fractional weight. -/
theorem exists_oneShell_band_child_drift_le (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t L k : ℤ), t ≤ L →
      ∀ η : CoeffField d, IsUniformlyElliptic (cube x t) η →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ y ∂volume.restrict (cube x t), symmPart (η y) = ν • (1 : Mat d)) →
      foError (s / 8) σ x t η ≤ 1 →
      ∀ (v : H1Function (cube x t)), Measurable v.toFun →
      ∀ (g : Vec d → Vec d) (θ : ℝ), IsDivFormWeakSolutionOn η (cube x t) v g →
      HasFoAmplitude σ s θ x t k g →
      ∀ Γ : ℝ, (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) ≤ Γ →
      ∀ E : ℝ, foEnergy σ ν (cube x t) v.grad ≤ E →
      ∀ (f : Vec d → Vec d) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ y ∈ cube x t, vecNorm (f y) ≤ σ * B * (3 : ℝ) ^ (-L)) →
      (∀ y ∈ cube x t, ∀ z ∈ cube x t,
        vecNorm (f y - f z) ≤ σ * B * (3 : ℝ) ^ (-(2 * L)) * vecNorm (y - z)) →
      let D := fun y ↦ (v.toFun y - volumeAverage (cube x t) v.toFun) • f y
      MemVectorL2 (cube x t) D ∧ fracSeminorm s (cube x t) D ≠ ∞ ∧
        foNegForcing σ x t D + foForcing σ s x t D ≤
          C * B * (3 : ℝ) ^ (t - L) * (E + Γ * θ) := by
  obtain ⟨C, hC, HC⟩ := foGood_osc_solution d hs hs4
  obtain ⟨D, hD, HD⟩ := exists_band_drift_forcing_le d (hs4.trans (by norm_num))
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro x t L k ht η hη ν σ hν hσ hsymm hε v hvm g θ hv hamp Γ hΓ E hE f B hB hf hsize hlip F
  obtain ⟨hg, hgf, hbound, -⟩ := hamp
  have hW : 0 < (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) := Real.rpow_pos_of_pos three_pos _
  have hn : 0 ≤ σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) :=
    mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _)
  have hθ : 0 ≤ θ := by
    exact (add_nonneg hn (mul_nonneg (Real.rpow_nonneg zero_le_three _)
      (foForcing_nonneg hσ.le ..))).trans hbound
  have hF : foForcing σ s x t g ≤ Γ * θ := by
    rw [Real.rpow_neg zero_le_three] at hbound
    exact ((inv_mul_le_iff₀ hW).1 ((le_add_of_nonneg_left hn).trans hbound)).trans
      (mul_le_mul_of_nonneg_right hΓ hθ)
  have hE0 := (foEnergy_nonneg σ ν (cube x t) v.grad).trans hE
  have hΓ0 := hW.le.trans hΓ
  have hosc := (HC x t η hη ν hν hsymm σ hσ g hg hgf v hv x t Set.Subset.rfl hε).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add hE hF) hC.le))
  have hoscf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hosc
  have hoscR := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ C * (E + Γ * θ)) hosc
  obtain ⟨hFL, hFf, hFR⟩ := HD x t L ht σ (σ * B) hσ (mul_nonneg hσ.le hB) v.toFun f hvm hf
    v.memL2 hoscf hsize hlip
  refine ⟨hFL, hFf, hFR.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hoscR (by positivity)).trans_eq ?_
  have hcancel : σ⁻¹ * (σ * B) = B := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  calc
    _ = D * (σ⁻¹ * (σ * B)) * (3 : ℝ) ^ (t - L) * (C * (E + Γ * θ)) := by ring
    _ = _ := by rw [hcancel]; ring

end AnomalousScaling.FirstOrder
