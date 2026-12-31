module

public import QuenchedIntermittency.Separation.Growth.Errors.Regularity
import AnomalousScaling.FirstOrder.OneShell4.DriftProduct
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.Pythagoras

/-!
# The forcing from the shifted-shell drift

The estimate on `G₁ = b(u - (u)_W)` in `08-separation.tex:101`. The drift
bounds are expressed at the scale of the observation cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support AnomalousScaling AnomalousScaling.FirstOrder
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- The drift product in Step 2 lies in `L²(W)` and its order-`1/8`
fractional seminorm, multiplied by `3^(l/8)`, is bounded by the drift budget
times the oscillation on the enlarged cube. -/
theorem qigrowA_drift_forcing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (a : CoeffField d),
      let W := cube x l
      let V := rotCube 1 x (l + 2)
      IsUniformlyElliptic V a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict V, symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H Hplus : Mat d, matTranspose H = -H → matTranspose Hplus = -Hplus →
      ∀ σ σplus : ℝ, 0 < σ → 0 < σplus → σplus ≤ 2 * σ →
      homogErrorS (1 / 64) 1 x l (fun p ↦ a p - H) σ ≤ 1 →
      homogErrorS (1 / 64) 1 x (l + 2) (fun p ↦ a p - Hplus) σplus ≤ 1 →
      ∀ u : H1Function V, IsDivFormWeakSolutionOn a V u 0 →
      ∀ (A : ℝ), 0 ≤ A → ∀ b : Vec d → Vec d, Continuous b →
      (∀ y ∈ W, vecNorm (b y) ≤ A * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ W, ∀ z ∈ W, vecNorm (b y - b z) ≤ A * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      let G := fun p ↦ (u.toFun p - volumeAverage W u.toFun) • b p
      MemVectorL2 W G ∧ ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ))) *
        fracSeminorm (1 / 8) W G ≤ ENNReal.ofReal (C * A * cubeOscillation V (l + 2) u.toFun) := by
  obtain ⟨B, hB, hFrac⟩ := qigrowA_fractional d (t := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hForcing⟩ := exists_band_drift_forcing_le d (s := 1 / 8) (by norm_num)
  let P := 9 * Real.sqrt ((9 : ℝ) ^ d)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨D * (P + B), mul_pos hD (add_pos_of_nonneg_of_pos hP hB), ?_⟩
  intro x l a W V ha ν hν hsym H Hplus hH hHplus σ σplus hσ hσplus hratio herr herrplus
    u hu A hA b hb hsize hlip G
  let M := cubeOscillation V (l + 2) u.toFun
  have hM : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hV : V = cube x (l + 2) := compare_rotCube_one x (l + 2)
  have hsub : W ⊆ V := hV ▸ compare_cube_mono x (by omega)
  have hbox : TwoLevel.IsBox V (l + 2) := hV ▸ TwoLevel.isBox_cube x (l + 2)
  have hosc := TwoLevel.cubeOscillation_le_of_subset_box hbox (TwoLevel.isBox_cube x l) hsub u.memL2
  have hvol : (volume V).toReal / (volume W).toReal = (9 : ℝ) ^ d := by
    change (volume V).toReal / (volume (cube x l)).toReal = _
    rw [hV, (compare_cube_domain x (l + 2)).2.2.2, (compare_cube_domain x l).2.2.2,
      zpow_add₀ three_ne_zero, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  have hosc' : cubeOscillation W l u.toFun ≤ P * M := by
    change _ ≤ (3 : ℝ) ^ (l + 2 - l) * Real.sqrt ((volume V).toReal / (volume W).toReal) * M at hosc
    simpa only [add_sub_cancel_left, hvol, zpow_two, show (3 : ℝ) * 3 = 9 by norm_num] using hosc
  have hfrac := hFrac x l a ha ν hν hsym H Hplus hH hHplus σ σplus hσ hσplus hratio
    herr herrplus u hu
  rw [compare_rotCube_one] at hfrac
  have hfo : foOsc (1 / 8) x l u.toFun ≤ ENNReal.ofReal ((P + B) * M) := by
    unfold foOsc
    refine (add_le_add (ENNReal.ofReal_le_ofReal hosc')
      (mul_le_mul_right hfrac _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hexp : (3 : ℝ) ^ ((1 / 8 - 1) * (l : ℝ)) * (3 : ℝ) ^ ((1 - 1 / 8) * (l : ℝ)) = 1 := by
      rw [← Real.rpow_add three_pos, show (1 / 8 - 1) * (l : ℝ) + (1 - 1 / 8) * (l : ℝ) = 0 by ring,
        Real.rpow_zero]
    rw [← mul_assoc ((3 : ℝ) ^ ((1 / 8 - 1) * (l : ℝ))), mul_left_comm _ B, hexp, mul_one, ← ENNReal.ofReal_add (mul_nonneg hP hM) (mul_nonneg hB.le hM),
      add_mul]
  have hL : MemLp u.toFun 2 (volume.restrict W) := u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  let f := hL.aestronglyMeasurable.mk u.toFun
  have hf : Measurable f := hL.aestronglyMeasurable.measurable_mk
  have hae : u.toFun =ᵐ[volume.restrict W] f := hL.aestronglyMeasurable.ae_eq_mk
  have hfe := (foShell_foOsc_congr (1 / 8) hae).2
  have hfo' : foOsc (1 / 8) x l f ≤ ENNReal.ofReal ((P + B) * M) := hfe ▸ hfo
  obtain ⟨hmem, hfinite, hbound⟩ :=
    hForcing x l l le_rfl 1 A one_pos hA f b hf hb (MemLp.ae_eq hae hL)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfo') hsize hlip
  let G' := fun p ↦ (f p - volumeAverage W f) • b p
  have hG : G =ᵐ[volume.restrict W] G' := by
    have hm : volumeAverage W u.toFun = volumeAverage W f :=
      congrArg (_ * ·) (integral_congr_ae hae)
    filter_upwards [hae] with p hp
    change (u.toFun p - volumeAverage W u.toFun) • b p = _
    rw [hp, hm]
  refine ⟨MemLp.ae_eq hG.symm hmem, ?_⟩
  rw [foShell_fracSeminorm_congr (1 / 8) hG,
    ← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ foNegForcing 1 x l G' := by
    unfold foNegForcing
    positivity
  have h1 := (le_add_of_nonneg_left hnonneg).trans hbound
  simp only [foForcing, inv_one, one_mul, sub_self, zpow_zero, mul_one] at h1
  have h2 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_nonneg hP hB.le) hM) hfo'
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hD.le hA)).trans_eq (by ring))

end QuenchedIntermittency.Separation
