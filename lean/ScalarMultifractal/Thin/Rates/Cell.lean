module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import IntermittentField.Frozen.Defs.cubeMatrix
public import ScalarMultifractal.Increments.Variation
public import ScalarMultifractal.Thin.Block.Main
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Exponents.Second.Det
import IntermittentField.Exponents.Second.Sol
import ScalarMultifractal.Thin.Rates.Gradient
import ScalarMultifractal.Thin.Rates.Increments

/-! # Balanced cells at positive viscosity (Lemma 9.16 and Theorem 3.14, Step 3)

Source: `sections/09-thin.tex:201-213` and the use of the lemma in Step 3 of the proof of Theorem 3.14. Let the cell
`I = x + □_l` pass the tests and be balanced for the solutions with the slopes `S₀`, and let
`Y = (σ̄_0 / σ̄_{l+2}) y_I`. Then `∑_a |𝔹_I S₀_a|² ≥ c Y`, and for one of the slopes the mean of `|u(y) - u(y')|^{2q}` over
`W_I` is at least `c (ℓ(W_I)² Y)^q`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block
open ScalarMultifractal.Increments
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The solution `u^ν_0[ξ]` on `□_0` at the viscosity of `M`. -/
@[expose] noncomputable def viscousSol [NeZero d] (M : ABKModel d) (ξ : Vec d) (ω : ℤ → ShellField d) : Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0

/-- `∑_a |𝔹_Q S₀_a|²` at the viscosity of `M`. -/
@[expose] noncomputable def gradSq [NeZero d] {ι : Type} [Fintype ι] (M : ABKModel d) (S₀ : ι → Vec d) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : ℝ :=
  slopeSq fun a ↦ matVecMul (cubeMatrix M.nu_pos 0 0 Q ω) (S₀ a)

theorem pairMean_congr {u v : Vec d → ℝ} {Q : Set (Vec d)} (h : u =ᵐ[volume.restrict Q] v) (p : ℝ) :
    pairMean u p Q = pairMean v p Q := by
  unfold pairMean
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y' hy'
  rw [hy, hy']

/-- `|S|² ≤ 4 |G|²` if the members of `G` are within `η |S|` of those of `S`. -/
private theorem slopeSq_le_four {ι : Type} [Fintype ι] {S G : ι → Vec d} {η : ℝ} (hη : 0 ≤ η)
    (hη1 : 2 * ((Fintype.card ι : ℝ) + 1) * η ≤ 1)
    (h : ∀ a, vecNorm (G a - S a) ≤ η * Real.sqrt (slopeSq S)) : 4⁻¹ * slopeSq S ≤ slopeSq G := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hS := slopeSq_nonneg S
  have h1 (a : ι) : vecNormSq (S a) ≤ 2 * vecNormSq (G a) + 2 * (η ^ 2 * slopeSq S) := by
    have h2 := vecNormSq_add_le (G a) (S a - G a)
    rw [add_sub_cancel] at h2
    have h3 : vecNormSq (S a - G a) = vecNormSq (G a - S a) := by
      simp only [vecNormSq, vecDot, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h4 := pow_le_pow_left₀ (vecNorm_nonneg _) (h a) 2
    rw [vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt hS] at h4
    linarith only [h2, h3, h4]
  have h2 : slopeSq S ≤ 2 * slopeSq G + n * (2 * (η ^ 2 * slopeSq S)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h1 a
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have h3 : n * η ^ 2 ≤ 4⁻¹ := by
    have h4 : (2 * (n + 1) * η) * (2 * (n + 1) * η) ≤ 1 * 1 := mul_le_mul hη1 hη1 (by positivity) zero_le_one
    have h5 : n * η ^ 2 ≤ (n + 1) ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hn0]) (sq_nonneg _)
    linarith only [h4, h5]
  have h4 := mul_le_mul_of_nonneg_right h3 hS
  linarith only [h2, h4]

/-- One of the members of a family carries a fixed part of its norm. -/
private theorem exists_component_ge {ι : Type} [Fintype ι] {S : ι → Vec d} (hS : 0 < slopeSq S) :
    ∃ a, slopeSq S ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 * vecNormSq (S a) := by
  by_contra! h
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h1 : (n + 1) ^ 2 * slopeSq S ≤ n * slopeSq S := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (h a).le
    rwa [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith only [h1, hS, hn0, mul_nonneg hn0 hS.le, mul_nonneg (mul_nonneg hn0 hn0) hS.le]

/-- The energies of a family which agrees with the solutions on `□_0`. -/
private theorem energyOn_eq_cellEnergy [NeZero d] {ι : Type} [Fintype ι] (M : ABKModel d) (S₀ : ι → Vec d)
    (ω : ℤ → ShellField d) {T : Set (Vec d)} (hT : T ⊆ cube 0 0) {g : ι → Vec d → Vec d}
    (hg : ∀ a, g a =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (S₀ a) 0) :
    energyOn M.nu T g = sigmaBar M 0 * cellEnergy M S₀ T ω :=
  (Finset.sum_congr rfl fun a _ ↦ congrArg ((volume T).toReal⁻¹ * ·) (integral_congr_ae
    ((ae_restrict_of_ae_restrict_of_subset hT (hg a)).mono fun z hz ↦ by simp only [hz]))).trans
      (energyOn_solutionGrad M 0 0 hT ω S₀)

/-- The closest affine functions for a family. -/
private theorem exists_affineMinimizers {ι : Type} {U : Set (Vec d)} (w : ι → H1Function U) (x : Vec d) (r : ℤ)
    (h : cube x r ⊆ U) :
    ∃ (c : ι → ℝ) (ζ : ι → Vec d), ∀ a, IsAffineMinimizer (cube x r) (w a).toFun (c a) (ζ a) := by
  choose c hc using fun a ↦ TwoLevel.affineMinimizer_toLp (cube_isDomain x r)
    ((w a).restrict (cube_isDomain x r).1 h).memL2
  exact ⟨c, _, hc⟩

/-- **Lemma 9.16 for the solutions on `□_0`.** -/
theorem exists_cell_lower (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q : ℝ} (hq : 0 < q) (hq1 : 2 * q ≤ 1) :
    ∃ c Cexc : ℝ, 0 < c ∧ 0 < Cexc ∧ ∀ K : ℝ, 1 ≤ K → ∃ (b₂ : ℕ) (t₂ γ₇ : ℝ), t₂ ∈ Set.Ioc 0 1 ∧ 0 < γ₇ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₇ →
    ∀ (b : ℕ) (t : ℝ), b₂ ≤ b → t ∈ Set.Ioc 0 t₂ → Cexc * b * t ≤ 1 →
    ∀ (S₀ : ι → Vec d) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d), PassesTests γ M b t x l ω →
      Balanced M S₀ K b x l ω →
      c * (sigmaBar M 0 / sigmaBar M (l + 2) * cellEnergy M S₀ (cube x l) ω) ≤ gradSq M S₀ (cube x l) ω ∧
      ∃ a, ENNReal.ofReal (c * (((3 : ℝ) ^ (l + 2)) ^ (2 * q) *
          (sigmaBar M 0 / sigmaBar M (l + 2) * cellEnergy M S₀ (cube x l) ω) ^ q)) ≤
        pairMean (viscousSol M (S₀ a) ω) (2 * q) (cube x (l + 2)) := by
  obtain ⟨Cexc, hCexc, H⟩ := exists_mean_gradient d hd cstar hc
  obtain ⟨cJ, ηJ, hcJ, hηJ, HJ⟩ := exists_pairMean_ge d (p := 2 * q) (by positivity) hq1
  have hcP := cP_pos d
  set n : ℝ := (Fintype.card ι : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  set η : ℝ := min (1 / (2 * n)) (ηJ / n) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 2 * n * η ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
    field_simp
  have hη2 : η * n ≤ ηJ := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le).trans_eq ?_
    field_simp
  refine ⟨min (cP d / 4) (cJ * (cP d / n ^ 2) ^ q), Cexc, lt_min (by positivity) (by positivity), hCexc, fun K hK ↦ ?_⟩
  obtain ⟨b₂, t₂, γ₇, -, ht₂, hγ₇, H⟩ := H K η hK hη0
  refine ⟨b₂, t₂, γ₇, ht₂, hγ₇.1, fun γ M hM hγ b t hb ht hbt S₀ x l ω hT hbal ↦ ?_⟩
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hVo := (cube_isDomain x (l + 2 + b)).1
  have hxV : cube x l ⊆ cube x (l + 2 + b) := TwoLevel.chainA_cube_subset x (by lia)
  have hWV : cube x (l + 2) ⊆ cube x (l + 2 + b) := TwoLevel.chainA_cube_subset x (by lia)
  choose u hu hfun hgr using fun a ↦ extwo_solution (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (S₀ a)
  let w (a : ι) : H1Function (cube x (l + 2 + b)) := (u a).restrict hVo hT.1
  have key {T : Set (Vec d)} (hTD : T ⊆ cube 0 0) :
      energyOn M.nu T (fun a ↦ (w a).grad) = sigmaBar M 0 * cellEnergy M S₀ T ω :=
    energyOn_eq_cellEnergy M S₀ ω hTD hgr
  obtain ⟨c, ζ, hcζ⟩ := exists_affineMinimizers w x (l + 2) hWV
  obtain ⟨h1, h2, h3⟩ := H γ M hM hγ b t hb ht hbt x l ω hT ι w
    (fun a ↦ isDivFormWeakSolutionOn_restrict hVo hT.1 (hu a)) c ζ hcζ (by
      rw [key hT.1, key (hxV.trans hT.1), mul_left_comm]
      exact mul_le_mul_of_nonneg_left hbal.2 hσ0.le)
  rw [key (hxV.trans hT.1)] at h3
  set Y : ℝ := sigmaBar M 0 / sigmaBar M (l + 2) * cellEnergy M S₀ (cube x l) ω with hY
  have hY0 : 0 < Y := mul_pos (div_pos hσ0 hσ) hbal.1
  have h4 : cP d * Y ≤ slopeSq ζ := by
    rw [hY, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hσ]
    linarith only [h3]
  have hS0 : 0 < slopeSq ζ := (mul_pos hcP hY0).trans_le h4
  refine ⟨?_, ?_⟩
  · have h5 : gradSq M S₀ (cube x l) ω = slopeSq fun a ↦ volumeAverageVec (cube x l) (w a).grad := by
      unfold gradSq
      congr 1
      funext a
      exact extwo_cubeMatrix_eq_volumeAverage M 0 0 ω (S₀ a) (hxV.trans hT.1)
        (ae_restrict_of_ae_restrict_of_subset (hxV.trans hT.1) (hgr a))
    rw [h5]
    refine le_trans ?_ (slopeSq_le_four hη0.le hη1 h1)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hY0.le).trans ?_
    linarith only [h4]
  · obtain ⟨a, ha⟩ := exists_component_ge hS0
    rw [← hn] at ha
    refine ⟨a, ?_⟩
    have h5 : Real.sqrt (slopeSq ζ) ≤ n * vecNorm (ζ a) := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg hn0.le (vecNorm_nonneg _), ?_⟩
      rwa [mul_pow, vecNorm_sq_eq_vecNormSq]
    have h6 := HJ x (l + 2) (w a).toFun
      ((w a).memL2.mono_measure (Measure.restrict_mono hWV le_rfl)) (c a) (ζ a) (hcζ a)
      ((h2 a).trans ((mul_le_mul_of_nonneg_left h5 hη0.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hη2 (vecNorm_nonneg _))))
    have h7 : pairMean (w a).toFun (2 * q) (cube x (l + 2)) =
        pairMean (viscousSol M (S₀ a) ω) (2 * q) (cube x (l + 2)) :=
      pairMean_congr (ae_restrict_of_ae_restrict_of_subset (hWV.trans hT.1) (hfun a)) _
    rw [← h7]
    refine (ENNReal.ofReal_le_ofReal ?_).trans h6
    have h8 : cP d / n ^ 2 * Y ≤ vecNorm (ζ a) ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [h4, ha]
    have h9 : (cP d / n ^ 2) ^ q * Y ^ q ≤ vecNorm (ζ a) ^ (2 * q) := by
      rw [← Real.mul_rpow (by positivity) hY0.le, Real.rpow_mul (vecNorm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) h8 hq.le
    rw [Real.mul_rpow (by positivity) (vecNorm_nonneg _)]
    have h10 : 0 ≤ ((3 : ℝ) ^ (l + 2)) ^ (2 * q) := by positivity
    calc _ ≤ cJ * (cP d / n ^ 2) ^ q * (((3 : ℝ) ^ (l + 2)) ^ (2 * q) * Y ^ q) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = cJ * (((3 : ℝ) ^ (l + 2)) ^ (2 * q) * ((cP d / n ^ 2) ^ q * Y ^ q)) := by ring
      _ ≤ _ := by gcongr

end ScalarMultifractal.Thin.Rates
