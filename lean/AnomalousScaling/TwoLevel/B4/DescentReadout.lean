module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.B3.Forcing
import AnomalousScaling.TwoLevel.B4.DescentDefect
import AnomalousScaling.TwoLevel.A1.BandReadout
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBound
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox

/-!
# Window bounds on the descending chain

Use the weighted window oscillations for the lower-band partition
forcing. The higher-band drift contributes one fractional term,
estimated through its drift size, and two centered (L²) terms.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_mono_of_abs_le)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (normalizedL2On_abs)
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_drift_product_L2 {ω : ℤ → ShellField d} {L m j : ℤ} {y : Vec d}
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube y j))) {R : ℝ}
    (hR : 0 ≤ R) (hpoint : ∀ p ∈ cube y j, vecNorm (bandForcing ω m L p) ≤ R) :
    let Q := cube y j
    let G := fun p ↦ f p • bandForcing ω m L p
    MemVectorL2 Q G ∧
      normalizedL2On Q (fun p ↦ vecNorm (G p)) ≤ R * normalizedL2On Q f := by
  intro Q G
  have hscaled := hf.const_mul R
  have hgMeas : AEStronglyMeasurable G (volume.restrict Q) :=
    hf.aestronglyMeasurable.smul (continuous_bandForcing ω m L).aestronglyMeasurable
  have hg : MemVectorL2 Q G := by
    refine hscaled.mono hgMeas ?_
    filter_upwards [ae_restrict_mem (isBox_cube y j).measurableSet] with p hp
    change ‖f p • bandForcing ω m L p‖ ≤ ‖R * f p‖
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hR, mul_comm R]
    exact mul_le_mul_of_nonneg_left
      ((ShellField.norm_vec_le_vecNorm _).trans (hpoint p hp)) (norm_nonneg _)
  refine ⟨hg, ?_⟩
  have h := normalizedL2On_mono_of_abs_le (isBox_cube y j).measurableSet
    (os3_memLp_vecNorm hg).integrable_sq hscaled.norm.integrable_sq (fun p hp ↦ ?_)
  · change normalizedL2On Q (fun p ↦ vecNorm (G p)) ≤ _
    rw [show (fun p ↦ ‖R * f p‖) = fun p ↦ R * |f p| by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hR],
      normalizedL2On_const_mul, abs_of_nonneg hR, normalizedL2On_abs] at h
    exact h
  · change |vecNorm (f p • bandForcing ω m L p)| ≤ |R * f p|
    rw [abs_of_nonneg (vecNorm_nonneg _), chain_vecNorm_smul, abs_mul, abs_of_nonneg hR, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hpoint p hp) (abs_nonneg _)

/-- The three estimates of Step 4 on one descending cube. The constants for
the diffusivity ratio and the fractional window weight are left explicit. -/
theorem exists_twoRem_descending_defect_le (d : ℕ) [NeZero d] {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 8)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : ℤ → ShellField d) (c L m : ℤ) (x z y : Vec d) (j : ℤ)
      (_hz : cube z L ⊆ cube x m) (_hq : cube y j ⊆ cube z L)
      (ξ t : Vec d) (u : H1Function (cube x m)) (v : H1Function (cube z L))
      (ψ : Vec d → ℝ), MemLp ψ 2 (volume.restrict (cube z L)) →
      ∀ (γ ν σ σL b A R : ℝ), 0 < σ → 0 ≤ b → 0 ≤ A → 0 ≤ R →
      (∀ k ∈ Finset.Ioc c L, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c L, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      (∀ p ∈ cube y j, vecNorm (bandForcing ω m L p) ≤ R) →
      let w := fun p ↦ u.toFun p - v.toFun p
      let f := fun p ↦ u.toFun p - vecDot ξ p
      let g := fun p ↦ f p - (v.toFun p - vecDot (ξ + t) p) - ψ p
      let drift := fun p ↦ (u.toFun p - volumeAverage (cube z L) u.toFun) • bandForcing ω m L p
      ∀ (Ye Yf Ybox Ydrift : ℝ≥0∞),
      ENNReal.ofReal (foEnergy σ ν (cube y j) (fun p ↦ u.grad p - v.grad p)) ≤ Ye →
      (∀ k ∈ Finset.Ioc c L, (∑' l : {l : ℤ // l ≤ min k j},
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
          averagedOscillation z L l w (cube y j) ^ 2)) ≤ Yf ^ 2) →
      (∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z L l w (cube y j)) ≤ Yf) →
      (∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z L l g (cube y j)) ≤ Ybox) →
      ENNReal.ofReal (foForcing σ s y j drift) ≤ Ydrift →
      let S (k : ℤ) := cube y j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c L, shellSize γ k (S k) (ω k)
      let E (r : ℝ) := ENNReal.ofReal (homogErrorS r 1 y j (coeffField ν c ω) σ)
      ENNReal.ofReal (twoRemDThree s ν σ σL ω c L m z ξ t u v ψ y j) ≤
        E (1 / 16) * Ye + E (s / 8) * (1 + E (s / 8)) * Ydrift +
          ENNReal.ofReal (C * b) * X * (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yf + Ybox) +
          ENNReal.ofReal (σ⁻¹ * R * (3 : ℝ) ^ j) *
            (ENNReal.ofReal (cubeOscillation (cube y j) j f) +
              ENNReal.ofReal |1 - σ / σL| *
                ENNReal.ofReal (cubeOscillation (cube y j) j (fun p ↦ vecDot ξ p))) := by
  obtain ⟨Cf, hCf, Hf⟩ := exists_freshBand_window_frac d ⟨hs.1, hs.2.trans (by norm_num)⟩
  obtain ⟨Cb, hCb, Hb⟩ := exists_freshBand_window_L2 d
  let C := max 1 (max Cf Cb)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro ω c L m x z y j hz hq ξ t u v ψ hψ γ ν σ σL b A R hσ hb hA hR hr ha hpt
    w f g drift Ye Yf Ybox Ydrift he hlo hhi hbox hdrift S X E
  let Q := cube y j
  let μ := volume.restrict (cube z L)
  let a := 1 - σ / σL
  let ell := fun p ↦ vecDot ξ p
  let P := partitionForcingBand ω c L z L w
  let B := partitionForcingBand ω c L z L g
  let F := fun p ↦ (f p - volumeAverage Q f) • bandForcing ω m L p
  let H := fun p ↦ (ell p - volumeAverage Q ell) • bandForcing ω m L p
  have hU : MemLp u.toFun 2 μ := u.memL2.mono_measure (Measure.restrict_mono hz le_rfl)
  have hw : MemLp w 2 μ := hU.sub v.memL2
  have hℓ (η : Vec d) : MemLp (fun p ↦ vecDot η p) 2 μ := by
    have H := (twoRemAffine z L η).memL2
    rwa [twoRemAffine_toFun] at H
  have hf : MemLp f 2 μ := hU.sub (hℓ ξ)
  have hg : MemLp g 2 μ := (hf.sub (v.memL2.sub (hℓ (ξ + t)))).sub hψ
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Vec d))) hq le_rfl
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top y j).ne
  have hcent (φ : Vec d → ℝ) (hφ : MemLp φ 2 μ) :
      MemLp (fun p ↦ φ p - volumeAverage Q φ) 2 (volume.restrict Q) :=
    (hφ.mono_measure hμ).sub (memLp_const _)
  obtain ⟨hF, hFn⟩ := twoRem_drift_product_L2 (hcent f hf) hR hpt
  obtain ⟨hH, hHn⟩ := twoRem_drift_product_L2 (hcent ell (hℓ ξ)) hR hpt
  have hsub := (cube_isDomain y j).1
  let uQ := u.restrict hsub (hq.trans hz)
  have hD : IsFracField s Q drift :=
    isFracField_drift hs.2 hs.1.le ω L m y j uQ (volumeAverage (cube z L) u.toFun)
  obtain ⟨hP, _⟩ := Hb ω c L z Q j (isBox_cube y j) hq w hw γ σ b hσ hb hr Yf hhi
  obtain ⟨hB, hBn⟩ := Hb ω c L z Q j (isBox_cube y j) hq g hg γ σ b hσ hb hr Ybox hbox
  have hC₁ : Cf ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : Cb ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let uσ := ENNReal.ofReal σ⁻¹
  let vσ := uσ * ENNReal.ofReal ((3 : ℝ) ^ (s * (j : ℝ)))
  let V := ENNReal.ofReal (C * b) * X
  have hB' : uσ * ENNReal.ofReal (normalizedL2On Q (fun p ↦ vecNorm (B p))) ≤ V * Ybox :=
    hBn.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂ hb))
      le_rfl) le_rfl)
  have hFP : vσ * fracSeminorm s Q P ≤ V * ENNReal.ofReal A * Yf := by
    have h := Hf ω c L z Q j (isBox_cube y j) hq w hw γ σ b A hσ hb hA hr ha Yf hlo hhi
    change vσ * fracSeminorm s Q P ≤ ENNReal.ofReal (Cf * b * A) * X * Yf at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hCf.le hb)]
    calc
      _ = ENNReal.ofReal (Cf * b) * X * ENNReal.ofReal A * Yf := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁ hb)) le_rfl) le_rfl) le_rfl
  have hD' : vσ * fracSeminorm s Q drift ≤ Ydrift := by
    unfold foForcing at hdrift
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hD.2, ← mul_assoc] at hdrift
    exact hdrift
  let R' := ENNReal.ofReal (σ⁻¹ * R * (3 : ℝ) ^ j)
  have hnorm (φ : Vec d → ℝ) {k : ℝ}
      (hk : k ≤ R * normalizedL2On Q (fun p ↦ φ p - volumeAverage Q φ)) :
      uσ * ENNReal.ofReal k ≤ R' * ENNReal.ofReal (cubeOscillation Q j φ) := by
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hk)).trans_eq ?_
    unfold uσ R' cubeOscillation
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc (σ⁻¹ * R), ← mul_assoc ((3 : ℝ) ^ j),
      ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_mul, mul_assoc]
  have hsplit := twoRem_descending_split (ν := ν) hs.1 hσ y j (coeffField ν c ω)
    (fun p ↦ u.grad p - v.grad p) a hP hD.1 hB hF hH
  let L2 (J : Vec d → Vec d) := ENNReal.ofReal (normalizedL2On Q fun p ↦ vecNorm (J p))
  change ENNReal.ofReal (twoRemDThree s ν σ σL ω c L m z ξ t u v ψ y j) ≤
    E (1 / 16) * ENNReal.ofReal (foEnergy σ ν Q (fun p ↦ u.grad p - v.grad p)) +
      E (s / 8) * (1 + E (s / 8)) * (vσ * (fracSeminorm s Q P + fracSeminorm s Q drift)) +
      uσ * (L2 B + L2 F + ENNReal.ofReal |a| * L2 H) at hsplit
  refine hsplit.trans ?_
  rw [mul_add vσ, mul_add uσ, mul_add uσ, mul_left_comm uσ (ENNReal.ofReal |a|)]
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl he) (mul_le_mul' le_rfl (add_le_add hFP hD')))
    (add_le_add (add_le_add hB' (hnorm f hFn)) (mul_le_mul' le_rfl (hnorm ell hHn)))).trans_eq ?_
  change _ = E (1 / 16) * Ye + E (s / 8) * (1 + E (s / 8)) * Ydrift +
    V * (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yf + Ybox) +
    R' * (ENNReal.ofReal (cubeOscillation Q j f) + ENNReal.ofReal |a| *
      ENNReal.ofReal (cubeOscillation Q j ell))
  rw [mul_assoc (ENNReal.ofReal A) (E (s / 8)),
    mul_add (E (s / 8) * (1 + E (s / 8))), mul_add V, mul_add R']
  ac_rfl

end AnomalousScaling.TwoLevel
