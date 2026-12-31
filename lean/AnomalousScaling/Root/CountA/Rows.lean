module

public import AnomalousScaling.Root.CountA.BandError
public import AnomalousScaling.Root.CountA.ShellColumn
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Root.CountA.BandRadius
import AnomalousScaling.Root.CountA.BandShift
import AnomalousScaling.Root.CountA.Transfer
import AnomalousScaling.Root.CountA.ShellDerivatives
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Root.CountA.UpperRow
import AnomalousScaling.Root.Defs.Sigma
import Mathlib.Tactic.Linarith

/-!
# The two row alternatives for heredity

The perturbation and dilution estimates in
`sections/07-root.tex:369–395` with common constants.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_lower_scale_arithmetic {γ i l : ℝ} (hγ : γ ≤ 1 / 4) (hi : i ≤ l)
    {t m : ℝ} (ht : 0 ≤ t) (hm : m ≤ t * (3 : ℝ) ^ ((1 / 128 : ℝ) * (l - i))) :
    (3 : ℝ) ^ ((i - l) + γ * (l - i)) * m ≤ t * (3 : ℝ) ^ (-(l - i) / 8) := by
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg zero_le_three _)).trans ?_
  rw [← mul_left_comm, ← Real.rpow_add three_pos]
  apply mul_le_mul_of_nonneg_left _ ht
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [sub_nonneg.2 hi, mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hi)]

/-- Below the child a parent-bad row transfers to the child except at a
geometrically exceptional distance. In the band a parent-bad row is
far-bad, geometrically exceptional, or has large child canonical error. -/
theorem exists_countA_row_alternatives (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ D Cfar cε γ₀ : ℝ, 0 < D ∧ 1 ≤ Cfar ∧ 0 < cε ∧ cε ≤ 1 ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ → M.gamma ≤ 1 / 256 →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ 1 / 4 → ∀ {h : ℕ}, 8 ≤ h →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
      (h : ℤ) ≤ V₀.scale - V₁.scale → ∀ {c₀ : ℤ}, V₀.scale ≤ c₀ →
      V₁.nbhd (rhoC d + 3) ⊆ V₀.nbhd (rhoC d + 1) →
      (3 : ℝ) ^ (M.gamma * ((V₀.scale : ℝ) - V₁.scale)) ≤ 2 →
      let σ := fun k ↦ (Annealed.sigmaBar M k : ℝ)
      let t := cε * ε₀
      (∀ i ∈ Finset.Icc (V₁.scale + 2) V₀.scale, |σ i / σ V₁.scale - 1| ≤ t) →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      let m := D * countA_shellColumn M.gamma V₀ V₁.scale c₀ ω
      let C₀ := countThreshold ε₀ h T V₀.scale
      let C₁ := countThreshold ε₀ h T V₁.scale
      ∀ z, matVecMul (V₀.rot : Mat d) z ∈ V₀.nbhd (rhoC d) →
        (∀ i ≤ V₁.scale, C₀ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i c₀ →
          C₁ i < pathError M.nu σ T (V₁.rot : Mat d) ω z i V₀.scale ∨
            t * (3 : ℝ) ^ ((1 / 128 : ℝ) * ((V₀.scale - i : ℤ) : ℝ)) < m) ∧
        (∀ i ∈ Finset.Icc (V₁.scale + 2) V₀.scale, C₀ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i c₀ →
          ENNReal.ofReal (ε₀ / (2 * Cfar)) < countA_farError M.nu (σ i) T V₁ z i c₀ ω ∨
          ENNReal.ofReal t < canonicalError M.nu M.gamma σ V₁ V₀.scale .plus (1 / 32) 0 ω ∨
          t * (3 : ℝ) ^ ((1 / 128 : ℝ) * ((i : ℝ) - V₁.scale)) < m) := by
  obtain ⟨Cl, hCl, hlower⟩ := exists_pathError_le_parentThreshold (d := d) hd
  obtain ⟨Cf, Cn, hCf, hCn, hupper⟩ := exists_countA_band_row_le d hd
  obtain ⟨H, hH, hShift⟩ := exists_countA_bandShift_le d
  obtain ⟨_, γ₀, _, hγ₀, hSig⟩ := sigmaBar_root_bounds d hc
  let A := 2 * (Real.sqrt cstar)⁻¹
  let D := 2 * A * (1 + H)
  let C := max (16 * Cl) (76 * Cf * Cn)
  have hcA : 0 < A := by dsimp only [A]; positivity
  have hcD : 0 < D := by dsimp only [D]; positivity
  have hC : 1 ≤ C := (by linarith only [hCl] : 1 ≤ 16 * Cl).trans (le_max_left ..)
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨D, Cf, C⁻¹, γ₀, hcD, hCf, inv_pos.2 hC₀, (inv_le_one₀ hC₀).2 hC, hγ₀, ?_⟩
  intro M hMc hMγ h256 ε₀ hε hε' h hh T hT V₀ V₁ hR hT₀ hT₁ hgap c₀ hc₀ hS hpow σ t hϑ
    ω hω m C₀ C₁ z hz
  have hγ := M.shellPrefix.gamma_pos
  have hγ' : M.gamma ≤ 1 / 4 := h256.trans (by norm_num)
  have hs₀ : V₁.scale ≤ V₀.scale := by omega
  have hspos (k : ℤ) : 0 < σ k := (Annealed.sigmaBar M k).2
  have ht : 0 < t := mul_pos (inv_pos.2 hC₀) hε
  have htq : t ≤ 1 / 4 := (mul_le_of_le_one_left hε.le ((inv_le_one₀ hC₀).2 hC)).trans hε'
  have htC : C * t = ε₀ := by
    change C * (C⁻¹ * ε₀) = ε₀
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul]
  have htL : t ≤ ε₀ / (16 * Cl) :=
    (le_div_iff₀ (by positivity)).2 (by
      rw [mul_comm t]
      exact (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le).trans_eq htC)
  have htU : 76 * Cf * Cn * t ≤ ε₀ :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le).trans_eq htC
  have hcol : 0 ≤ countA_shellColumn M.gamma V₀ V₁.scale c₀ ω := by
    unfold countA_shellColumn
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hσA (k : ℤ) : (σ k)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ A * Real.sqrt M.gamma :=
    (hSig M hMc hMγ k k le_rfl).1
  constructor
  · intro i hi hbad
    by_cases hchild : C₁ i < pathError M.nu σ T (V₁.rot : Mat d) ω z i V₀.scale
    · exact Or.inl hchild
    right
    by_contra hn
    have hni := hi.trans hs₀
    let Q := rotCube (V₀.rot : Mat d) (pathCentre T i z) i
    have hQ := rotCube_isDomain V₀.rot.2 (pathCentre T i z) i
    have hQsub : Q ⊆ V₀.nbhd (rhoC d + 1) := V₀.rotCube_pathCentre_subset hni hz
    have hsize := countA_skewSize_shellBand_le (hspos i) hγ V₀ hni hs₀ hc₀
      hQ.1.measurableSet hQsub ω hω
    let b := countA_shellColumn M.gamma V₀ V₁.scale c₀ ω
    let dec := (3 : ℝ) ^ (((i : ℝ) - V₀.scale) + M.gamma * ((V₀.scale : ℝ) - i))
    have hdec : 0 ≤ dec := Real.rpow_nonneg zero_le_three _
    have hsize' : (skewSize (σ i) i Q (shellBand ω V₀.scale c₀)).toReal ≤ dec * m := by
      have hσp := hspos i
      have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hsize
      have he : (3 : ℝ) ^ ((i : ℝ) - V₀.scale + M.gamma * V₀.scale) =
          dec * (3 : ℝ) ^ (M.gamma * (i : ℝ)) := by
        dsimp only [dec]
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      rw [he] at h
      have hp := mul_le_mul_of_nonneg_right (hσA i)
        (show 0 ≤ 2 * dec * (Real.sqrt M.gamma)⁻¹ * b by positivity)
      have hcancel : A * Real.sqrt M.gamma * (2 * dec * (Real.sqrt M.gamma)⁻¹ * b) =
          dec * (2 * A * b) := by field_simp [Real.sqrt_pos.2 hγ |>.ne']
      rw [hcancel] at hp
      refine h.trans ((le_of_eq (by ring)).trans (hp.trans ?_))
      change dec * (2 * A * b) ≤ dec * (D * b)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith only [hH]))
          hcol) hdec
    have hbound : dec * m ≤ (ε₀ / (16 * Cl)) * (3 : ℝ) ^ (-((V₀.scale - i : ℤ) : ℝ) / 8) := by
      push_cast at hn ⊢
      exact (countA_lower_scale_arithmetic hγ' (by exact_mod_cast hni) ht.le (le_of_not_gt hn)).trans
        (mul_le_mul_of_nonneg_right htL (Real.rpow_nonneg zero_le_three _))
    have hK : shellBand ω V₀.scale c₀ = fun y ↦ coeffField M.nu c₀ ω y - coeffField M.nu V₀.scale ω y := by
      funext y
      rw [coeffField_eq_add_shellBand M.nu ω V₀.scale c₀ y, add_sub_cancel_left]
    rw [hK] at hsize'
    have hgood := hlower M.nu_pos hε hε' hh hT V₀.rot.2 ω σ z hi hgap hT₀ hc₀ (hspos i)
      (hsize'.trans hbound) (by rw [hR]; exact le_of_not_gt hchild)
    exact hbad.not_ge hgood
  · intro i hi hbad
    rw [hR] at hbad
    by_contra hn
    push Not at hn
    obtain ⟨hf, he, hm⟩ := hn
    obtain ⟨hi₁, hi₀⟩ := Finset.mem_Icc.1 hi
    let Q := rotCube (V₁.rot : Mat d) (pathCentre T i z) i
    have hQ := rotCube_isDomain V₁.rot.2 (pathCentre T i z) i
    have hG := rotCube_isDomain V₁.rot.2 V₁.centre (V₁.scale + cG d)
    have hQsub : Q ⊆ V₀.nbhd (rhoC d + 1) := by
      dsimp only [Q]
      rw [← hR]
      exact V₀.rotCube_pathCentre_subset hi₀ hz
    have hGsub : V₁.bigCube ⊆ V₀.nbhd (rhoC d + 1) :=
      (subset_closure.trans V₁.closure_bigCube_subset).trans hS
    have hσA' : (σ V₁.scale)⁻¹ * (3 : ℝ) ^ (M.gamma * (V₀.scale : ℝ)) ≤
        (2 * A) * Real.sqrt M.gamma := by
      have heq : (3 : ℝ) ^ (M.gamma * (V₀.scale : ℝ)) =
          (3 : ℝ) ^ (M.gamma * ((V₀.scale : ℝ) - V₁.scale)) *
            (3 : ℝ) ^ (M.gamma * (V₁.scale : ℝ)) := by
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      calc
        _ = (3 : ℝ) ^ (M.gamma * ((V₀.scale : ℝ) - V₁.scale)) *
            ((σ V₁.scale)⁻¹ * (3 : ℝ) ^ (M.gamma * (V₁.scale : ℝ))) := by rw [heq]; ring
        _ ≤ 2 * (A * Real.sqrt M.gamma) := mul_le_mul hpow (hσA _)
          (mul_nonneg (inv_nonneg.2 (hspos _).le) (Real.rpow_nonneg zero_le_three _)) (by norm_num)
        _ = _ := by ring
    have hQv : 0 < (volume Q).toReal := by rw [volume_toReal_rotCube V₁.rot.2]; positivity
    have hGv : 0 < (volume V₁.bigCube).toReal := by
      unfold Window.bigCube
      rw [volume_toReal_rotCube V₁.rot.2]
      positivity
    have hθm := hShift V₀ hγ (hspos V₁.scale) hσA' (show V₁.scale ≤ i by omega) hi₀ hc₀
      hQ.1.measurableSet hG.1.measurableSet hQv hGv hQsub hGsub ω hω
    have hθ' : (σ V₁.scale)⁻¹ * matrixOperatorNorm
        (volumeAverageMat Q (shellBand ω i c₀) - volumeAverageMat V₁.bigCube (shellBand ω V₁.scale c₀)) ≤ m := by
      refine hθm.trans (mul_le_mul_of_nonneg_right ?_ hcol)
      dsimp only [D]
      linarith only [hcA.le, show H * (2 * A) = 2 * A * H by ring]
    have hB := countA_radius_shellBand_le V₀ V₁ (hγ'.trans (by norm_num)) (hspos V₁.scale)
      (hσA V₁.scale) hs₀ hc₀ hS ω hω
    have hBm : ENNReal.ofReal (2 * A * countA_shellColumn M.gamma V₀ V₁.scale c₀ ω) ≤
        ENNReal.ofReal m := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith only [hH])) hcol)
    have hgood := hupper M.nu_pos ht (htq.trans (by norm_num)) htU σ T V₁ hT₁ (hspos V₁.scale)
      z (l₀ := V₀.scale) hi₁ (hspos i) ω t (hϑ i hi) htq le_rfl (hθ'.trans hm)
      (hB.trans (hBm.trans (ENNReal.ofReal_le_ofReal hm))) he hf
    exact hbad.not_ge (hgood.trans (countThreshold_bounds hε.le hh hT V₀.scale i).1)

end AnomalousScaling.Root
