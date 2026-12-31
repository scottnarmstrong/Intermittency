module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import QuenchedIntermittency.Ext.Upd.Annulus.Band
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Weighted.TransferB.Fields

/-! # The subcube response at the upper cutoff

In `sections/10-bounded.tex:46–59`, first center the shell band on the test cube and use AZ's
perturbation estimate. Then restore the mean and change the comparator.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.LocalStability AnomalousScaling.Weighted

namespace QuenchedIntermittency

private theorem gamma_log_sq_le_sqrt {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    γ * |Real.log γ| ^ 2 ≤ 16 * Real.sqrt γ := by
  have h := (Real.abs_log_mul_self_rpow_lt γ (1 / 4) hγ hγ₁ (by norm_num)).le
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le _)] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hγ.le _)) h 2
  rw [mul_pow, ← Real.rpow_mul_natCast hγ.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hsq
  calc
    _ = (|Real.log γ| ^ 2 * Real.sqrt γ) * Real.sqrt γ := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hγ.le, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsq.trans_eq (by norm_num)) (Real.sqrt_nonneg γ)

/-- Subcube response bound retaining the exact mean and comparator change. -/
theorem band_response_with_mean {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ D g : ℝ, 1 ≤ D ∧ 0 < g ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g → M.gamma ≤ 1 / 4 →
        ∀ {k m : ℤ}, k ≤ m → ∀ z : Fin d → ℤ, ∀ {M₀ : ℝ}, 0 ≤ M₀ →
          ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            (∀ l : ℤ, shellSize M.gamma l Set.univ (ω l) ≤ ENNReal.ofReal M₀) →
            let E := homogErrorS (1 / 32) 1 (latticePt k z) k
              (coeffField M.nu k ω).toFun (sigmaBar M k)
            let B := D * M₀ * Real.sqrt M.gamma
            let P := D * (1 + E + B) ^ 2 * (E + B)
            let r := ((m - k : ℤ) : ℝ)
            let δ := |sigmaBar M m / sigmaBar M k - 1| + (sigmaBar M k)⁻¹ *
              matrixOperatorNorm (volumeAverageMat (cube (latticePt k z) k) (shellBand ω k m))
            Real.sqrt (coarseJ (cube (latticePt k z) k) (coeffField M.nu m ω).toFun (sigmaBar M m)) ≤
              2 * (P + min δ (D * (1 + M₀) * (r + 1) * Real.sqrt M.gamma *
                (3 : ℝ) ^ (M.gamma * r)) * (1 + P)) := by
  obtain ⟨Cσ, g, hCσ, hg, hcomp⟩ := sigmaBar_root_bounds d hc
  obtain ⟨C₀, hC₀, hpert⟩ := exists_homogErrorS_add_smooth_skew_le d hd
  let J := 2 * (Real.sqrt cstar)⁻¹
  let D := max 1 (max (32 * C₀) (max (2 * J) (J + 17 * Cσ)))
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDJ : 2 * J ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDC : J + 17 * Cσ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDP : 32 * C₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨D, g, hD, hg, ?_⟩
  intro M hM hMg hγ₁ k m hkm z M₀ hM₀ ω hω hbound E B P r δ
  let γ := M.gamma
  have hγ : 0 < γ := M.shellPrefix.gamma_pos
  have hγle : γ ≤ 1 := hγ₁.trans (by norm_num)
  let x := latticePt k z
  let U := cube x k
  let a := (coeffField M.nu k ω).toFun
  let a' := (coeffField M.nu m ω).toFun
  let σ := sigmaBar M k
  let σ' := sigmaBar M m
  let K := shellBand ω k m
  let H := volumeAverageMat U K
  let b : CoeffField d := fun y ↦ a y + (K y - H)
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hσ : 0 < σ := (Annealed.sigmaBar M k).2
  have hσ' : 0 < σ' := (Annealed.sigmaBar M m).2
  have huv := (compare_cube_domain x k).1
  have ha := coeffField_isUniformlyElliptic M.nu_pos k ω huv.isBoundedDomain.isBounded
  have hband (y : Vec d) : a' y = a y + K y := coeffField_eq_add_shellBand M.nu ω k m y
  have hK : IsSkewW2Infty U K := by
    have he : K = fun y ↦ a' y - a y := funext fun y ↦ by rw [hband]; abel
    rw [he]
    exact rootNear_isSkewW2Infty M.nu m k ω huv.convex huv.isBoundedDomain.isBounded
  have hH : matTranspose H = -H := matTranspose_volumeAverageMat_of_skew huv.isOpen.measurableSet hK.1
  have hb (y : Vec d) : b y = a' y - H := by
    dsimp only [b]
    rw [hband]
    abel
  have hbar : IsUniformlyElliptic U b := by
    have he : H = rootCutoffShift M.nu 1 x k m ω := by
      rw [rootCutoffShift, ite_eq_left hkm, compare_rotCube_one]
      change volumeAverageMat U K = volumeAverageMat U (fun y ↦ a' y - a y)
      have he : K = fun y ↦ a' y - a y := funext fun y ↦ by rw [hband]; abel
      rw [he]
    rw [show b = fun y ↦ a' y - H from funext hb, he]
    simpa only [compare_rotCube_one] using rootAdjusted_elliptic M.nu_pos h₁ x k m ω
  let V : Window d := ⟨⟨1, h₁⟩, x, k, fun i ↦ 9 * z i, by
    funext i
    have he : (3 : ℝ) ^ (k - 2) * 9 = (3 : ℝ) ^ k := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    simp only [x, latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, ← mul_assoc, he]⟩
  have hU : U ⊆ V.nbhd (rhoC d + 1) := by
    intro y hy
    refine ⟨y, ?_, ?_⟩
    · change y ∈ rotCube 1 x k
      rwa [compare_rotCube_one]
    · have hdim : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_neZero d
      change vecNorm (y - y) < _
      rw [sub_self]
      simp only [vecNorm, WithLp.toLp_zero, norm_zero]
      dsimp only [V]
      unfold rhoC rho2
      positivity
  obtain ⟨hσk, hcomp₁, -, hcomp₂⟩ := hcomp M hM hMg k m hkm
  have hsize : (skewSize σ k U K).toReal ≤ B := by
    have hphys := band_skewSize_le V (show V.scale ≤ m from hkm)
      hσ hγ hγ₁ hM₀ huv.isOpen.measurableSet hU ω hω hbound
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hphys
    refine h.trans ?_
    change 2 * σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) * M₀ ≤ D * M₀ * Real.sqrt γ
    calc
      _ = 2 * (σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ))) * M₀ := by ring
      _ ≤ 2 * (J * Real.sqrt γ) * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσk (by norm_num)) hM₀
      _ = (2 * J) * M₀ * Real.sqrt γ := by ring
      _ ≤ _ := by gcongr
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x k a σ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hbRot : IsUniformlyElliptic (rotCube (1 : Mat d) x k) b := by
    rw [compare_rotCube_one]
    exact hbar
  have hcentral : Real.sqrt (coarseJ U b σ) ≤ P := by
    have hJ' := coarseJ_le_homogErrorS_sq h₁ hbRot
      (by norm_num : (0 : ℝ) < 1 / 32) hσ
    rw [compare_rotCube_one] at hJ'
    have hP' := hpert x k (1 / 32) σ (by norm_num) le_rfl hσ a K ha hK hbar
    have hxE := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x k b σ
    refine ((Real.sqrt_le_sqrt hJ').trans_eq (Real.sqrt_sq hxE)).trans (hP'.trans ?_)
    dsimp only [P]
    have hsize₀ : 0 ≤ (skewSize σ k U K).toReal := ENNReal.toReal_nonneg
    have hC : C₀ * (1 / 32 : ℝ)⁻¹ ≤ D := by norm_num; linarith only [hDP]
    let v := (skewSize σ k U K).toReal
    change C₀ * (1 / 32 : ℝ)⁻¹ * (1 + E + v)^2 * (E + v) ≤
      D * (1 + E + B)^2 * (E + B)
    have hlin : 1 + E + v ≤ 1 + E + B := add_le_add_right hsize _
    exact mul_le_mul
      (mul_le_mul hC (pow_le_pow_left₀ (by linarith only [hE, hsize₀]) hlin 2) (sq_nonneg _) hD₀)
      (add_le_add_right hsize E) (add_nonneg hE hsize₀) (mul_nonneg hD₀ (sq_nonneg _))
  have hr : 0 ≤ r := by dsimp only [r]; exact_mod_cast sub_nonneg.2 hkm
  have h3 : 0 < (3 : ℝ) ^ (γ * r) := Real.rpow_pos_of_pos (by norm_num) _
  have hHbound : σ⁻¹ * matrixOperatorNorm H ≤ J * Real.sqrt γ * (r * (3 : ℝ) ^ (γ * r) * M₀) := by
    refine (mul_le_mul_of_nonneg_left (band_average_le hkm hγ.le hM₀ x ω hbound)
      (inv_nonneg.2 hσ.le)).trans ?_
    have he : (3 : ℝ) ^ (γ * (m : ℝ)) = (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ (γ * r) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      dsimp only [r]
      push_cast
      ring
    rw [he]
    calc
      _ = (σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ))) * (r * (3 : ℝ) ^ (γ * r) * M₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hσk (by positivity)
  have htheta : |σ' / σ - 1| ≤ 17 * Cσ * (r + 1) * Real.sqrt γ * (3 : ℝ) ^ (γ * r) := by
    refine (le_add_of_nonneg_right (abs_nonneg (σ / σ' - 1))).trans (hcomp₂.trans ?_)
    have he : ((m : ℝ) - (k : ℝ)) = r := by simp only [r, Int.cast_sub]
    have hγsq : γ ≤ Real.sqrt γ :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hγ.le, hγle])
    have hlog := gamma_log_sq_le_sqrt hγ hγle
    rw [he]
    have h' : γ * (r + |Real.log γ| ^ 2) ≤ 17 * (r + 1) * Real.sqrt γ := by
      have hsum := add_le_add (mul_le_mul_of_nonneg_right hγsq hr) hlog
      nlinarith only [hsum, mul_nonneg hr (Real.sqrt_nonneg γ), Real.sqrt_nonneg γ]
    calc
      _ = Cσ * (γ * (r + |Real.log γ| ^ 2)) * (3 : ℝ) ^ (γ * r) := by ring
      _ ≤ Cσ * (17 * (r + 1) * Real.sqrt γ) * (3 : ℝ) ^ (γ * r) := by gcongr
      _ = _ := by ring
  have hδ : |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H ≤
      D * (1 + M₀) * (r + 1) * Real.sqrt γ * (3 : ℝ) ^ (γ * r) := by
    refine (add_le_add htheta hHbound).trans ?_
    have hJM : J * M₀ ≤ J * (1 + M₀) := by gcongr; linarith
    have hCr : (17 * Cσ) ≤ (17 * Cσ) * (1 + M₀) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hcoef : 17 * Cσ + J * M₀ ≤ D * (1 + M₀) := by
      calc
        _ ≤ 17 * Cσ * (1 + M₀) + J * (1 + M₀) := add_le_add hCr hJM
        _ = (J + 17 * Cσ) * (1 + M₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDC (by positivity)
    have hH' : J * Real.sqrt γ * (r * (3 : ℝ) ^ (γ * r) * M₀) ≤
        J * M₀ * (r + 1) * Real.sqrt γ * (3 : ℝ) ^ (γ * r) := by
      calc
        _ = J * M₀ * r * Real.sqrt γ * (3 : ℝ) ^ (γ * r) := by ring
        _ ≤ _ := by gcongr; linarith
    refine (add_le_add_right hH' _).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    gcongr
  have hratio : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
    change σ ≤ 2 * σ' at hcomp₁
    apply (div_le_iff₀ (Real.sqrt_pos.2 hσ')).2
    exact (Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hσ'.le]; linarith only [hcomp₁, hσ'.le]⟩)
  have hroot : Real.sqrt (1 + coarseJ U b σ) ≤ 1 + P := by
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcentral 2
    rw [Real.sq_sqrt (coarseJ_nonneg U b σ)] at hsq
    nlinarith only [hsq, hP]
  have hfinish := coarseJ_sqrt_add_constant_skew h₁ hbRot hH hσ hσ'
  rw [compare_rotCube_one, show (fun y ↦ b y + H) = a' from funext fun y ↦ by rw [hb, sub_add_cancel]] at hfinish
  refine hfinish.trans ?_
  apply mul_le_mul hratio _ _ (by norm_num)
  · have hδ₀ : 0 ≤ δ := add_nonneg (abs_nonneg _)
      (mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _))
    exact add_le_add hcentral (mul_le_mul (le_min le_rfl hδ) hroot (Real.sqrt_nonneg _)
      (le_min hδ₀ (hδ₀.trans hδ)))
  · exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg
      (add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _)))
      (Real.sqrt_nonneg _))

/-- Deterministic subcube response bound with the mean, comparator change and
centered perturbation evaluated at their respective scales. -/
theorem band_response {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ D g : ℝ, 1 ≤ D ∧ 0 < g ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g → M.gamma ≤ 1 / 4 →
        ∀ {k m : ℤ}, k ≤ m → ∀ z : Fin d → ℤ, ∀ {M₀ : ℝ}, 0 ≤ M₀ →
          ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            (∀ l : ℤ, shellSize M.gamma l Set.univ (ω l) ≤ ENNReal.ofReal M₀) →
            let E := homogErrorS (1 / 32) 1 (latticePt k z) k
              (coeffField M.nu k ω).toFun (sigmaBar M k)
            let B := D * M₀ * Real.sqrt M.gamma
            let P := D * (1 + E + B) ^ 2 * (E + B)
            let r := ((m - k : ℤ) : ℝ)
            Real.sqrt (coarseJ (cube (latticePt k z) k) (coeffField M.nu m ω).toFun (sigmaBar M m)) ≤
              2 * (P + D * (1 + M₀) * (r + 1) * Real.sqrt M.gamma *
                (3 : ℝ) ^ (M.gamma * r) * (1 + P)) := by
  obtain ⟨D, g, hD, hg, hresponse⟩ := band_response_with_mean hd hc
  refine ⟨D, g, hD, hg, ?_⟩
  intro M hM hMg hγ k m hkm z M₀ hM₀ ω hω hbound E B P r
  have hP : 0 ≤ P := by
    have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) _ _ _ _ _
    dsimp only [P, B]
    positivity
  refine (hresponse M hM hMg hγ hkm z hM₀ ω hω hbound).trans ?_
  gcongr
  exact min_le_right _ _

end QuenchedIntermittency
