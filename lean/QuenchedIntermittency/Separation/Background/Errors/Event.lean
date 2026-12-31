module

public import QuenchedIntermittency.Separation.Background.Errors.Good
public import QuenchedIntermittency.Separation.Background.Errors.Elliptic
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Summation
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Root.Defs.Sigma

/-!
# The deterministic part of Lemma 10.1, part 1 (`l.sep.background`)

`sections/08-separation.tex:8-20`.  If the variables `Y_i` of the paper satisfy `Y_i ≤ T/w_i`,
`w_i = 3^{-s(n-i)_+/2}`, for all `i ≤ m + D_*`, then (e.sep.background) holds with a constant `B`
depending only on `d`, `c*`, `T`:
`ℰ_{1/64}(□_r; ã, σ̄_r) ≤ B √γ` for `n ≤ r ≤ m`, `M_k(□_k) ≤ B` for `n ≤ k ≤ m`.
The probabilistic input (the moment `E Y_i ≤ C_Y`, the independence of the `Y_i`, the Lovász local
lemma) is not part of this file.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- **(Lemma 10.1, deterministic part.)** For `T ≥ 1` there are `B ≥ 1`, `γ₁ > 0` (depending only on
`d`, `c*`, `T`) such that for `γ ≤ γ₁`, `ω` in the lower-tail good set, `n ≤ m`: if
`Y_i ≤ T 3^{s(n-i)_+/2}` for all `i ≤ m + D_*`, then
`ℰ_{1/64}(□_r; a_m - (k_m - k_r)_{□_r}, σ̄_r) ≤ B √γ` for `n ≤ r ≤ m` and `M_k(□_k) ≤ B` for
`n ≤ k ≤ m`. -/
theorem qibackA_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ B γ₁ : ℝ, 1 ≤ B ∧ 0 < γ₁ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₁ →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ n m : ℤ, n ≤ m →
      (∀ i ≤ m + qibDs d, qibY M ω i ≤
        ENNReal.ofReal (T * (3 : ℝ) ^ (qibS * max ((n : ℝ) - i) 0 / 2))) →
      (∀ r : ℤ, n ≤ r → r ≤ m →
        homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
      (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) := by
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hCd : 100 ≤ qibCd d := by
    have h1 := qibCd_ge d
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    linarith only [h1, h2]
  obtain ⟨C₁, γ₀, hC₁, hγ₀, hJ⟩ := qibackA_coarseJ_le d hd cstar hcstar T hT
  obtain ⟨Cw, hCw, hW⟩ := pre_count_error_le_of_whitney_s d (qibCd d) hCd (1 / 64) (3 / 128)
    (by norm_num) (by norm_num) (by norm_num)
  have hsT : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; exact hT
  refine ⟨max (Real.sqrt T) (Real.sqrt (Cw * C₁)), γ₀, hsT.trans (le_max_left _ _), hγ₀, ?_⟩
  intro γ M hM hγ ω hω n m hnm hY
  have hg : M.gamma = γ := hM.1
  have hγpos : 0 < γ := hg ▸ M.shellPrefix.gamma_pos
  have hD : (0 : ℤ) ≤ qibDs d := by unfold qibDs; positivity
  have hσ : ∀ k : ℤ, 0 < sigmaBar M k := fun k ↦ (Annealed.sigmaBar M k).2
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine ⟨fun r hnr hrm ↦ ?_, fun k hnk hkm ↦ ?_⟩
  · have hY' : ∀ i ≤ m + qibDs d, QibYBound M ω T n i := hY
    have hE : ∀ ι ≤ r, ∀ (j : ℤ) (y : Vec d), y ∈ whitneyCentres (qibCd d) ∅ 0 ι j →
        cube y j ⊆ cube 0 r →
        homogErrorS qibS 1 y j (fun z ↦ coeffField M.nu (j - 2) ω z) (sigmaBar M (j - 2)) ^ 2 ≤
          T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) := by
      intro ι hι j y hy _
      have := qibackA_err_le M ω hT0 (hg ▸ hγpos) hnr hι hCd hy (hY' ι (by lia))
      rwa [hg] at this
    have hZ : ∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤
        ENNReal.ofReal (qibZetaBound T r k) := by
      have := qibackA_shellBound M ω hT0 hnr hrm hY'
      rwa [hg] at this
    have hJr := hJ γ M hM hγ ω hω r m hrm hE hZ
    have hb : IsUniformlyElliptic (rotCube 1 (pathCentre ∅ r (0 : Vec d)) r) (qibTilde M.nu ω m r) := by
      rw [pathCentre_empty, compare_rotCube_one]
      exact qibTilde_isUniformlyElliptic M.nu_pos hω hrm
    have h := hW ∅ 0 r 1 hR _ hb (sigmaBar M r) (hσ r) (C₁ * γ) (by positivity) (by
      intro ι hι l' y hy hsub
      rw [compare_rotCube_one]
      rw [pathCentre_empty] at hsub
      exact hJr ι hι l' y hy hsub)
    rw [pathCentre_empty] at h
    have h0 := homogErrorS_nonneg (d := d) (s := 1 / 64) (by norm_num) 1 0 r
      (qibTilde M.nu ω m r) (sigmaBar M r)
    have hsq : Real.sqrt (Cw * (C₁ * γ)) ≤ Real.sqrt (Cw * C₁) * Real.sqrt γ := by
      rw [← Real.sqrt_mul (by positivity), mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg γ))
    exact ((Real.le_sqrt h0 (by positivity)).2 h).trans hsq
  · have hY' : ∀ i ≤ m + qibDs d, QibYBound M ω T n i := hY
    have hB : qibZetaBound T k k = Real.sqrt T := by
      simp [qibZetaBound]
    refine iSup₂_le fun z hz ↦ ?_
    have h := qibackA_pt_le M ω hT0 hnk hkm hkm hY' hz
    rw [hB, hg] at h
    exact ENNReal.ofReal_le_ofReal (h.trans (le_max_left _ _))

end QuenchedIntermittency.Separation
