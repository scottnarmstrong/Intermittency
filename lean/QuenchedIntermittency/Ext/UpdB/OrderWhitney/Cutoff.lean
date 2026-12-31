module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Prelim.Defs.Response
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Prelim.Count.Diffusivity
import AnomalousScaling.Prelim.Count.Perturbation
import AnomalousScaling.Prelim.Count.WhitneyError
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.CubeResponse

/-!
# The response of a Whitney cube at a block cutoff

Step 5c of Section 11 (`sections/12-order.tex:172`), the leaves with `a < b + 2`: the field with
cutoff `b ≤ r + 1` differs from the field with cutoff `a - 2` by the shells of `[a - 1, b]`, whose
oscillation and mean on the cube are controlled by `Π_r`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- For every `s > 0`, once `γ` is small, both ratios of `σ̄_l` and `σ̄_{l'}`, `l ≤ l'`, are within
`C 3^{s(l'-l)} γ (1 + |log γ|²)` of one. -/
theorem sigmaBar_defect_le_rpow (d : ℕ) {cstar s : ℝ} (hcstar : 0 < cstar) (hs : 0 < s) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ l l' : ℤ, l ≤ l' →
        |sigmaBar M l' / sigmaBar M l - 1| + |sigmaBar M l / sigmaBar M l' - 1| ≤
          C * (3 : ℝ) ^ (s * ((l' : ℝ) - l)) * (γ * (1 + |Real.log γ| ^ 2)) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := Root.sigmaBar_root_bounds d hcstar
  have hC0 := zero_le_one.trans hC
  refine ⟨C * (1 + 2 / s), min γ₀ (s / 2),
    one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (by positivity)),
    lt_min hγ₀ (half_pos hs), ?_⟩
  rintro _ M ⟨rfl, hc, -⟩ hγ l l' hl
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hD : 0 ≤ (l' : ℝ) - l := sub_nonneg.2 (Int.cast_le.2 hl)
  refine (h M hc (hγ.trans (min_le_left ..)) l l' hl).2.2.2.trans ?_
  generalize (l' : ℝ) - l = D at hD
  have hlog : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le three_pos).2 Real.exp_one_lt_three.le
  -- one factor `3^{sD/2}` absorbs `D`, the other one `3^{γD}`
  have hexp : 1 + s / 2 * D ≤ (3 : ℝ) ^ (s / 2 * D) := by
    rw [Real.rpow_def_of_pos three_pos, add_comm]
    exact (add_le_add_left (le_mul_of_one_le_left (by positivity) hlog) 1).trans
      (Real.add_one_le_exp _)
  have hlin : 1 + D ≤ (1 + 2 / s) * (3 : ℝ) ^ (s / 2 * D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (by positivity))
    have : (1 + 2 / s) * (1 + s / 2 * D) = 1 + D + (2 / s + s / 2 * D) := by field_simp; ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have hrate : (3 : ℝ) ^ (M.gamma * D) ≤ (3 : ℝ) ^ (s / 2 * D) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (hγ.trans (min_le_right ..)) hD)
  have hsplit : D + |Real.log M.gamma| ^ 2 ≤ (1 + D) * (1 + |Real.log M.gamma| ^ 2) := by
    linarith only [mul_nonneg hD (sq_nonneg |Real.log M.gamma|)]
  calc
    _ ≤ C * M.gamma * ((1 + 2 / s) * (3 : ℝ) ^ (s / 2 * D) * (1 + |Real.log M.gamma| ^ 2)) *
        (3 : ℝ) ^ (s / 2 * D) := by
      gcongr
      exact hsplit.trans (mul_le_mul_of_nonneg_right hlin (by positivity))
    _ = C * (1 + 2 / s) * ((3 : ℝ) ^ (s / 2 * D) * (3 : ℝ) ^ (s / 2 * D)) *
        (M.gamma * (1 + |Real.log M.gamma| ^ 2)) := by ring
    _ = _ := by rw [← Real.rpow_add three_pos, ← add_mul, add_halves]

/-- The mean over a cube `y + □_a ⊆ x + □_r` of the shells of `[a - 1, b]`, `b ≤ r + 1`, against
`Π_r`. -/
private theorem cutoff_mean_le (hd : 0 < d) {s γ Cσ σ : ℝ} (hγ : 0 < γ) (hγs : γ ≤ s)
    (hs : s ≤ 1 / 4) (hσ : 0 < σ) (hCσ : 0 ≤ Cσ) (ω : ℤ → ShellField d) {x y : Vec d}
    {a b r : ℤ} (har : a ≤ r) (hbr : b ≤ r + 1) (hsub : cube y a ⊆ cube x r)
    (hinv : σ⁻¹ ≤ Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (a : ℝ))))
    (hP : countPsiS s γ ∅ ω x r ≠ ∞) :
    σ⁻¹ * matrixOperatorNorm (countH ω (cube y a) (cube y a) a b b) ≤
      3 * Cσ * (1 / s + 2 * Real.sqrt d) * (3 : ℝ) ^ (2 * s * ((r : ℝ) - a)) *
        Real.sqrt (countPsiS s γ ∅ ω x r).toReal := by
  have hs0 : 0 < s := hγ.trans_le hγs
  obtain ⟨ζ, hζ, hshell, hCS⟩ := exists_countZeta_real_s s hγ ∅ ω x r hP
  rw [pathCentre_empty] at hshell
  let f (k : ℤ) := (3 : ℝ) ^ (γ * k) * ζ k
  have hf (k : ℤ) : 0 ≤ f k := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ k)
  have hnorm : matrixOperatorNorm (countH ω (cube y a) (cube y a) a b b) ≤
      ∑ k ∈ Finset.Ioc (a - 2) b, f k := by
    rw [countH, Finset.Ioc_self, Finset.sum_empty, add_zero, matrixOperatorNorm_eq_norm_countOpCLM,
      map_sum]
    refine norm_sum_le_of_le _ fun k _ ↦ ?_
    have h := matrixOperatorNorm_average_sub_le (integrableOn_shell (ω k) y a) 0 (M := f k)
      fun z hz ↦ by simpa only [sub_zero] using (hshell k z (hsub hz)).1
    rwa [sub_zero, matrixOperatorNorm_eq_norm_countOpCLM] at h
  let S := ∑ k ∈ Finset.Ioc (a - 2) r, f k +
    ∑ k ∈ Finset.Ioc r (r + 1), (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ r)
  have hlast : f (r + 1) ≤ 3 * ((3 : ℝ) ^ (γ * ((r + 1 : ℤ) : ℝ) - ((r + 1 : ℤ) : ℝ)) * ζ (r + 1) *
      (Real.sqrt d * (3 : ℝ) ^ r)) := by
    have hd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
    have h3 : (3 : ℝ) ^ (γ * ((r + 1 : ℤ) : ℝ) - ((r + 1 : ℤ) : ℝ)) * (3 * (3 : ℝ) ^ r) =
        (3 : ℝ) ^ (γ * ((r + 1 : ℤ) : ℝ)) := by
      rw [Real.rpow_sub three_pos, Real.rpow_intCast, zpow_add_one₀ (by norm_num)]
      field_simp
    calc
      _ ≤ f (r + 1) * Real.sqrt d := le_mul_of_one_le_right (hf _) hd1
      _ = _ := by dsimp only [f]; rw [← h3]; ring
  have hsum : ∑ k ∈ Finset.Ioc (a - 2) b, f k ≤ 3 * S := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right hbr) fun k _ _ ↦ hf k).trans ?_
    have hun : Finset.Ioc (a - 2) (r + 1) = insert (r + 1) (Finset.Ioc (a - 2) r) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      lia
    have hone : Finset.Ioc r (r + 1) = {r + 1} := by
      ext k
      simp only [Finset.mem_singleton, Finset.mem_Ioc]
      lia
    dsimp only [S]
    rw [hun, Finset.sum_insert (by simp), hone, Finset.sum_singleton]
    linarith only [hlast, Finset.sum_nonneg fun k (_ : k ∈ Finset.Ioc (a - 2) r) ↦ hf k]
  have hc : 3 / (2 * s) ≤ (1 / s) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs0, hs]
  have hH := countH_sum_le_s s (1 / s) d hγ hs hγs (one_div_pos.2 hs0).le hc har (r + 1) hCS
  change Real.sqrt γ * ((3 : ℝ) ^ (-(γ * (a : ℝ))) * S) ≤ _ at hH
  have hS : 0 ≤ 3 * S := (Finset.sum_nonneg fun k _ ↦ hf k).trans hsum
  calc
    _ ≤ (Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (a : ℝ)))) * (3 * S) :=
      mul_le_mul hinv (hnorm.trans hsum) (matrixOperatorNorm_nonneg _)
        ((inv_nonneg.2 hσ.le).trans hinv)
    _ = 3 * Cσ * (Real.sqrt γ * ((3 : ℝ) ^ (-(γ * (a : ℝ))) * S)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq (by ring)

/-- The response at the cutoff `b` of a cube `y + □_a ⊆ x + □_r` with `a ≤ b + 1` and `b ≤ r + 1`
(the case `a < b + 2` of `12-order.tex:172`), from the error `ℰ_s(Q; a_{a-2}, σ̄_{a-2})²` and
`Π_r`. -/
theorem coarseJ_cutoff_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar s : ℝ} (hcstar : 0 < cstar)
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ (x y : Vec d) (a b r : ℤ),
        a ≤ r → a ≤ b + 1 → b ≤ r + 1 → cube y a ⊆ cube x r → countPsiS s γ ∅ ω x r ≤ 1 →
        ∀ X : ℝ, 0 ≤ X → X ≤ 1 →
          homogErrorS s 1 y a (fun z ↦ coeffField M.nu (a - 2) ω z) (sigmaBar M (a - 2)) ^ 2 ≤
            (3 : ℝ) ^ (s * ((r : ℝ) - a)) * X →
          coarseJ (cube y a) (fun z ↦ coeffField M.nu b ω z) (sigmaBar M b) ≤
            C * (X + (countPsiS s γ ∅ ω x r).toReal + (γ * (1 + |Real.log γ| ^ 2)) ^ 2) *
              (3 : ℝ) ^ (12 * s * ((r : ℝ) - a)) := by
  obtain ⟨Cr, γr, hCr, hγr, -, hr⟩ := Prelim.pre_count_diffusivity d cstar hcstar
  obtain ⟨Ct, γt, hCt, hγt, ht⟩ := sigmaBar_defect_le_rpow d hcstar hs
  obtain ⟨_, γu, _, hγu, hu⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨Cs, hCs, hshell⟩ := pre_count_shell_bounds_s d s hs (hs8.trans (by norm_num))
  obtain ⟨Cp, hCp, hp⟩ := pre_count_centered_perturbation_s hd s hs hs8
  obtain ⟨δ, hδ, hsmall⟩ := count_amplitude_small 1 one_pos
  let K := Cs * Cr + 3 * Cr * (1 / s + 2 * Real.sqrt d) + Ct * (3 : ℝ) ^ (3 * s)
  have hKs : 1 ≤ Cs * Cr := one_le_mul_of_one_le_of_one_le hCs hCr
  have hKm : 0 ≤ 3 * Cr * (1 / s + 2 * Real.sqrt d) := by positivity
  have hKt : 0 ≤ Ct * (3 : ℝ) ^ (3 * s) := by positivity
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hKs, hKm, hKt]
  have hK0 := zero_le_one.trans hK
  refine ⟨max 1 (3 * (2 * ((1 + 2 * K) * (Cp * (2 + K) ^ 2 * K) + K)) ^ 2),
    min (min γr γt) (min (min γu s) δ), le_max_left ..,
    lt_min (lt_min hγr hγt) (lt_min (lt_min hγu hs) hδ), ?_⟩
  intro γ M hM hγ ω hω x y a b r har hab hbr hsub hP X hX hX1 hE
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨⟨hγr', hγt'⟩, ⟨hγu', hγs⟩, hγδ⟩ :
      (γ ≤ γr ∧ γ ≤ γt) ∧ (γ ≤ γu ∧ γ ≤ s) ∧ γ ≤ δ := by
    simpa only [le_min_iff] using hγ
  have hPt : countPsiS s γ ∅ ω x r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hinv := (hr γ M hM hγr' a a le_rfl).1
  set P := (countPsiS s γ ∅ ω x r).toReal with hPdef
  set G := γ * (1 + |Real.log γ| ^ 2) with hG
  set F := (3 : ℝ) ^ (s * ((r : ℝ) - a)) with hF
  have hF1 : 1 ≤ F := Real.one_le_rpow (by norm_num)
    (mul_nonneg hs.le (sub_nonneg.2 (Int.cast_le.2 har)))
  have hF0 := zero_le_one.trans hF1
  have hG0 : 0 ≤ G := by positivity
  have hG1 : G ≤ 1 := by
    have h := pow_le_one₀ (n := 2) (by positivity) (hsmall γ hγ0 hγδ)
    rw [mul_pow, Real.sq_sqrt hγ0.le] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ0.le) h
    linarith only [abs_nonneg (Real.log γ)]
  have hP1 : P ≤ 1 := 
    (ENNReal.toReal_mono ENNReal.one_ne_top hP).trans_eq ENNReal.toReal_one
  have hF2 : (3 : ℝ) ^ (2 * s * ((r : ℝ) - a)) = F ^ 2 := by
    rw [hF, sq_three_rpow, mul_assoc]
  -- the error at the cutoff `a - 2`
  have hE' : homogErrorS s 1 y a (fun z ↦ coeffField M.nu (a - 2) ω z) (sigmaBar M (a - 2)) ≤
      F * Real.sqrt X := by
    refine le_of_sq_le_sq (hE.trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hX]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hF1 two_ne_zero) hX
  -- the oscillating part of the shells
  have hB : (skewSize (sigmaBar M (a - 2)) a (cube y a) (countK ω a b)).toReal ≤
      K * F * Real.sqrt P := by
    have h := (hshell γ hγs ∅ ω x y r a b har (by rwa [pathCentre_empty]) _ Cr (hσ _) hinv).1
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hPt)) h).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow]
    gcongr
    dsimp only [K]
    linarith only [hKm, hKt]
  -- the constant part of the shells and the comparators
  have hH := cutoff_mean_le (by omega) hγ0 hγs (hs8.trans (by norm_num)) (hσ (a - 2))
    (zero_le_one.trans hCr) ω har hbr hsub hinv hPt
  have hratio : |sigmaBar M b / sigmaBar M (a - 2) - 1| ≤ Ct * (3 : ℝ) ^ (3 * s) * F ^ 2 * G := by
    refine (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((ht γ M hM hγt' (a - 2) b (by omega)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hG0
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCt)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ hF1 two_ne_zero)
      (Real.rpow_nonneg (by norm_num) _))
    rw [hF, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hbr' : (b : ℝ) ≤ r + 1 := by exact_mod_cast hbr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hbr' hs.le]
  have hD : |sigmaBar M b / sigmaBar M (a - 2) - 1| + (sigmaBar M (a - 2))⁻¹ *
      matrixOperatorNorm (countH ω (cube y a) (cube y a) a b b) ≤
        K * F ^ 2 * (Real.sqrt P + G) := by
    rw [hF2] at hH
    refine (add_le_add hratio hH).trans ?_
    have h1 : 0 ≤ F ^ 2 * Real.sqrt P := by positivity
    have h2 : 0 ≤ F ^ 2 * G := by positivity
    have hK1 : Ct * (3 : ℝ) ^ (3 * s) ≤ K := by dsimp only [K]; linarith only [hKs, hKm]
    have hK2 : 3 * Cr * (1 / s + 2 * Real.sqrt d) ≤ K := by
      dsimp only [K]; linarith only [hKs, hKt]
    linarith only [mul_le_mul_of_nonneg_right hK1 h2, mul_le_mul_of_nonneg_right hK2 h1]
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hskew : IsSkewW2Infty (rotCube 1 y a) (countK ω a b) := by
    rw [compare_rotCube_one]
    exact isSkewW2Infty_countK ω a b y a
  obtain ⟨hell, hJ⟩ := hp hR
    (coeffField_isUniformlyElliptic M.nu_pos (a - 2) ω (rotCube_isDomain hR y a).2.1) hskew
    (hσ (a - 2))
  have hshift := coarseJ_sqrt_add_constant_skew hR hell
    (matTranspose_countH ω (cube y a) (cube y a) a b b) (hσ (a - 2)) (hσ b)
  have hfield : (fun z ↦ coeffField M.nu (a - 2) ω z + (countK ω a b z -
      volumeAverageMat (rotCube 1 y a) (countK ω a b)) +
        countH ω (cube y a) (cube y a) a b b) = fun z ↦ coeffField M.nu b ω z := by
    funext z
    rw [compare_rotCube_one, ← coeffField_sub_average_eq hω M.nu (by omega) le_rfl y y a a z]
    have h0 : volumeAverageMat (cube y a)
        (fun w ↦ coeffField M.nu b ω w - coeffField M.nu b ω w) = 0 := by
      funext i j
      simp [volumeAverageMat, volumeAverage]
    rw [h0, sub_zero]
  rw [hfield] at hshift
  have hfactor : Real.sqrt (sigmaBar M (a - 2)) / Real.sqrt (sigmaBar M b) ≤ 2 := by
    have h2 : sigmaBar M (a - 2) ≤ 2 * sigmaBar M b :=
      (hu M hM.2.1 (hM.1 ▸ hγu') (a - 2) b (by omega)).2.1
    rw [← Real.sqrt_div (hσ _).le]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (hσ b)).2 ?_⟩
    linarith only [h2, (hσ b).le]
  have hD0 : 0 ≤ |sigmaBar M b / sigmaBar M (a - 2) - 1| + (sigmaBar M (a - 2))⁻¹ *
      matrixOperatorNorm (countH ω (cube y a) (cube y a) a b b) :=
    add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (hσ _).le) (matrixOperatorNorm_nonneg _))
  have hmain := count_combine_perturbations hCp hK hF1 (Real.sqrt_nonneg X) (Real.sqrt_nonneg P)
    hG0 (Real.sqrt_le_one.2 hX1) (Real.sqrt_le_one.2 hP1) hG1
    (homogErrorS_nonneg hs 1 y a _ _) ENNReal.toReal_nonneg (coarseJ_nonneg ..) hD0
    (coarseJ_nonneg ..) hE' hB (by simpa only [compare_rotCube_one] using hJ) hD
    (by simpa only [compare_rotCube_one] using hshift.trans (mul_le_mul_of_nonneg_right hfactor
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD0 (Real.sqrt_nonneg _)))))
  rw [Real.sq_sqrt hX, Real.sq_sqrt (show 0 ≤ P from ENNReal.toReal_nonneg)] at hmain
  have hF12 : (3 : ℝ) ^ (12 * s * ((r : ℝ) - a)) = F ^ 12 := by
    rw [hF, ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hF12]
  refine hmain.trans ?_
  have hPn : 0 ≤ P := ENNReal.toReal_nonneg
  gcongr
  exact le_max_right ..

end QuenchedIntermittency
