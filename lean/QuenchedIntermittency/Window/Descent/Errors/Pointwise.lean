module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Prelim.Defs.Paths
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.Diffusivity
import AnomalousScaling.Prelim.Count.Perturbation
import AnomalousScaling.Prelim.Count.WhitneyError
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.CountGeo.Summation
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Root.Defs.Sigma

/-! # The path error with the sharp comparator (`04-window.tex`, Lemma 6.2 (a), Step 2)

AZ's bound for the error of a path cube, `e_l(x;m)² ≤ C (Ξ_l + Ψ_l + γ (1 + |log γ|)²)`
(`AnomalousScaling.pre_count_whitney_error`), is not sharp enough for the descent in one window.
Here the comparator change `σ̄_{l'-2} → σ̄_l` on a stopped cube of scale `l'` uses AZ
`(e.root.sigma)`, `Θ ≤ C γ (l - l' + 2 + |log γ|²) 3^{γ (l - l' + 2)}`, so that the deterministic
term becomes
`(γ (1 + log² γ))²`. Everything else is AZ's Step 2, assembled from the same public lemmas. -/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- The comparator change over `Δ = l - l' ≥ 0` scales costs `γ (1 + log² γ)`, up to a factor
growing like `3^{Δ/256}`. -/
private theorem qidesA_ratio_arith {γ L Δ : ℝ} (hγ : 0 ≤ γ) (hγs : γ ≤ 1 / 512) (hΔ : 0 ≤ Δ) :
    γ * (Δ + 2 + L ^ 2) * (3 : ℝ) ^ (γ * (Δ + 2)) ≤
      1536 * (3 : ℝ) ^ (1 / 256 * Δ) * (γ * (1 + L ^ 2)) := by
  have hlog : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le three_pos]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlin : Δ + 2 ≤ 512 * (3 : ℝ) ^ (Δ / 512) := by
    have h := Real.add_one_le_exp (Real.log 3 * (Δ / 512))
    rw [← Real.rpow_def_of_pos three_pos] at h
    have := le_mul_of_one_le_left (show 0 ≤ Δ / 512 by positivity) hlog
    linarith only [h, this]
  have hpow : (3 : ℝ) ^ (γ * (Δ + 2)) ≤ 3 * (3 : ℝ) ^ (Δ / 512) := by
    have h : γ * (Δ + 2) ≤ 1 + Δ / 512 := by
      have := mul_le_mul_of_nonneg_right hγs (show 0 ≤ Δ + 2 by positivity)
      linarith only [this]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h).trans_eq ?_
    rw [Real.rpow_add three_pos, Real.rpow_one]
  have hsum : Δ + 2 + L ^ 2 ≤ (1 + L ^ 2) * (Δ + 2) := by
    nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ Δ + 1 by positivity)]
  have hF : (3 : ℝ) ^ (Δ / 512) * (3 : ℝ) ^ (Δ / 512) = (3 : ℝ) ^ (1 / 256 * Δ) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    ring
  calc γ * (Δ + 2 + L ^ 2) * (3 : ℝ) ^ (γ * (Δ + 2))
      ≤ γ * ((1 + L ^ 2) * (512 * (3 : ℝ) ^ (Δ / 512))) * (3 * (3 : ℝ) ^ (Δ / 512)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hsum.trans ?_) hγ) hpow
          (Real.rpow_nonneg (by norm_num) _) (by positivity)
        exact mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = 1536 * ((3 : ℝ) ^ (Δ / 512) * (3 : ℝ) ^ (Δ / 512)) * (γ * (1 + L ^ 2)) := by ring
    _ = _ := by rw [hF]

/-- **The path error with the sharp comparator**: if `Ξ_l ≤ 1` and `Ψ_l ≤ 1`, then
`e_l(x;m)² ≤ C (Ξ_l + Ψ_l + (γ (1 + log² γ))²)`, for every `m ≥ l`, almost surely. -/
theorem qidesA_pathError_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (T : Finset ℤ) (x : Vec d) (l m : ℤ), l ≤ m →
          countXi Cd M.nu (sigmaBar M) T ω x l ≤ 1 → countPsi γ T ω x l ≤ 1 →
          pathError M.nu (sigmaBar M) T 1 ω x l m ^ 2 ≤
            C * ((countXi Cd M.nu (sigmaBar M) T ω x l).toReal + (countPsi γ T ω x l).toReal +
              (γ * (1 + Real.log γ ^ 2)) ^ 2) := by
  obtain ⟨Cr, δr, hCr, hδr, hδrs, hr⟩ := Prelim.pre_count_diffusivity d cstar hcstar
  obtain ⟨Cθ, δθ, hCθ, hδθ, hθ⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨Cs, hCs, hs⟩ := pre_count_shell_bounds d
  obtain ⟨Cp, hCp, hp⟩ := pre_count_centered_perturbation (d := d) hd
  obtain ⟨Cw, hCw, hw⟩ := pre_count_error_le_of_whitney d Cd hCd
  obtain ⟨δa, hδa, hsmall⟩ := count_amplitude_small 1 one_pos
  let K := max (Cs * Cr) (1536 * Cθ)
  let C₀ := 3 * (2 * ((1 + 2 * K) * (Cp * (2 + K) ^ 2 * K) + K)) ^ 2
  have hK : 1 ≤ K := (one_le_mul_of_one_le_of_one_le hCs hCr).trans (le_max_left ..)
  have hCrK : Cs * Cr ≤ K := le_max_left ..
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨max 1 (Cw * C₀), min (min δr δθ) δa, le_max_left .., lt_min (lt_min hδr hδθ) hδa, ?_⟩
  intro γ M hM hδ
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγr : γ ≤ δr := hδ.trans ((min_le_left ..).trans (min_le_left ..))
  have hγθ : γ ≤ δθ := hδ.trans ((min_le_left ..).trans (min_le_right ..))
  have hγ512 : γ ≤ 1 / 512 := hγr.trans hδrs
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω T x l m hlm hX hP
  set U := cube (pathCentre T l x) l with hU
  set b : CoeffField d := fun y ↦ coeffField M.nu m ω y -
    volumeAverageMat U (fun z ↦ coeffField M.nu m ω z - coeffField M.nu l ω z) with hbdef
  set a : ℝ := γ * (1 + Real.log γ ^ 2) with hadef
  have ha : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have h := hsmall γ hγ (hδ.trans (min_le_right ..))
    have h2 := pow_le_one₀ (n := 2) (mul_nonneg (Real.sqrt_nonneg γ) (by positivity)) h
    rw [mul_pow, Real.sq_sqrt hγ.le] at h2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ.le) h2
    nlinarith only [sq_abs (Real.log γ), abs_nonneg (Real.log γ)]
  have hXfin : countXi Cd M.nu (sigmaBar M) T ω x l ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hX
  have hPfin : countPsi γ T ω x l ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  set X := (countXi Cd M.nu (sigmaBar M) T ω x l).toReal with hXr
  set P := (countPsi γ T ω x l).toReal with hPr
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hX1 : X ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hP1 : P ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hA : Real.sqrt X ^ 2 + Real.sqrt P ^ 2 + a ^ 2 = X + P + a ^ 2 := by
    rw [Real.sq_sqrt hX0, Real.sq_sqrt hP0]
  have hPsqrt : countPsi γ T ω x l ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt P) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hP0 (by norm_num), hPr,
      ENNReal.ofReal_toReal hPfin]
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hsplit (y : Vec d) (l' : ℤ) (hl' : l' ≤ l) :
      b = fun z ↦ (coeffField M.nu (l' - 2) ω z +
        (countK ω l' m z - volumeAverageMat (cube y l') (countK ω l' m))) +
          countH ω (cube y l') U l' l m :=
    funext (coeffField_sub_average_eq hω _ (by lia) hlm (pathCentre T l x) y l l')
  have hcent (y : Vec d) (l' : ℤ) :=
    hp hR (coeffField_isUniformlyElliptic M.nu_pos (l' - 2) ω (rotCube_isDomain hR y l').2.1)
      (K := countK ω l' m)
      (by rw [compare_rotCube_one]; exact isSkewW2Infty_countK ω l' m y l')
      (hσ (l' - 2))
  -- the bound on every stopped cube
  have hcube : ∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l', cube y l' ⊆ U →
      coarseJ (cube y l') b (sigmaBar M l) ≤
        C₀ * (X + P + a ^ 2) * (3 : ℝ) ^ (12 / 256 * ((l : ℝ) - l')) := by
    intro ι hι l' y hy hyU
    have hl' : l' ≤ l := by
      have := add_five_le_of_mem_whitneyCentres hCd hy
      lia
    have hΔ : 0 ≤ (l : ℝ) - l' := sub_nonneg.2 (by exact_mod_cast hl')
    set F := (3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l')) with hFdef
    have hF : 1 ≤ F := Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) hΔ)
    have hF0 : 0 ≤ F := zero_le_one.trans hF
    have hF2 : F ≤ F ^ 2 := le_self_pow₀ hF two_ne_zero
    set σ := sigmaBar M (l' - 2) with hσdef
    set σ' := sigmaBar M l with hσ'def
    set E := homogErrorS (1 / 256) 1 y l' (coeffField M.nu (l' - 2) ω) σ with hEdef
    set B := (skewSize σ l' (cube y l') (countK ω l' m)).toReal with hBdef
    set H := countH ω (cube y l') U l' l m with hHdef
    have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hEu : E ≤ F * Real.sqrt X := by
      have h := ofReal_homogErrorS_sq_le_countXi hCd M.nu (sigmaBar M) T ω x hι hy
      rw [← ENNReal.ofReal_toReal hXfin, ← hXr, ← ENNReal.ofReal_mul hF0,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hF0 hX0)] at h
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hF0 (Real.sqrt_nonneg _)) ?_
      rw [mul_pow, Real.sq_sqrt hX0]
      exact h.trans (mul_le_mul_of_nonneg_right hF2 hX0)
    obtain ⟨hinv, hhalf, -⟩ := hr γ M hM hγr l' l hl'
    obtain ⟨hB, hH⟩ := hs γ (hγ512.trans (by norm_num)) T ω x y l l' m hl' hyU σ Cr (hσ _) hinv
    have hBv : B ≤ K * F * Real.sqrt P := by
      rw [hPsqrt, ← ENNReal.ofReal_mul (by positivity)] at hB
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hB).trans ?_
      gcongr
    have hH' : σ⁻¹ * matrixOperatorNorm H ≤ K * F ^ 2 * Real.sqrt P := by
      have h2 : (3 : ℝ) ^ (2 * (1 / 256) * ((l : ℝ) - l')) = F ^ 2 := by
        rw [hFdef, ← Real.rpow_mul_natCast three_pos.le]
        congr 1
        push_cast
        ring
      rw [hPsqrt, h2, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity), matrixNorm_eq_matrixOperatorNorm] at hH
      refine hH.trans ?_
      gcongr
    have hratio : |σ' / σ - 1| ≤ K * F ^ 2 * a := by
      have h := (hθ M hM.2.1 (hM.1 ▸ hγθ) (l' - 2) l (by lia)).2.2.2
      rw [hM.1] at h
      have he : (l : ℝ) - ((l' - 2 : ℤ) : ℝ) = (l : ℝ) - l' + 2 := by push_cast; ring
      rw [he, sq_abs] at h
      have h' := (le_add_of_nonneg_right (abs_nonneg _)).trans h
      refine h'.trans ?_
      calc _ = Cθ * (γ * ((l : ℝ) - l' + 2 + Real.log γ ^ 2) *
            (3 : ℝ) ^ (γ * ((l : ℝ) - l' + 2))) := by ring
        _ ≤ Cθ * (1536 * F * a) :=
            mul_le_mul_of_nonneg_left (qidesA_ratio_arith hγ.le hγ512 hΔ)
              (zero_le_one.trans hCθ)
        _ = 1536 * Cθ * F * a := by ring
        _ ≤ K * F ^ 2 * a := by
            have : (1536 * Cθ) ≤ K := le_max_right ..
            gcongr
    obtain ⟨hell, hJ⟩ := hcent y l'
    simp only [compare_rotCube_one] at hell hJ
    have hshift := coarseJ_sqrt_add_constant_skew (R := 1) hR (x := y) (l := l')
      (a := fun z ↦ coeffField M.nu (l' - 2) ω z +
        (countK ω l' m z - volumeAverageMat (cube y l') (countK ω l' m)))
      (by rwa [compare_rotCube_one]) (H := H) (matTranspose_countH ω _ U l' l m)
      (hσ (l' - 2)) (hσ l)
    rw [compare_rotCube_one, ← hsplit y l' hl'] at hshift
    have hsqrt : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (hσ l)), show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        ← Real.sqrt_mul (by norm_num)]
      have h := (le_div_iff₀ (hσ (l' - 2))).1 hhalf
      change 1 / 2 * σ ≤ σ' at h
      exact Real.sqrt_le_sqrt (by linarith only [h, hσ l])
    have hD : 0 ≤ |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H :=
      add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (hσ _).le) (matrixOperatorNorm_nonneg _))
    have h := count_combine_perturbations hCp hK hF (Real.sqrt_nonneg X) (Real.sqrt_nonneg P) ha
      (Real.sqrt_le_one.2 hX1) (Real.sqrt_le_one.2 hP1) ha1 hE
      (show 0 ≤ B from ENNReal.toReal_nonneg) (coarseJ_nonneg _ _ _) hD (coarseJ_nonneg _ _ _)
      hEu hBv hJ
      (show _ ≤ K * F ^ 2 * (Real.sqrt P + a) by
        rw [mul_add, add_comm (K * F ^ 2 * Real.sqrt P)]; exact add_le_add hratio hH')
      (hshift.trans (mul_le_mul_of_nonneg_right hsqrt (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg hD (Real.sqrt_nonneg _)))))
    rw [hA] at h
    refine h.trans_eq ?_
    rw [hFdef, ← Real.rpow_mul_natCast three_pos.le]
    congr 2
    push_cast
    ring
  have hbU : IsUniformlyElliptic (rotCube 1 (pathCentre T l x) l) b := by
    have h := (hcent (pathCentre T l x) l).1
    simp only [compare_rotCube_one] at h ⊢
    rw [hsplit (pathCentre T l x) l le_rfl]
    exact @IsUniformlyElliptic.add_constant_skew d _ _ h
      (isFiniteMeasure_restrict.2 ((cube_isDomain (pathCentre T l x) l).2.1.measure_lt_top).ne)
      _ (matTranspose_countH ω _ U l l m)
  have h := hw T x l 1 hR b hbU (sigmaBar M l) (hσ l) (C₀ * (X + P + a ^ 2)) (by positivity)
    (by simpa only [compare_rotCube_one] using hcube)
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (Cw * C₀))
    (show 0 ≤ X + P + a ^ 2 by positivity))
  simpa only [pathError, compare_rotCube_one] using h'

end QuenchedIntermittency.Window
