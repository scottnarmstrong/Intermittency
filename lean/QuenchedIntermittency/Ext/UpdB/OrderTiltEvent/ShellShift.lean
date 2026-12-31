module

public import QuenchedIntermittency.Separation.Background.Errors.Jbound
import AnomalousScaling.Frozen.Defs.zeroShell
import AnomalousScaling.LocalStability.Modified34.Modified
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.Diffusivity
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Root.Defs.Sigma
import IntermittentField.Exponents.Conventions.Step.Short
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.ResponseShift

/-! # The response on a cube after adding the shells above its scale

Section 11, Step 6d (`12-order.tex:316`), the case `a < b + 2`: let `Q = y + □_j ⊆ □_r`,
`g = r - j`, and assume `ℰ_ς(Q; a_{j-2}, σ̄_{j-2})² ≤ T γ 3^{ς g}` and
`M_k(□_r) ≤ √T 3^{ς(r-k)_+/2}` for the shells `k ≤ m`. Then
`𝔍(Q; a_b, σ̄_b) ≤ C T⁴ γ 3^{(5/1024) g}` for `j - 2 ≤ b ≤ r`, and the same bound holds for the
field `a_m - (k_m - k_r)_{□_r}` with the comparator `σ̄_r`. The constant does not depend on `T`, and
the exponent is below `1/64`, so the errors of index `1/128` are controlled as well.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ}

/-- `3^{γ (g + 2)} (g + c) ≤ C 3^{g/2048}` for small `γ`. -/
private theorem shift_exponent {g γ c : ℝ} (hg : 0 ≤ g) (hγ : γ ≤ 1 / 4096) (hc : 0 ≤ c) :
    (3 : ℝ) ^ (γ * (g + 2)) * (g + c) ≤ 3 * (4096 + c) * (3 : ℝ) ^ (g / 2048) := by
  have h1 := IntermittentField.exconv_one_add_le_rpow (x := g / 4096) (by positivity)
  have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (g / 4096) := Real.one_le_rpow (by norm_num) (by positivity)
  have h3 : g + c ≤ (4096 + c) * (3 : ℝ) ^ (g / 4096) := by nlinarith only [h1, h2, hc, hg]
  have h4 : (3 : ℝ) ^ (γ * (g + 2)) ≤ 3 * (3 : ℝ) ^ (g / 4096) := by
    calc (3 : ℝ) ^ (γ * (g + 2)) ≤ (3 : ℝ) ^ (1 + g / 4096) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hγ, hg])
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  calc _ ≤ (3 * (3 : ℝ) ^ (g / 4096)) * ((4096 + c) * (3 : ℝ) ^ (g / 4096)) :=
        mul_le_mul h4 h3 (by positivity) (by positivity)
    _ = 3 * (4096 + c) * ((3 : ℝ) ^ (g / 4096) * (3 : ℝ) ^ (g / 4096)) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 2; ring

/-- The comparators at `j - 2 ≤ l ≤ r`: the ratio is `1 + O(√γ 3^{(r-j)/2048})`. -/
private theorem exists_ratio_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4096 ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ j l r : ℤ, j - 2 ≤ l → l ≤ r → j ≤ r →
      sigmaBar M (j - 2) ≤ 4 * sigmaBar M l ∧
      |sigmaBar M l / sigmaBar M (j - 2) - 1| ≤
        C * (Real.sqrt γ * (3 : ℝ) ^ (((r : ℝ) - j) / 2048)) := by
  obtain ⟨Cs, γs, hCs, hγs, hs⟩ := Root.sigmaBar_root_bounds d hcstar
  refine ⟨Cs * (3 * (4096 + 18)), min γs (1 / 4096), by nlinarith only [hCs],
    lt_min hγs (by norm_num), min_le_right _ _, ?_⟩
  intro γ M hM hγ₀ j l r hjl hlr hjr
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ' : γ ≤ 1 / 4096 := hγ₀.trans (min_le_right _ _)
  obtain ⟨-, h2, -, hΘ⟩ := hs M hM.2.1 (hM.1 ▸ hγ₀.trans (min_le_left _ _)) (j - 2) l hjl
  have hσl : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  refine ⟨h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hσl.le), ?_⟩
  rw [hM.1] at hΘ
  set g : ℝ := (r : ℝ) - j with hg'
  have hg : 0 ≤ g := sub_nonneg.2 (Int.cast_le.2 hjr)
  have hlg : (l : ℝ) - ((j - 2 : ℤ) : ℝ) ≤ g + 2 := by
    have : (l : ℝ) ≤ r := Int.cast_le.2 hlr
    push_cast; linarith only [this, hg']
  have hlg0 : 0 ≤ (l : ℝ) - ((j - 2 : ℤ) : ℝ) := sub_nonneg.2 (Int.cast_le.2 hjl)
  set a := Real.sqrt γ
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := Real.sqrt_le_one.2 (hγ'.trans (by norm_num))
  have hγa : γ ≤ a := by nlinarith only [Real.mul_self_sqrt hγ.le, ha0, ha1]
  have hlog := AnomalousScaling.LocalStability.modified_gamma_log_le hγ (hγ'.trans (by norm_num))
  have hex := shift_exponent hg hγ' (c := 18) (by norm_num)
  have hfirst : γ * ((l : ℝ) - ((j - 2 : ℤ) : ℝ) + |Real.log γ| ^ 2) ≤ a * (g + 18) := by
    calc γ * ((l : ℝ) - ((j - 2 : ℤ) : ℝ) + |Real.log γ| ^ 2)
        = γ * ((l : ℝ) - ((j - 2 : ℤ) : ℝ)) + γ * |Real.log γ| ^ 2 := by ring
      _ ≤ a * (g + 2) + 16 * a := add_le_add (mul_le_mul hγa hlg hlg0 ha0) hlog
      _ = _ := by ring
  calc |sigmaBar M l / sigmaBar M (j - 2) - 1|
      ≤ |(Annealed.sigmaBar M l : ℝ) / (Annealed.sigmaBar M (j - 2) : ℝ) - 1| +
        |(Annealed.sigmaBar M (j - 2) : ℝ) / (Annealed.sigmaBar M l : ℝ) - 1| :=
        le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ _ := hΘ
    _ = Cs * (γ * ((l : ℝ) - ((j - 2 : ℤ) : ℝ) + |Real.log γ| ^ 2)) *
        (3 : ℝ) ^ (γ * ((l : ℝ) - ((j - 2 : ℤ) : ℝ))) := by ring
    _ ≤ Cs * (a * (g + 18)) * (3 : ℝ) ^ (γ * (g + 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by linarith only [hCs]))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hlg hγ.le)) (by positivity) (by positivity)
    _ = Cs * a * ((3 : ℝ) ^ (γ * (g + 2)) * (g + 18)) := by ring
    _ ≤ Cs * a * (3 * (4096 + 18) * (3 : ℝ) ^ (g / 2048)) := by gcongr
    _ = _ := by ring

/-- The bound of the shells `k ≥ j - 1` on `□_r`. -/
private theorem qibZetaBound_le {T : ℝ} {j r k : ℤ} (hk : j - 1 ≤ k) (hjr : j ≤ r) :
    qibZetaBound T r k ≤ Real.sqrt T * (3 : ℝ) ^ (qibS * ((r : ℝ) - j + 1) / 2) := by
  have h1 : (r : ℝ) - k ≤ r - j + 1 ∧ (0 : ℝ) ≤ r - j + 1 := by
    constructor <;> exact_mod_cast (by lia)
  have h2 : (0 : ℝ) < qibS := by norm_num [qibS]
  unfold qibZetaBound
  gcongr
  · norm_num
  · exact max_le h1.1 h1.2

/-- The shells `j - 1 ≤ k ≤ b`, centred on the cube, and a constant matrix of the size of the means
of the shells, added to `a_{j-2}`. -/
theorem exists_coarseJ_add_shells_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4096 ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ (ω : ℤ → ShellField d)
      (y : Vec d) (j l r b : ℤ), j - 2 ≤ l → l ≤ r → j ≤ r → cube y j ⊆ cube 0 r →
      homogErrorS qibS 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2)) ^ 2 ≤
        T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) →
      (∀ k ≤ b, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k)) →
      ∀ H : Mat d, matTranspose H = -H →
      (∀ c : ℝ, 0 ≤ c → (sigmaBar M (j - 2))⁻¹ ≤ c * Real.sqrt γ * (3 : ℝ) ^ (-(γ * j)) →
        (sigmaBar M (j - 2))⁻¹ * matrixNorm H ≤
          c * Real.sqrt γ * (Real.sqrt T * (3 : ℝ) ^ (qibS * ((r : ℝ) - j + 1) / 2)) *
            (3 : ℝ) ^ (γ * ((r : ℝ) - j)) * (((r : ℝ) - j) + 2 + 3 * Real.sqrt d)) →
      coarseJ (cube y j) (fun z ↦ coeffField M.nu (j - 2) ω z +
          (countK ω j b z - volumeAverageMat (cube y j) (countK ω j b)) + H) (sigmaBar M l) ≤
        C * (T ^ 4 * γ * (3 : ℝ) ^ (5 / 1024 * ((r : ℝ) - j))) := by
  obtain ⟨Cr, γr, hCr, hγr, -, hr⟩ := Prelim.pre_count_diffusivity d cstar hcstar
  obtain ⟨Cs, γs, hCs, hγs, hγs', hs⟩ := exists_ratio_le d cstar hcstar
  have hsd := Real.sqrt_nonneg (d : ℝ)
  set K₀ : ℝ := 108 * Cr + Cs + Cr * (9 * (4098 + 3 * Real.sqrt d)) with hK₀
  have hK₁ : 1 ≤ K₀ := by
    have : 0 ≤ Cr * (9 * (4098 + 3 * Real.sqrt d)) := by positivity
    rw [hK₀]; linarith only [this, hCr, hCs]
  obtain ⟨C, hC, hmain⟩ := exists_coarseJ_shift_le d hd K₀ hK₁
  refine ⟨C, min γr γs, hC, lt_min hγr hγs, (min_le_right _ _).trans hγs', ?_⟩
  intro γ M hM hγ₀ T hT hTγ ω y j l r b hjl hlr hjr hsub hE hZ H hH hHn
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ' : γ ≤ 1 / 4096 := hγ₀.trans ((min_le_right _ _).trans hγs')
  have hinv := (hr γ M hM (hγ₀.trans (min_le_left _ _)) j r hjr).1
  obtain ⟨hσσ, hratio⟩ := hs γ M hM (hγ₀.trans (min_le_right _ _)) j l r hjl hlr hjr
  have hσ : 0 < sigmaBar M (j - 2) := (Annealed.sigmaBar M _).2
  have hσ' : 0 < sigmaBar M l := (Annealed.sigmaBar M _).2
  set g : ℝ := (r : ℝ) - j with hg'
  have hg : 0 ≤ g := sub_nonneg.2 (Int.cast_le.2 hjr)
  set F : ℝ := (3 : ℝ) ^ (g / 2048) with hFdef
  have hF : 1 ≤ F := Real.one_le_rpow (by norm_num) (by positivity)
  have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  set α := Real.sqrt γ
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hα1 : α ≤ 1 := Real.sqrt_le_one.2 (hγ'.trans (by norm_num))
  set P : ℝ := Real.sqrt T * F with hP'
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hsT hF
  -- the error of `a_{j-2}`
  have hEu : homogErrorS (1 / 256) 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2)) ≤
      α * P := by
    have h1 := homogErrorS_antitone (s := 1 / 256) (t := qibS) (by norm_num [qibS])
      (by norm_num [qibS]) 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2))
    refine h1.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hE.trans_eq ?_))
    have hF2 : F ^ 2 = (3 : ℝ) ^ (qibS * g) := by
      rw [hFdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      norm_num [qibS]; ring
    rw [hP', mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (by linarith), hF2]
    ring
  -- the shells
  set ζs : ℝ := Real.sqrt T * (3 : ℝ) ^ (qibS * (g + 1) / 2) with hζsdef
  have hζP : ζs ≤ 3 * P := by
    have : (3 : ℝ) ^ (qibS * (g + 1) / 2) ≤ 3 * F := by
      calc (3 : ℝ) ^ (qibS * (g + 1) / 2) ≤ (3 : ℝ) ^ (1 + g / 2048) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [qibS]; linarith)
        _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    calc ζs ≤ Real.sqrt T * (3 * F) := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := by rw [hP']; ring
  have hζs : ∀ k : ℤ, j - 1 ≤ k → qibZetaBound T r k ≤ ζs := fun k hk ↦ qibZetaBound_le hk hjr
  have hSkew := qibackA_K_size (γ := γ) (ζs := ζs) (σ := sigmaBar M (j - 2)) (Cσ := Cr) hγ.le
    (hγ'.trans (by norm_num)) (by linarith only [hCr]) ω (y := y) (l' := j) (r := r) (m := b)
    (by positivity) (fun k ↦ by unfold qibZetaBound; positivity) hζs hsub hZ hσ hinv
  have hB : (skewSize (sigmaBar M (j - 2)) j (cube y j) (countK ω j b)).toReal ≤ K₀ * (α * P) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hSkew).trans ?_
    calc 36 * (Cr * α * ζs) ≤ 36 * (Cr * α * (3 * P)) := by gcongr
      _ = 108 * Cr * (α * P) := by ring
      _ ≤ K₀ * (α * P) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ Cr * (9 * (4098 + 3 * Real.sqrt d)) := by positivity
        rw [hK₀]; linarith only [this, hCs]
  -- the constant matrix and the comparators
  have hHb : (sigmaBar M (j - 2))⁻¹ * matrixOperatorNorm H ≤
      Cr * (9 * (4098 + 3 * Real.sqrt d)) * (α * P * F) := by
    rw [← matrixNorm_eq_matrixOperatorNorm]
    have hex := shift_exponent hg hγ' (c := 2 + 3 * Real.sqrt d) (by positivity)
    have hpow : (3 : ℝ) ^ (γ * g) ≤ (3 : ℝ) ^ (γ * (g + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hγ])
    calc _ ≤ Cr * α * ζs * (3 : ℝ) ^ (γ * g) * (g + 2 + 3 * Real.sqrt d) :=
          hHn Cr (by linarith only [hCr]) hinv
      _ = Cr * α * ζs * ((3 : ℝ) ^ (γ * g) * (g + (2 + 3 * Real.sqrt d))) := by ring
      _ ≤ Cr * α * (3 * P) * ((3 : ℝ) ^ (γ * (g + 2)) * (g + (2 + 3 * Real.sqrt d))) := by
          gcongr
      _ ≤ Cr * α * (3 * P) * (3 * (4096 + (2 + 3 * Real.sqrt d)) * F) := by gcongr
      _ = _ := by ring
  have hY : |sigmaBar M l / sigmaBar M (j - 2) - 1| +
      (sigmaBar M (j - 2))⁻¹ * matrixOperatorNorm H ≤ K₀ * (α * P * F) := by
    have h1 : α * F ≤ α * P * F :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα0 hP) (by positivity)
    have h2 : Cs * (α * F) ≤ Cs * (α * P * F) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ 108 * Cr * (α * P * F) := by positivity
    calc _ ≤ Cs * (α * P * F) + Cr * (9 * (4098 + 3 * Real.sqrt d)) * (α * P * F) :=
          add_le_add (hratio.trans h2) hHb
      _ ≤ K₀ * (α * P * F) := by rw [hK₀]; linarith only [h3]
  have hbdd : Bornology.IsBounded (cube y j) := by
    rw [← compare_rotCube_one]
    exact (rotCube_isDomain (one_mem _) y j).2.1
  refine (hmain (coeffField_isUniformlyElliptic M.nu_pos (j - 2) ω hbdd)
    (isSkewW2Infty_countK ω j b y j) hH hσ hσ' hσσ hα0 hα1 hP hF hEu hB hY).trans_eq ?_
  have hF10 : F ^ 10 = (3 : ℝ) ^ (5 / 1024 * g) := by
    rw [hFdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  have hT4 : Real.sqrt T ^ 8 = T ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  calc C * (α * (P ^ 4 * F)) ^ 2 = C * (Real.sqrt T ^ 8 * α ^ 2 * F ^ 10) := by rw [hP']; ring
    _ = _ := by rw [hT4, hF10, Real.sq_sqrt hγ.le]

/-- **The response of the full field** `ã = a_m - (k_m - k_r)_{□_r}` on a cube of `□_r`. -/
theorem exists_coarseJ_tilde_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4096 ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ω : ℤ → ShellField d,
      Cutoff.LowerTailGood ω → ∀ (y : Vec d) (j r m : ℤ), j ≤ r → r ≤ m → cube y j ⊆ cube 0 r →
      homogErrorS qibS 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2)) ^ 2 ≤
        T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) →
      (∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k)) →
      coarseJ (cube y j) (qibTilde M.nu ω m r) (sigmaBar M r) ≤
        C * (T ^ 4 * γ * (3 : ℝ) ^ (5 / 1024 * ((r : ℝ) - j))) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', h⟩ := exists_coarseJ_add_shells_le d hd cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ M hM hγ T hT hTγ ω hω y j r m hjr hrm hsub hE hZ
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have heq : qibTilde M.nu ω m r = fun z ↦ coeffField M.nu (j - 2) ω z +
      (countK ω j m z - volumeAverageMat (cube y j) (countK ω j m)) +
        countH ω (cube y j) (cube 0 r) j r m :=
    funext (coeffField_sub_average_eq hω M.nu (by lia) hrm 0 y r j)
  rw [heq]
  refine h γ M hM hγ T hT hTγ ω y j r r m (by lia) le_rfl hjr hsub hE hZ _
    (matTranspose_countH ..) fun c hc hinv ↦ ?_
  exact qibackA_H_size hγp.le ((hγ.trans hγ₀').trans (by norm_num)) hc ω (by positivity)
    (fun k ↦ by unfold qibZetaBound; positivity) (fun k hk ↦ qibZetaBound_le hk hjr) hjr hrm
    hsub hZ hinv

/-- The mean over the cube of the shells `j - 1 ≤ k ≤ b` is of the size of `H_Q`. -/
private theorem countH_cutoff_size {γ T c σ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hc : 0 ≤ c)
    (ω : ℤ → ShellField d) {y : Vec d} {j b r : ℤ} (hjr : j ≤ r) (hbr : b ≤ r)
    (hsub : cube y j ⊆ cube 0 r)
    (hZ : ∀ k ≤ b, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k))
    (hσ : σ⁻¹ ≤ c * Real.sqrt γ * (3 : ℝ) ^ (-(γ * j))) :
    σ⁻¹ * matrixNorm (countH ω (cube y j) (cube 0 r) j b b) ≤
      c * Real.sqrt γ * (Real.sqrt T * (3 : ℝ) ^ (qibS * ((r : ℝ) - j + 1) / 2)) *
        (3 : ℝ) ^ (γ * ((r : ℝ) - j)) * (((r : ℝ) - j) + 2 + 3 * Real.sqrt d) := by
  -- the shells above `b` are replaced by the zero shell
  set ω' : ℤ → ShellField d := fun k ↦ if k ≤ b then ω k else zeroShell with hω'
  have hHeq : countH ω (cube y j) (cube 0 r) j b b = countH ω' (cube y j) (cube 0 r) j r r := by
    simp only [countH, Finset.Ioc_self, Finset.sum_empty, add_zero]
    refine Finset.sum_subset_zero_on_sdiff (Finset.Ioc_subset_Ioc_right hbr) (fun k hk ↦ ?_)
      fun k hk ↦ ?_
    · have hk' : ¬ k ≤ b := fun h ↦ (Finset.mem_sdiff.1 hk).2
        (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 (Finset.mem_sdiff.1 hk).1).1, h⟩)
      simp only [hω', hk', ite_false]
      ext p q
      simp [volumeAverageMat, volumeAverage, zeroShell]
    · simp only [hω', (Finset.mem_Ioc.1 hk).2, ite_true]
  rw [hHeq]
  refine qibackA_H_size hγ0 hγ hc ω' (by positivity)
    (fun k ↦ by unfold qibZetaBound; positivity) (fun k hk ↦ qibZetaBound_le hk hjr) hjr le_rfl
    hsub (fun k _ ↦ ?_) hσ
  by_cases hk : k ≤ b
  · simp only [hω', hk, ite_true]
    exact hZ k hk
  · simp only [hω', hk, ite_false]
    refine iSup₂_le fun z _ ↦ ?_
    have h0 : countShellSize γ k (zeroShell : ShellField d) z = 0 := by
      have h1 : (zeroShell : ShellField d) z = 0 := rfl
      have h2 : ShellField.deriv (zeroShell : ShellField d) z = 0 := rfl
      have h3 : ShellField.secondDeriv (zeroShell : ShellField d) z = 0 := rfl
      have h4 : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
        le_antisymm Provider.Stream.matrixDerivativeNorm_zero_le
          (ShellField.matrixDerivativeNorm_nonneg _)
      have h5 : ShellField.matrixSecondDerivativeNorm (0 : ShellField.MatrixSecondDerivative d) = 0 :=
        le_antisymm Provider.Stream.matrixSecondDerivativeNorm_zero_le
          (ShellField.matrixSecondDerivativeNorm_nonneg _)
      simp [countShellSize, h1, h2, h3, h4, h5]
    rw [h0, ENNReal.ofReal_zero]
    exact zero_le

/-- **The response of the cutoff field** `a_b`, `j - 2 ≤ b ≤ r`, on a cube of `□_r`. -/
theorem exists_coarseJ_cutoff_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4096 ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ T : ℝ, 1 ≤ T → T * γ ≤ 1 → ∀ ω : ℤ → ShellField d,
      Cutoff.LowerTailGood ω → ∀ (y : Vec d) (j b r : ℤ), j - 2 ≤ b → b ≤ r → j ≤ r →
      cube y j ⊆ cube 0 r →
      homogErrorS qibS 1 y j (coeffField M.nu (j - 2) ω) (sigmaBar M (j - 2)) ^ 2 ≤
        T * γ * (3 : ℝ) ^ (qibS * ((r : ℝ) - j)) →
      (∀ k ≤ b, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (qibZetaBound T r k)) →
      coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) ≤
        C * (T ^ 4 * γ * (3 : ℝ) ^ (5 / 1024 * ((r : ℝ) - j))) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', h⟩ := exists_coarseJ_add_shells_le d hd cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ M hM hγ T hT hTγ ω hω y j b r hjb hbr hjr hsub hE hZ
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have heq : (coeffField M.nu b ω : CoeffField d) = fun z ↦ coeffField M.nu (j - 2) ω z +
      (countK ω j b z - volumeAverageMat (cube y j) (countK ω j b)) +
        countH ω (cube y j) (cube 0 r) j b b := by
    funext z
    rw [← coeffField_sub_average_eq hω M.nu hjb le_rfl 0 y r j z]
    simp only [sub_self]
    ext p q
    simp [volumeAverageMat, volumeAverage]
  rw [heq]
  exact h γ M hM hγ T hT hTγ ω y j b r b hjb hbr hjr hsub hE hZ _ (matTranspose_countH ..)
    fun c hc hinv ↦ countH_cutoff_size hγp.le ((hγ.trans hγ₀').trans (by norm_num)) hc ω hjr hbr
      hsub hZ hinv

end QuenchedIntermittency.OrderTiltEvent
