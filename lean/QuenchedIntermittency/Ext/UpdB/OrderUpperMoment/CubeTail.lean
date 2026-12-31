module

public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Responses
public import AnomalousScaling.Prelim.HomogModel.Observables
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.CubeSplit
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.HomogModel.ResponseTail
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.ColumnTail

/-! # The tails of the variables of one Whitney cube

Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The squared error of a cube at the
cutoff two scales below its side, together with the responses at all cutoffs at least two scales
below, is the sum of a variable of size `C γ` with an exponential tail and of a variable of
exponentially small size `exp(-1/(Cγ))` with a stretched exponential tail. The responses at the
cutoffs at least `L_h` scales below, `L_h ≥ C_hom |log ε|`, have the same decomposition with the
additional factor `ε` in the first variable. Finitely many levels are bounded by the squared errors
of the subcubes of the size of the cutoff.
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {d : ℕ} [NeZero d]

/-- Sums of squared errors at the matching cutoff over at most `N` cubes of equal side. -/
private theorem exists_errorSq_sum_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (N : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (b : ℤ) {κ : Type} (F : Finset κ) (c : κ → Vec d), F.card ≤ N →
          ∃ U V : (ℤ → ShellField d) → ℝ, Measurable U ∧ Measurable V ∧
            (∀ᵐ ω ∂M.P.toMeasure, ∑ z ∈ F, homogErrorS (1 / 1024) 1 (c z) b
              (coeffField M.nu b ω) (sigmaBar M b) ^ 2 ≤ U ω + V ω) ∧
            IsBigOWith M.P.toMeasure (gammaSigma 1) U (C * γ) ∧
            IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) V (C * Real.exp (-1 / (C * γ))) := by
  obtain ⟨A, γ₀, hA, hγ₀, h⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨B₁, hB₁, hs₁⟩ := exists_sum_isBigOWith 1 one_pos N
  obtain ⟨B₂, hB₂, hs₂⟩ := exists_sum_isBigOWith (1 / 4) (by norm_num) N
  have hA0 := zero_lt_one.trans_le hA
  have hB₁0 := zero_lt_one.trans_le hB₁
  have hB₂0 := zero_lt_one.trans_le hB₂
  let C := max A (max (2 * B₁ * (A * 1024) ^ 2) (2 * B₂))
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C, min γ₀ (1 / 8192), hC, lt_min hγ₀.1 (by norm_num), ?_⟩
  intro γ M hM hR hγ b κ F c hF
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 := hγ.trans (min_le_right _ _)
  have h1 (z : κ) := (h γ M hM hR (hγ.trans (min_le_left _ _)) b (1 / 1024)
    ⟨by linarith only [hγ1], by norm_num⟩ 1 (one_mem _) (c z)).1
  choose Y Z hY hZ hle hYt hZt using h1
  let e := Real.exp (-1 / (A * γ))
  have he : e ^ 2 ≤ Real.exp (-1 / (C * γ)) := by
    dsimp only [e]
    rw [← Real.exp_nat_mul, Real.exp_le_exp, neg_div, neg_div, mul_neg, neg_le_neg_iff]
    have h2 : 1 / (C * γ) ≤ 1 / (A * γ) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ0.le)
    have h3 : 0 ≤ 1 / (A * γ) := by positivity
    push_cast
    linarith only [h2, h3]
  refine ⟨fun ω ↦ 2 * ∑ z ∈ F, max 0 (Y z ω) ^ 2, fun ω ↦ 2 * ∑ z ∈ F, max 0 (Z z ω) ^ 2,
    (Finset.measurable_fun_sum _ fun z _ ↦
      (measurable_const.max (hY z)).pow_const 2).const_mul 2,
    (Finset.measurable_fun_sum _ fun z _ ↦
      (measurable_const.max (hZ z)).pow_const 2).const_mul 2, ?_, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ z ∈ F, homogErrorS (1 / 1024) 1 (c z) b
        (coeffField M.nu b ω) (sigmaBar M b) ≤ Y z ω + Z z ω :=
      (ae_ball_iff F.countable_toSet).2 fun z _ ↦ hle z
    filter_upwards [hall] with ω hω
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have h2 : homogErrorS (1 / 1024) 1 (c z) b (coeffField M.nu b ω) (sigmaBar M b) ≤
        max 0 (Y z ω) + max 0 (Z z ω) :=
      (hω z hz).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    refine (pow_le_pow_left₀ (homogErrorS_nonneg (by norm_num) _ _ _ _ _) h2 2).trans ?_
    linarith only [sq_nonneg (max 0 (Y z ω) - max 0 (Z z ω))]
  · refine ((hs₁ M.P.toMeasure F (fun z ω ↦ max 0 (Y z ω) ^ 2) ((A * (1 / 1024)⁻¹ * √γ) ^ 2)
      (by positivity) hF fun z _ ↦ isBigOWith_sq (by positivity)
        (by rw [mul_one]; exact hYt z)).const_mul zero_le_two).mono_scale ?_
    rw [mul_pow, Real.sq_sqrt hγ0.le]
    calc _ = 2 * B₁ * (A * 1024) ^ 2 * γ := by ring
      _ ≤ C * γ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hγ0.le
  · refine ((hs₂ M.P.toMeasure F (fun z ω ↦ max 0 (Z z ω) ^ 2) (e ^ 2)
      (by positivity) hF fun z _ ↦ isBigOWith_sq (Real.exp_pos _)
        (by rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]; exact hZt z)).const_mul
          zero_le_two).mono_scale ?_
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) he (by positivity) hC0.le

/-- The response of a cube is at most the sum of the squared errors of its subcubes. -/
private theorem coarseJ_le_sum_errorSq (M : ABKModel d) (b j : ℤ) (n : ℕ) (hb : b = j - n)
    (y : Vec d) : ∃ F : Finset (Fin d → ℤ), F.card = 3 ^ (d * n) ∧ ∀ ω : ℤ → ShellField d,
      coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) ≤
        ∑ z ∈ F, homogErrorS (1 / 1024) 1 (y + (3 : ℝ) ^ b • fun i ↦ (z i : ℝ)) b
          (coeffField M.nu b ω) (sigmaBar M b) ^ 2 := by
  classical
  have hfin := finite_cellIndex d b j
  refine ⟨hfin.toFinset, ?_, fun ω ↦ ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by lia)]
    congr 2
    lia
  have hσ : 0 < sigmaBar M b := (Annealed.sigmaBar M b).2
  let e (z : Fin d → ℤ) := homogErrorS (1 / 1024) 1 (y + (3 : ℝ) ^ b • fun i ↦ (z i : ℝ)) b
          (coeffField M.nu b ω) (sigmaBar M b) ^ 2
  have hE (x : Vec d) (k : ℤ) := coeffField_isUniformlyElliptic M.nu_pos b ω
    (rotCube_isDomain (one_mem _ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ) x k).2.1
  have hT : (triadicSubcubes (1 : Mat d) y j b).Finite :=
    (hfin.image fun z ↦ rotCube 1 (y + (3 : ℝ) ^ b • fun i ↦ (z i : ℝ)) b).subset
      fun _ ⟨z, hz, h⟩ ↦ ⟨z, hz, h.symm⟩
  have h1 := coarseJ_rotCube_le_average (one_mem _) (hE y j) hσ n
  rw [compare_rotCube_one, ← hb, finsum_mem_eq_finite_toFinset_sum _ hT] at h1
  have hch : ∀ Q ∈ hT.toFinset, ∃ z ∈ hfin.toFinset,
      Q = rotCube 1 (y + (3 : ℝ) ^ b • fun i ↦ (z i : ℝ)) b := fun Q hQ ↦ by
    obtain ⟨z, hz, h⟩ := hT.mem_toFinset.1 hQ
    exact ⟨z, hfin.mem_toFinset.2 hz, h⟩
  choose! f hf hfQ using hch
  have h2 : ∑ Q ∈ hT.toFinset, coarseJ Q (coeffField M.nu b ω) (sigmaBar M b) ≤
      ∑ z ∈ hfin.toFinset, e z := by
    calc _ ≤ ∑ Q ∈ hT.toFinset, e (f Q) := Finset.sum_le_sum fun Q hQ ↦ by
          conv_lhs => rw [hfQ Q hQ]
          exact coarseJ_le_homogErrorS_sq (one_mem _) (hE _ b) (by norm_num) hσ
      _ = ∑ z ∈ hT.toFinset.image f, e z := (Finset.sum_image fun Q hQ Q' hQ' h ↦ by
          rw [hfQ Q hQ, hfQ Q' hQ', h]).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hf)
          fun _ _ _ ↦ sq_nonneg _
  refine h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans (div_le_self ?_ ?_))
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact one_le_pow₀ (by norm_num)

/-- The responses of a cube at the cutoffs at least `L ≥ C_hom |log ε|` scales below its side. -/
theorem exists_cutoffResponse_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C Chom γ₀ : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ L : ℤ, Chom * |Real.log ε| ≤ L →
          ∀ (k : ℤ) (y : Vec d), ∃ U V : (ℤ → ShellField d) → ℝ, Measurable U ∧ Measurable V ∧
            (∀ᵐ ω ∂M.P.toMeasure,
              cutoffResponse M L k y ω ≤ ENNReal.ofReal (U ω) + ENNReal.ofReal (V ω)) ∧
            IsBigOWith M.P.toMeasure (gammaSigma 1) U (C * ε * γ) ∧
            IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) V (C * Real.exp (-1 / (C * γ))) := by
  obtain ⟨C, Chom, γ₀, hC, hChom, hγ₀, h⟩ := Prelim.homog_coarseJ_sup_tail d cstar hcstar
  refine ⟨C, Chom, γ₀, hC, hChom, hγ₀.1, fun γ M hM hR hγ ε hε hγε L hL k y ↦ ?_⟩
  obtain ⟨Y, Z, hY, hZ, hle, hYt, hZt⟩ := h γ M hM hR hγ k ε hε hγε 1 (one_mem _) y
  have hC0 := zero_le_one.trans hC
  refine ⟨Y, Z, hY, hZ, ?_, hYt, hZt.mono_scale (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC0 (hε.2.trans (by norm_num))) (Real.exp_pos _).le)⟩
  filter_upwards [hle] with ω hω
  refine iSup₂_le fun b hb ↦ (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  have hb' : (b : ℝ) ≤ k - L := by exact_mod_cast hb
  have h2 := hω b (by linarith only [hb', hL])
  rwa [compare_rotCube_one] at h2

/-- The squared error of a cube at the cutoff two scales below, and all responses at the cutoffs at
least two scales below. -/
theorem exists_cubeVariable_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (k : ℤ) (y : Vec d), ∃ U V : (ℤ → ShellField d) → ℝ, Measurable U ∧ Measurable V ∧
          (∀ᵐ ω ∂M.P.toMeasure,
            ENNReal.ofReal (homogErrorS (1 / 1024) 1 y k (coeffField M.nu (k - 2) ω)
              (sigmaBar M (k - 2)) ^ 2) + cutoffResponse M 2 k y ω ≤
                ENNReal.ofReal (U ω) + ENNReal.ofReal (V ω)) ∧
          IsBigOWith M.P.toMeasure (gammaSigma 1) U (C * γ) ∧
          IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) V (C * Real.exp (-1 / (C * γ))) := by
  obtain ⟨A, Chom, γ₁, hA, -, hγ₁, h₁⟩ := exists_cutoffResponse_tail d cstar hcstar
  let N := ⌈Chom * |Real.log (1 / 2)|⌉₊
  obtain ⟨B, γ₂, hB, hγ₂, h₂⟩ := exists_errorSq_sum_tail d cstar hcstar ((3 ^ d) ^ (N + 2))
  obtain ⟨K₁, hK₁, hs₁⟩ := exists_sum_isBigOWith 1 one_pos (N + 2)
  obtain ⟨K₂, hK₂, hs₂⟩ := exists_sum_isBigOWith (1 / 4) (by norm_num) (N + 2)
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hK₁0 := zero_lt_one.trans_le hK₁
  have hK₂0 := zero_lt_one.trans_le hK₂
  let D := max A (2 * B)
  have hD : 1 ≤ D := hA.trans (le_max_left _ _)
  have hD0 := zero_lt_one.trans_le hD
  have hBD : B ≤ D := (le_mul_of_one_le_left hB0.le one_le_two).trans (le_max_right _ _)
  let C := max K₁ K₂ * D
  have hKC₁ : K₁ * D ≤ C := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0.le
  have hKC₂ : K₂ * D ≤ C := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0.le
  have hDC : D ≤ C := (le_mul_of_one_le_left hD0.le hK₁).trans hKC₁
  have hC : 1 ≤ C := hD.trans hDC
  refine ⟨C, min (min γ₁ γ₂) (1 / 2 / A), hC, lt_min (lt_min hγ₁ hγ₂) (by positivity), ?_⟩
  intro γ M hM hR hγ k y
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let t := D * Real.exp (-1 / (D * γ))
  have hexp {a : ℝ} (ha : 0 < a) (haD : a ≤ D) :
      Real.exp (-1 / (a * γ)) ≤ Real.exp (-1 / (D * γ)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right haD hγ0.le)
  let E (ω : ℤ → ShellField d) := homogErrorS (1 / 1024) 1 y k (coeffField M.nu (k - 2) ω)
    (sigmaBar M (k - 2)) ^ 2
  let X (i : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    if i = 0 then cutoffResponse M N k y ω else if i = 1 then ENNReal.ofReal (E ω) else
      ENNReal.ofReal (coarseJ (cube y k) (coeffField M.nu (k - (i - 2 : ℕ)) ω)
        (sigmaBar M (k - (i - 2 : ℕ))))
  have hγ₂' : γ ≤ γ₂ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hX (i : ℕ) (hi : i ∈ Finset.range (N + 2)) : ∃ U V : (ℤ → ShellField d) → ℝ,
      Measurable U ∧ Measurable V ∧
      (∀ᵐ ω ∂M.P.toMeasure, X i ω ≤ ENNReal.ofReal (U ω) + ENNReal.ofReal (V ω)) ∧
      IsBigOWith M.P.toMeasure (gammaSigma 1) U (D * γ) ∧
      IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) V t := by
    have hi' := Finset.mem_range.1 hi
    match i, hi' with
    | 0, _ =>
      obtain ⟨U, V, hU, hV, hle, hUt, hVt⟩ := h₁ γ M hM hR
        (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) (1 / 2) ⟨by norm_num, le_rfl⟩
        (hγ.trans (min_le_right _ _)) N (by exact_mod_cast Nat.le_ceil _) k y
      refine ⟨U, V, hU, hV, hle, hUt.mono_scale (mul_le_mul_of_nonneg_right ?_ hγ0.le),
        hVt.mono_scale (mul_le_mul (le_max_left _ _) (hexp hA0 (le_max_left _ _))
          (Real.exp_pos _).le hD0.le)⟩
      exact (mul_le_of_le_one_right hA0.le (by norm_num)).trans (le_max_left _ _)
    | 1, _ =>
      let F := descendantsAtScale (originCube d k) (k - 2)
      have hF : F.card ≤ (3 ^ d) ^ (N + 2) := by
        dsimp only [F]
        rw [descendantsAtScale_eq_descendantsAtDepth _ (show k - 2 ≤ (originCube d k).scale from
          (by lia : k - 2 ≤ k)), descendantsAtDepth_card]
        refine Nat.pow_le_pow_right (by positivity) ?_
        change (k - (k - 2)).toNat ≤ N + 2
        lia
      obtain ⟨U, V, hU, hV, hle, hUt, hVt⟩ := h₂ γ M hM hR hγ₂' (k - 2) F
        (fun P ↦ y + triadicCubeShift P) hF
      refine ⟨fun ω ↦ 2 * U ω, fun ω ↦ 2 * V ω, hU.const_mul 2, hV.const_mul 2, ?_,
        (hUt.const_mul zero_le_two).mono_scale ?_, (hVt.const_mul zero_le_two).mono_scale ?_⟩
      · filter_upwards [hle] with ω hω
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        rw [← mul_add]
        exact (pre_count_cube_error_sq_le_two_generations (one_mem _)
          (coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain (one_mem _) y k).2.1)
          (by norm_num) (Annealed.sigmaBar M (k - 2)).2).trans
            (mul_le_mul_of_nonneg_left hω zero_le_two)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hγ0.le
      · rw [← mul_assoc]
        exact mul_le_mul (le_max_right _ _) (hexp hB0 hBD) (Real.exp_pos _).le hD0.le
    | n + 2, hn =>
      obtain ⟨F, hF, hle'⟩ := coarseJ_le_sum_errorSq M (k - n) k n rfl y
      obtain ⟨U, V, hU, hV, hle, hUt, hVt⟩ := h₂ γ M hM hR hγ₂' (k - n) F
        (fun z ↦ y + (3 : ℝ) ^ (k - n : ℤ) • fun i ↦ (z i : ℝ)) (by
          rw [hF, pow_mul]
          exact Nat.pow_le_pow_right (by positivity) (by lia))
      refine ⟨U, V, hU, hV, ?_, hUt.mono_scale (mul_le_mul_of_nonneg_right hBD hγ0.le),
        hVt.mono_scale (mul_le_mul hBD (hexp hB0 hBD) (Real.exp_pos _).le hD0.le)⟩
      filter_upwards [hle] with ω hω
      exact (ENNReal.ofReal_le_ofReal ((hle' ω).trans hω)).trans ENNReal.ofReal_add_le
  choose! U V hU hV hle hUt hVt using hX
  have hpos {f : (ℤ → ShellField d) → ℝ} {β σ : ℝ} (hσ : 0 ≤ σ)
      (hf : IsBigOWith M.P.toMeasure (gammaSigma β) f σ) :
      IsBigOWith M.P.toMeasure (gammaSigma β) (fun ω ↦ max 0 (f ω)) σ := by
    intro u hu
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hf hu)
    have h3 : σ * u < max 0 (f ω) := hω
    exact (lt_max_iff.1 h3).resolve_left (not_lt.2 (mul_nonneg hσ (zero_le_one.trans hu)))
  refine ⟨fun ω ↦ ∑ i ∈ Finset.range (N + 2), max 0 (U i ω),
    fun ω ↦ ∑ i ∈ Finset.range (N + 2), max 0 (V i ω),
    Finset.measurable_fun_sum _ fun i hi ↦ measurable_const.max (hU i hi),
    Finset.measurable_fun_sum _ fun i hi ↦ measurable_const.max (hV i hi), ?_,
    (hs₁ _ _ (fun i ω ↦ max 0 (U i ω)) _ (mul_pos hD0 hγ0) (Finset.card_range _).le
      fun i hi ↦ hpos (by positivity) (hUt i hi)).mono_scale ?_,
    (hs₂ _ _ (fun i ω ↦ max 0 (V i ω)) t (by positivity) (Finset.card_range _).le
      fun i hi ↦ hpos (by positivity) (hVt i hi)).mono_scale ?_⟩
  · have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ i ∈ Finset.range (N + 2),
        X i ω ≤ ENNReal.ofReal (U i ω) + ENNReal.ofReal (V i ω) :=
      (ae_ball_iff (Finset.range (N + 2)).countable_toSet).2 hle
    filter_upwards [hall] with ω hω
    have h3 : ENNReal.ofReal (E ω) + cutoffResponse M 2 k y ω ≤
        ∑ i ∈ Finset.range (N + 2), X i ω := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', add_right_comm, add_comm]
      refine add_le_add ?_ le_rfl
      refine iSup₂_le fun b hb ↦ ?_
      by_cases hbN : b ≤ k - N
      · exact (le_iSup₂ (f := fun (b : ℤ) (_ : b ≤ k - N) ↦ ENNReal.ofReal
          (coarseJ (cube y k) (coeffField M.nu b ω) (sigmaBar M b))) b hbN).trans le_add_self
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - b by lia)
        obtain rfl : b = k - n := by lia
        exact (Finset.single_le_sum (f := fun n ↦ X (n + 1 + 1) ω) (fun _ _ ↦ zero_le)
          (Finset.mem_range.2 (show n < N by lia))).trans le_self_add
    refine h3.trans ((Finset.sum_le_sum hω).trans_eq ?_)
    rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _]
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKC₁ hγ0.le
  · rw [← mul_assoc]
    refine mul_le_mul hKC₂ ?_ (Real.exp_pos _).le (zero_le_one.trans hC)
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hDC hγ0.le)

end QuenchedIntermittency.OrderMoment
