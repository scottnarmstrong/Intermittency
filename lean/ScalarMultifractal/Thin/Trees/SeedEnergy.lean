module

public import ScalarMultifractal.Thin.Block.Main
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Exponents.Second.Sol
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Solution
import ScalarMultifractal.Thin.Trees.Slope

/-! # A seed in the energy (Lemma 9.9, Step 3)

Source: `sections/09-thin.tex:108`. Let the cell `A = x + □_l` pass the tests `(b', t')` with
`y_{V'_A} ≤ K₀ y_A`. For each cube `R ⊆ A` of scale `l - b - 4` with `e(R; 0) ≤ 1`, `y_R ≥ c₃ y_A`,
where `c₃` depends only on the data and `K₀`; the depth `b'` and the threshold `t'` depend on `b`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The arithmetic of one component. -/
private theorem slope_sq_le {z m e A C ρ N : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A)
    (h : z ≤ 14 * (m + A * e)) (he : e ≤ C * ρ * N) :
    z ^ 2 ≤ 392 * m ^ 2 + 392 * (A * C * ρ) ^ 2 * N ^ 2 := by
  have h1 : z ≤ 14 * (m + A * (C * ρ * N)) := h.trans (by gcongr)
  have h2 := pow_le_pow_left₀ hz h1 2
  nlinarith only [h2, sq_nonneg (m - A * (C * ρ * N))]

/-- **The seed step for a family of solutions.** -/
private theorem exists_seed_energyOn (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    ∃ (c₃ Cexc : ℝ), 0 < c₃ ∧ 0 < Cexc ∧ ∀ b : ℕ, ∃ (b₁ : ℕ) (t₁ : ℝ), t₁ ∈ Set.Ioc 0 1 ∧
    ∀ (b' : ℕ) (t' : ℝ), b₁ ≤ b' → t' ∈ Set.Ioc 0 t₁ → Cexc * b' * t' ≤ 1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d), PassesTests γ M b' t' x l ω →
    ∀ (ι : Type) [Fintype ι] (w : ι → H1Function (cube x (l + 2 + b'))),
      (∀ a, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (l + 2 + b')) (w a) 0) →
      energyOn M.nu (cube x (l + 2 + b')) (fun a ↦ (w a).grad) ≤
        K₀ * energyOn M.nu (cube x l) (fun a ↦ (w a).grad) →
    ∀ y : Vec d, cube y (l - b - 4) ⊆ cube x l → cubeError M 0 y (l - b - 4) (1 / 32) ω ≤ 1 →
      c₃ * energyOn M.nu (cube x l) (fun a ↦ (w a).grad) ≤
        energyOn M.nu (cube y (l - b - 4)) fun a ↦ (w a).grad := by
  obtain ⟨-, εs, C', Cch, -, hεs, hC', hCch, H⟩ := exists_localComparison_solution d hd
  obtain ⟨Cc, γ₁, hCc, hγ₁, H⟩ := H cstar hc
  obtain ⟨CP, Ce, hCP, hCe, HP⟩ := exists_cell_comparison d hd cstar hc
  obtain ⟨b₀, t₀, γ₂, hb₀, ht₀, hγ₂, HP⟩ := HP K₀ (1 / 4) hK₀ ⟨by norm_num, le_rfl⟩
  obtain ⟨C₁, hC₁, HO⟩ := exists_oscillation_besov_le_energy d
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₃, hγ₃, hdiff⟩ := hdiff cstar hc.1
  have hcP := cP_pos d
  refine ⟨cP d / (784 * 6 * C₁), Ce + 2 * C' * Cch, by positivity, by positivity, fun b ↦ ?_⟩
  set A : ℝ := (3 : ℝ) ^ ((b : ℤ) + 6) * Real.sqrt (((3 : ℝ) ^ ((b : ℤ) + 6)) ^ d) with hA
  have hA0 : 0 < A := by positivity
  -- the smallness of `3^{-b'/4} + t'`
  set κ : ℝ := cP d / (784 * A ^ 2 * Cc ^ 3 * K₀) with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : ℝ := min 1 κ with hρ
  have hρ0 : 0 < ρ := lt_min one_pos hκ0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hρ0) (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine ⟨max b₀ (4 * m), min (min t₀ εs) (ρ / 2),
    ⟨lt_min (lt_min ht₀.1 hεs.1) (half_pos hρ0), (min_le_left _ _).trans ((min_le_left _ _).trans ht₀.2)⟩,
    fun b' t' hb' ht' hbt ↦ ⟨min (min γ₁ γ₂) (min γ₃ (1 / (b + 6))),
      lt_min (lt_min hγ₁.1 hγ₂.1) (lt_min hγ₃.1 (by positivity)), ?_⟩⟩
  intro γ M hM hγ x l ω hT ι _ w hw hbal y hy he
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have ht2 := ht'.2
  have g1 : t' ≤ t₀ := ht2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : t' ≤ εs := ht2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : t' ≤ ρ / 2 := ht2.trans (min_le_right _ _)
  have hbt0 : 0 ≤ (b' : ℝ) * t' := mul_nonneg (Nat.cast_nonneg _) ht'.1.le
  have hbt1 : Ce * b' * t' ≤ 1 := by
    have : 0 ≤ 2 * C' * Cch * (b' * t') := by positivity
    linarith only [hbt, this]
  have hbt2 : 2 * C' * Cch * b' * t' ≤ 1 := by
    have : 0 ≤ Ce * (b' * t') := by positivity
    linarith only [hbt, this]
  obtain ⟨hV, hl0, he1, he2, hZ⟩ := id hT
  -- the affine minimizers on `W`
  have hWV : cube x (l + 2) ⊆ cube x (l + 2 + b') := TwoLevel.chainA_cube_subset x (by lia)
  have hmin (a : ι) : ∃ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) (w a).toFun c ζ := by
    obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x (l + 2))
      ((w a).restrict (cube_isDomain x (l + 2)).1 hWV).memL2
    exact ⟨c, _, hc⟩
  choose c ζ hcζ using hmin
  obtain ⟨h1, h2, -, -⟩ := HP γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) b' t'
    ((le_max_left _ _).trans hb') ⟨ht'.1, g1⟩ hbt1 x l ω hT ι w hw c ζ hcζ hbal
  set EV := energyOn M.nu (cube x (l + 2 + b')) fun a ↦ (w a).grad
  set EA := energyOn M.nu (cube x l) fun a ↦ (w a).grad
  set r := l - b - 4 with hr
  have hyV : cube y r ⊆ cube x (l + 2 + b') := hy.trans (TwoLevel.chainA_cube_subset x (by lia))
  have hyW : cube y r ⊆ cube x (l + 2) := hy.trans (TwoLevel.chainA_cube_subset x (by lia))
  -- one component
  let osc (a : ι) : ℝ := cubeOscillation (cube y r) r (w a).toFun
  let N (a : ι) : ℝ := cubeOscillation (cube x (l + 2 + b')) (l + 2 + b') (w a).toFun
  have hcomp (a : ι) : vecNormSq (ζ a) ≤
      392 * osc a ^ 2 + 392 * (A * Cc * ((3 : ℝ) ^ (-((b' : ℝ) / 4)) + t')) ^ 2 * N a ^ 2 := by
    obtain ⟨-, -, h3, -⟩ := H γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) b' l
      (by lia) x t' ⟨ht'.1, g2⟩ hbt2 ω he1 he2 (w a) (hw a) (c a) (ζ a) (hcζ a)
    have h4 := vecNorm_slope_le hyW ((w a).memL2.mono_measure (Measure.restrict_mono hWV le_rfl)) (hcζ a)
    rw [show l + 2 - r = (b : ℤ) + 6 by lia] at h4
    rw [← vecNorm_sq_eq_vecNormSq]
    exact slope_sq_le (vecNorm_nonneg _) hA0.le h4 h3
  have hN (a : ι) : sigmaBar M (l + 2) * N a ^ 2 ≤
      Cc * volumeAverage (cube x (l + 2 + b')) fun y ↦ M.nu * vecNormSq ((w a).grad y) :=
    (H γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) b' l
      (by lia) x t' ⟨ht'.1, g2⟩ hbt2 ω he1 he2 (w a) (hw a) (c a) (ζ a) (hcζ a)).1
  have hosc (a : ι) : sigmaBar M (l + 2) * osc a ^ 2 ≤
      6 * C₁ * volumeAverage (cube y r) fun y ↦ M.nu * vecNormSq ((w a).grad y) := by
    have hU := (cube_isDomain y r).1
    have h3 := (HO M ω y r 0 he ((w a).restrict hU hyV)
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hU hyV (hw a))).1
    have h4 : sigmaBar M (l + 2) ≤ 6 * sigmaBar M r := by
      refine ((hdiff γ M hM).2 (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) r (l + 2)
        (by lia)).2.1.trans (mul_le_mul_of_nonneg_right ?_ (hσ _).le)
      have h5 : γ * (((l + 2 : ℤ) : ℝ) - r) ≤ 1 := by
        have h6 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)] at h6
        rw [hr]
        push_cast
        linarith only [h6]
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) h5
      rw [Real.rpow_one] at this
      linarith only [this]
    calc sigmaBar M (l + 2) * osc a ^ 2 ≤ 6 * sigmaBar M r * osc a ^ 2 := by gcongr
      _ = 6 * (sigmaBar M r * osc a ^ 2) := by ring
      _ ≤ 6 * (C₁ * volumeAverage (cube y r) fun y ↦ M.nu * vecNormSq ((w a).grad y)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by ring
  -- the smallness
  set τ : ℝ := (3 : ℝ) ^ (-((b' : ℝ) / 4)) + t' with hτ
  have hτ0 : 0 ≤ τ := add_nonneg (by positivity) ht'.1.le
  have hτρ : τ ≤ ρ := by
    have h3 : (3 : ℝ) ^ (-((b' : ℝ) / 4)) ≤ ρ / 2 := by
      refine le_trans ?_ hm.le
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      have : ((4 * m : ℕ) : ℝ) ≤ b' := by exact_mod_cast (le_max_right _ _).trans hb'
      push_cast at this
      linarith only [this]
    linarith only [h3, g3]
  have hτκ : τ ^ 2 ≤ κ := by
    calc τ ^ 2 ≤ 1 * κ := by
          rw [sq]
          exact mul_le_mul (hτρ.trans (min_le_left _ _)) (hτρ.trans (min_le_right _ _)) hτ0 zero_le_one
      _ = κ := one_mul κ
  have hEV : 0 ≤ EV := energyOn_nonneg M.nu_pos.le _ _
  have hEA : 0 ≤ EA := energyOn_nonneg M.nu_pos.le _ _
  -- the sum over the components
  have hsum : sigmaBar M (l + 2) * slopeSq ζ ≤
      392 * (6 * C₁) * (energyOn M.nu (cube y r) fun a ↦ (w a).grad) + 392 * (A * Cc * τ) ^ 2 * Cc * EV := by
    simp only [slopeSq, energyOn, EV, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h3 := mul_le_mul_of_nonneg_left (hcomp a) (hσ (l + 2)).le
    have h4 := mul_le_mul_of_nonneg_left (hN a) (show 0 ≤ 392 * (A * Cc * τ) ^ 2 by positivity)
    linarith only [h3, h4, hosc a]
  have hsmall : 392 * (A * Cc * τ) ^ 2 * Cc * EV ≤ cP d / 2 * EA := by
    have h3 : 392 * (A * Cc * τ) ^ 2 * Cc * K₀ ≤ cP d / 2 := by
      calc 392 * (A * Cc * τ) ^ 2 * Cc * K₀ = 392 * A ^ 2 * Cc ^ 3 * K₀ * τ ^ 2 := by ring
        _ ≤ 392 * A ^ 2 * Cc ^ 3 * K₀ * κ := by gcongr
        _ = cP d / 2 := by rw [hκ]; field_simp; norm_num
    calc _ ≤ 392 * (A * Cc * τ) ^ 2 * Cc * (K₀ * EA) := by gcongr
      _ = 392 * (A * Cc * τ) ^ 2 * Cc * K₀ * EA := by ring
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h1, hsum, hsmall]

/-- **The seed step (Lemma 9.9, Step 3).** -/
theorem exists_seed_cellEnergy (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {K₀ : ℝ} (hK₀ : 1 ≤ K₀) :
    ∃ (c₃ Cexc : ℝ), 0 < c₃ ∧ 0 < Cexc ∧ ∀ b : ℕ, ∃ (b₁ : ℕ) (t₁ : ℝ), t₁ ∈ Set.Ioc 0 1 ∧
    ∀ (b' : ℕ) (t' : ℝ), b₁ ≤ b' → t' ∈ Set.Ioc 0 t₁ → Cexc * b' * t' ≤ 1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (ι : Type) [Fintype ι] (S₀ : ι → Vec d) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d),
      PassesTests γ M b' t' x l ω →
      cellEnergy M S₀ (cube x (l + 2 + b')) ω ≤ K₀ * cellEnergy M S₀ (cube x l) ω →
    ∀ y : Vec d, cube y (l - b - 4) ⊆ cube x l → cubeError M 0 y (l - b - 4) (1 / 32) ω ≤ 1 →
      c₃ * cellEnergy M S₀ (cube x l) ω ≤ cellEnergy M S₀ (cube y (l - b - 4)) ω := by
  obtain ⟨c₃, Cexc, hc₃, hCexc, H⟩ := exists_seed_energyOn d hd cstar hc hK₀
  refine ⟨c₃, Cexc, hc₃, hCexc, fun b ↦ ?_⟩
  obtain ⟨b₁, t₁, ht₁, H⟩ := H b
  refine ⟨b₁, t₁, ht₁, fun b' t' hb' ht' hbt ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H b' t' hb' ht' hbt
  refine ⟨γ₀, hγ₀, fun γ M hM hγ ι _ S₀ x l ω hT hbal y hy he ↦ ?_⟩
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hVo := (cube_isDomain x (l + 2 + b')).1
  choose u hu _ hgr using fun a ↦ extwo_solution (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (S₀ a)
  let w (a : ι) : H1Function (cube x (l + 2 + b')) := (u a).restrict hVo hT.1
  have key {T : Set (Vec d)} (hTD : T ⊆ cube 0 0) :
      energyOn M.nu T (fun a ↦ (w a).grad) = sigmaBar M 0 * cellEnergy M S₀ T ω := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) (energyOn_solutionGrad M 0 0 hTD ω S₀)
    unfold volumeAverage
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hTD (hgr a)] with z hz
    exact congrArg (fun v ↦ M.nu * vecNormSq v) hz
  have hxV : cube x l ⊆ cube x (l + 2 + b') := TwoLevel.chainA_cube_subset x (by lia)
  have h := H γ M hM hγ x l ω hT ι w (fun a ↦
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hVo hT.1 (hu a)) (by
      rw [key hT.1, key (hxV.trans hT.1), mul_left_comm]
      exact mul_le_mul_of_nonneg_left hbal hσ.le) y hy he
  rw [key (hxV.trans hT.1), key (hy.trans (hxV.trans hT.1)), mul_left_comm] at h
  exact le_of_mul_le_mul_left h hσ

end ScalarMultifractal.Thin.Trees
