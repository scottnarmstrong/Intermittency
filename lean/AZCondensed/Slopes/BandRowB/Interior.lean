module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Slopes.BandRowB.Gap
import AZCondensed.Slopes.BandRowB.SecondMoment
import AZCondensed.Slopes.BandRowB.Variance
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Maximal.Order.Small
import AZCondensed.Misc2.LadderArithmetic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The volume gain for fluctuations at the interior comparison scale. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

private theorem lintegral_band_norm_le_second_moment_root {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → E} (hA : Measurable A) :
    (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have ht : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ ht
    (f := fun ω ↦ ENNReal.ofReal ‖A ω‖) (g := fun _ ↦ 1)
    hA.norm.ennreal_ofReal.aemeasurable aemeasurable_const
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, one_mul,
    ENNReal.rpow_two, one_pow, ENNReal.ofReal_pow (norm_nonneg _) 2] using hc

private theorem interior_spatial_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p C : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C) (R : Ω → ℝ≥0∞) (S : ℤ → ℝ≥0∞)
    (n g₀ h : ℤ) {b k : ℕ} (hb : b ≤ k)
    (hist : maximalHistory S n g₀ h k)
    (hspat : (∫⁻ ω, R ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
      ENNReal.ofReal C * max 1 (⨆ i : Fin (b + 1), S (ladderScale g₀ h i) ^ (1 / p))) :
    (∫⁻ ω, R ω ^ (2 * p) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((4 * C) ^ p) * S (ladderScale g₀ h b) := by
  let L := ladderScale g₀ h b
  have hS : 1 ≤ 4 * S L := calc
    _ = (2 : ℝ≥0∞) * (1 / 2) := (by rw [mul_comm]; exact (ENNReal.div_mul_cancel (by norm_num) (by simp)).symm)
    _ ≤ 2 * (2 * S L) := mul_le_mul' le_rfl
      (hist.1.trans ((le_max_left _ _).trans (hist.2 b b le_rfl hb).1))
    _ = _ := by rw [← mul_assoc]; norm_num
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ (1 / p : ℝ) := by positivity
  have hq1 : (1 / p : ℝ) ≤ 1 := (div_le_one hp0).2 (by linarith)
  have hsup : max 1 (⨆ i : Fin (b + 1), S (ladderScale g₀ h i) ^ (1 / p)) ≤
      (4 * S L) ^ (1 / p) := by
    refine max_le (by simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hS hq) (iSup_le fun i ↦ ?_)
    apply ENNReal.rpow_le_rpow _ hq
    refine ((le_max_right _ _).trans (hist.2 i b (by omega) hb).1).trans ?_
    exact mul_le_mul' (by norm_num) le_rfl
  have his : (∫⁻ ω, R ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
      ENNReal.ofReal (4 * C) * S L ^ (1 / p) := by
    calc
      _ ≤ _ := hspat
      _ ≤ ENNReal.ofReal C * ((4 * S L) ^ (1 / p)) := mul_le_mul' le_rfl hsup
      _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← mul_assoc, mul_comm (ENNReal.ofReal C),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
        exact mul_le_mul' (mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hq1).trans_eq
          (ENNReal.rpow_one 4)) le_rfl) le_rfl
  have he : 1 / (2 * p) * p = (1 / 2 : ℝ) := by field_simp
  have hh := ENNReal.rpow_le_rpow his hp0.le
  rwa [← ENNReal.rpow_mul, he, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hp0.le] at hh

/-- Equation (8.42). For the interior comparison scale, the mean fluctuation of the average cell
matrix is at most the fine observation moment times the square root of the disorder strength. -/
theorem interior_cell_matrix_fluctuation_of_inputs (d J : ℕ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J) (cstar : ℝ)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (e_max_elementary_means :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n j : ℤ), n + 2 ≤ j → ∀ p : ℝ, 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
      let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
      let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
        (fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
          (harmonicCubeGrad M y j ω ζ)| ^ p)
      let η := fun x ↦ observationVector M n e' obs y j x ω
      T ξ ^ (1 / p) =
        (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
      T ξ ^ (1 / p) ≤ vecNorm ξ *
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
      (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
        vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p))
    (e_max_spatial :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p))) :
    ∃ C₁ C₀ γ₀ : ℝ, 1 ≤ C₁ ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
      n + 2 < j →
      let H (z : Vec d) (ω : ℤ → ShellField d) : Mat d := fun l i ↦
        latticeAverage z n (j - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs z j y ω) l i)
      let A (ω : ℤ → ShellField d) : Mat d := fun l i ↦
        latticeAverage 0 (j - 2) (L' - 2) (fun z ↦ (H z ω - ∫ ω', H z ω' ∂M.P.toMeasure) l i)
      (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂M.P.toMeasure) ≤ ENNReal.ofReal (Real.sqrt γ) * S L' := by
  obtain ⟨B, hB, hvar⟩ := cell_matrix_variance_of_inputs d hd l_obs
  obtain ⟨D, E, hD, hE, hpoint⟩ := cell_matrix_norm_le_maximal_of_inputs d hd e_max_elementary_means
  obtain ⟨C, δ₁, hC, hδ₁, hδ₁', hspat⟩ := e_max_spatial
  let K := max 1 (Real.sqrt B) * E * (4 * C)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C₁, hC₁, habsorb⟩ := exists_fluctuation_gap_constant d hd K hK
  obtain ⟨δ₂, hδ₂, hchoice⟩ := Maximal.exists_fluctuation_scale_gap C₁ ((le_max_left _ _).trans hC₁)
  obtain ⟨δ₃, hδ₃, horder⟩ := Maximal.order_small_bounds 1 zero_lt_one
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 256 ≤ C₀ := le_max_left _ _
  let γ₀ := min C₀⁻¹ (min δ₁ (min δ₂ δ₃))
  refine ⟨C₁, C₀, γ₀, (le_max_left _ _).trans hC₁, le_rfl, ?_, min_le_left _ _, ?_⟩
  · exact lt_min (inv_pos.mpr (by linarith)) (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' j hj H A
  have hγC₀ := hγmax.trans (min_le_left _ _)
  have hγδ := hγmax.trans (min_le_right _ _)
  have hγ₁ := hγδ.trans (min_le_left _ _)
  have hγ₂ := (hγδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₃ := (hγδ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγsmall : γ ≤ 1 / 4 := hγ₁.trans hδ₁'
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hp₀ : 0 < p := by linarith
  have hpr : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hg := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hg)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hg.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ (by linarith))
  have hg := hchoice γ p C₀ n g₀ J k le_rfl hJ hk hγ hγ₂ hγC₀ hp hrange hg₀ hg₁
  have hLj : h ≤ L' - j := hg.2.1
  have hgap : C₁ * (p + (h : ℝ)) ≤ ((L' - j : ℤ) : ℝ) := hg.2.2.2.2 hj
  let b := k - 1 - J
  have hb : (b : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hL : L' = ladderScale g₀ h b := by
    dsimp only [L', ladderScale]
    rw [hb]
    ring
  obtain ⟨a, ha, hja⟩ : ∃ a : ℕ, a ≤ b ∧ j = ladderScale g₀ h a :=
    hg.1.resolve_left (ne_of_gt hj)
  have hboth := Maximal.order_range_bounds hγ hγsmall hp hpr
  have hS₀ := (hspat γ hγ hγ₁ p hp (by simpa only [neg_div] using hpr)
    (by simpa only [neg_div] using hboth.1) hboth.2 M hM hR n e' he' obs g₀ hg₀ hg₁ b).2.1
  let μ := M.P.toMeasure
  let R := maximalAverage M n e' obs p j 0
  let R₂ := ∫⁻ ω, (R ω) ^ (2 * p) ∂μ.completion
  have hRm : R₂ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((4 * C) ^ p) * S L' := by
    rw [hL]
    apply interior_spatial_moment_le μ.completion hp (by linarith) R S n g₀ h
      (show b ≤ k - 1 from Nat.sub_le ..) hist
    dsimp only [R]
    rw [hja]
    exact (le_iSup (fun t : Fin (b + 1) ↦
      (∫⁻ ω, (maximalAverage M n e' obs p (ladderScale g₀ h t) 0 ω) ^ (2 * p) ∂μ.completion) ^
        (1 / (2 * p))) (⟨a, by omega⟩ : Fin (b + 1))).trans hS₀
  obtain ⟨hH, hA, hV⟩ :=
    hvar M γ cstar hM hR n j L' hj (by omega) p hp e' he' obs
  let W := (3 : ℝ) ^ (-(d : ℤ) * (L' - j))
  have hH₂ : (∫⁻ ω, ENNReal.ofReal (‖H 0 ω‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (E ^ (2 * p)) * R₂ := by
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (‖H 0 ω‖ ^ 2)) μ :=
      (hH.norm.pow_const _).ennreal_ofReal.aemeasurable
    rw [← conditional_lintegral_completion μ _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    have hh := hpoint M γ cstar hM hR n j hj p hp hpr e' he' obs ω
    dsimp only at hh
    have he := (ENNReal.ofReal_le_ofReal hh.1).trans
      ((ENNReal.ofReal_le_ofReal hh.2.1).trans hh.2.2)
    change ENNReal.ofReal ‖H 0 ω‖ ≤ ENNReal.ofReal (E ^ p) * R ω ^ p at he
    have hsq := pow_le_pow_left' he 2
    rw [← ENNReal.ofReal_pow (norm_nonneg (H 0 ω)) 2, mul_pow,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hE.le p) 2,
      ← Real.rpow_two (E ^ p), ← Real.rpow_mul hE.le, ← ENNReal.rpow_two (R ω ^ p),
      ← ENNReal.rpow_mul, show p * (2 : ℝ) = 2 * p by ring] at hsq
    exact hsq
  have hV₂ : (∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (B * W * E ^ (2 * p)) * R₂ := by
    exact hV.trans ((mul_le_mul' le_rfl hH₂).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * W)]))
  have hsqrt : (B * W * E ^ (2 * p)) ^ (1 / 2 : ℝ) =
      Real.sqrt B * (3 : ℝ) ^ (-(d : ℝ) * ((L' - j : ℤ) : ℝ) / 2) * E ^ p := by
    rw [Real.mul_rpow (mul_nonneg hB.le (by dsimp only [W]; positivity)) (Real.rpow_nonneg hE.le _),
      Real.mul_rpow hB.le (by dsimp only [W]; positivity), ← Real.sqrt_eq_rpow B,
      ← Real.rpow_mul hE.le, show 2 * p * (1 / 2 : ℝ) = p by ring]
    dsimp only [W]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    simp only [div_eq_mul_inv, one_mul]
  let w := (3 : ℝ) ^ (-(d : ℝ) * ((L' - j : ℤ) : ℝ) / 2)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hcoeff : (Real.sqrt B * w * E ^ p) * (4 * C) ^ p ≤ K ^ p * w := by
    have hr : Real.sqrt B ≤ max 1 (Real.sqrt B) ^ p :=
      (le_max_right _ _).trans (by
        conv_lhs => rw [← Real.rpow_one (max 1 (Real.sqrt B))]
        exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith))
    dsimp only [K]
    rw [Real.mul_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hE.le)
      (by positivity : 0 ≤ 4 * C),
      Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) hE.le]
    calc
      _ = Real.sqrt B * (E ^ p * (4 * C) ^ p * w) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)
  have hpref := (hcoeff.trans (habsorb p h L' j hp (by omega) hgap)).trans
    ((horder γ hγ (le_min hγ₃ hγsmall) p hp hpr).1)
  calc
    _ ≤ (∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) :=
      lintegral_band_norm_le_second_moment_root μ hA
    _ ≤ ENNReal.ofReal (Real.sqrt B * w * E ^ p) * R₂ ^ (1 / 2 : ℝ) := by
      have hh := ENNReal.rpow_le_rpow hV₂ (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
        ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ B * W * E ^ (2 * p) by
          exact mul_nonneg (mul_nonneg hB.le (by dsimp only [W]; positivity)) (Real.rpow_nonneg hE.le _))
          (by norm_num), hsqrt] at hh
      exact hh
    _ ≤ ENNReal.ofReal ((Real.sqrt B * w * E ^ p) * (4 * C) ^ p) * S L' := by
      calc
        _ ≤ ENNReal.ofReal (Real.sqrt B * w * E ^ p) *
            (ENNReal.ofReal ((4 * C) ^ p) * S L') := mul_le_mul' le_rfl hRm
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ Real.sqrt B * w * E ^ p by positivity)]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hpref) le_rfl

end

end AZCondensed.Slopes
