module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Slopes.BandRowB.CellDefect
import AZCondensed.Slopes.BandRowB.ComparisonMoment
import AZCondensed.Slopes.BandRowB.ComparisonReadout
import AZCondensed.Slopes.BandRowB.MatrixComparison
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Misc2.LadderArithmetic
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Prelim.Grid.Partition

/-! The directional observation comparison on a lower cell. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

/-- Proposition 8.4 (observation comparison). The directional observation difference in a lower cell
is controlled by the comparison defect and the spatial maximal moment. -/
theorem directional_observation_comparison_of_inputs (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (C₁ cstar : ℝ) (hC₁ : 1 ≤ C₁)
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
    (e_local_osc_defect :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (e_max_restriction :
      ∀ A : ℝ, 1 ≤ A → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p q : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (i j : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ q ∂M.P.toMeasure.completion) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
          ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
            IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
            let V := cube z i
            let K := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
            let g' := fun x ↦ g x + (u x - volumeAverage V u.toFun) • skewFieldDiv K x
            sizeDelta M i V (fun x ↦ g' x - g x) ≤ ENNReal.ofReal (Real.sqrt (q * γ) * D ω))
    (e_inc_vector :
      ∀ (M : ABKModel d) (n m : ℤ) (z y e' ξ : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → ∀ obs : Observation d n, (obs.isSome → vecNorm e' = 1) →
      ∀ ω : ℤ → ShellField d,
        vecDot (observationVector M n e' obs z m y ω) ξ =
          observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
            (harmonicCubeGrad M z m ω ξ))
    (e_weighted_spatial :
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
              (S (g k)) ^ (1 / p)))
    (cell_difference_equation :
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (c j : ℤ), blockLength γ ≤ c - j →
      ∀ z : Vec d, z ∈ cube 0 (c - 2) →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (j - 2) • fun i ↦ (k i : ℝ)) →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ ω : ℤ → ShellField d,
      let V := cube z j
      let u := harmonicCubeFun M 0 c ω ξ
      let g' := fun x ↦ (u x - volumeAverage V u) •
        skewFieldDiv (fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x) x
      MemVectorL2 V g' ∧
      ∀ φ : H10Function V,
        (∫ x in V, vecDot (matVecMul (coeffField M.nu j ω x)
          (harmonicCubeGrad M 0 c ω ξ x - harmonicCubeGrad M z j ω ξ x))
          (φ.toH1Function.grad x)) = -(∫ x in V, vecDot (g' x) (φ.toH1Function.grad x))) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
      ∀ a ∈ cellIndex d (j - 2) (L' - 2), ∀ ξ : Vec d, vecNorm ξ = 1 →
      let z : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a i : ℝ)
      let F (ω : ℤ → ShellField d) := latticeAverage z n (j - 2) (fun y ↦
        |vecDot (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ξ| ^ p)
      AEMeasurable F M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p) := by
  obtain ⟨C₀, C₁', δ₁, hC₀, hC₁', hδ₁, hδ₁', hcell⟩ :=
    affine_comparison_cell_defect_moment_of_inputs d J hd hJ C₁ cstar hC₁ e_local_osc_defect e_max_restriction
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hδ₂', hspat⟩ := e_weighted_spatial
  obtain ⟨δ₃, hδ₃, hchoice⟩ := Maximal.exists_fluctuation_scale_gap C₁ hC₁
  obtain ⟨_, _, hObs, _⟩ := l_obs
  let C := 2 * C₂ * (C₁' + 1)
  let δ := min δ₁ (min δ₂ δ₃)
  refine ⟨C₀, C, δ, hC₀, by dsimp only [C]; positivity, lt_min hδ₁ (lt_min hδ₂ hδ₃),
    (min_le_left _ _).trans hδ₁', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' j a ha ξ hξ z F
  have hγ₁ := hγmax.trans (min_le_left _ _)
  have hγ₂ := (hγmax.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₃ := (hγmax.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγC₀ := hγ₁.trans hδ₁'
  have hγ₄ := hγ₂.trans hδ₂'
  have hC₀' : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hγlt : γ < 1 := by linarith
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hp₀ : 0 < p := by linarith
  have hp' : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hg := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hg)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hg.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ (by linarith))
  have hg := hchoice γ p C₀ n g₀ J k hC₀ hJ hk hγ hγ₃ hγC₀ hp hrange hg₀ hg₁
  have hgap : h ≤ L' - j := hg.2.1
  have hj : n + 2 ≤ j := le_max_left _ _
  have hL : n + 2 ≤ L' := by omega
  have hnj : n ≤ j - 2 := by omega
  have hjL : j - 2 ≤ L' - 2 := by omega
  have hz : z ∈ cube 0 (L' - 2) := by rw [cube, zero_vadd]; exact ha
  let μ := M.P.toMeasure
  have hmeas (m : ℤ) (x y : Vec d) (hm : n + 2 ≤ m)
      (hx : x ∈ Set.range (triadicLatticePoint (m - 2)))
      (hy : y ∈ Set.range (triadicLatticePoint n)) (hyx : y ∈ cube x (m - 2)) :
      Measurable (observationVector M n e' obs x m y) := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have ho := hObs M γ cstar hM n m x y e' hm ⟨a, ha.symm⟩ ⟨b, hb.symm⟩ hyx
    cases obs with
    | none => exact ho.1
    | some rv =>
      let G (t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0}) :=
        observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.property.1, rv.property.2.1,
          t.2.2⟩) x m y t.1
      have hG : Measurable G := ((ho.2.2 he').2 rv.val.1 ⟨rv.property.1, rv.property.2.1⟩).1
      let v : {v : Vec d // v ∈ cube 0 0} := ⟨rv.val.2, rv.property.2.2⟩
      have he : (fun ω : ℤ → ShellField d ↦ G (ω, v)) =
          observationVector M n e' (some rv) x m y := by
        rcases rv with ⟨⟨r, v⟩, hr⟩
        rfl
      rw [← he]
      exact hG.comp (measurable_id.prodMk measurable_const)
  have hzero : (0 : Vec d) ∈ Set.range (triadicLatticePoint (L' - 2)) := by
    refine ⟨0, ?_⟩
    change (3 : ℝ) ^ (L' - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  let β := cellIndex d n (j - 2)
  have hβ : β.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d n (j - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hnj]; positivity)
  let := hβ.fintype
  have hF : Measurable F := by
    simp only [F, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun b _ ↦ ?_
    let y := z + triadicLatticePoint n b.val
    obtain ⟨hyl, hyu, hy⟩ := band_grid_interior hnj hjL ha b.property
    have hU := hmeas L' 0 y hL hzero hy hyu
    have hV := hmeas j z y hj ⟨a, rfl⟩ hy hyl
    have hδ : Measurable (fun ω ↦ vecDot
        (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ξ) := by
      unfold vecDot
      exact Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp (hU.sub hV)).mul_const (ξ i)
    exact (continuous_abs.measurable.comp hδ).pow_const p
  refine ⟨hF.aemeasurable, ?_⟩
  obtain ⟨_, X, hXm, hX₀, hXB⟩ :=
    hcell γ hγ hγ₁ p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha ξ hξ
  let ε := (p + (h : ℝ)) * Real.sqrt (p * γ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let Y (ω : ℤ → ShellField d) := X ω + ε
  have hYm : AEMeasurable Y μ := hXm.add aemeasurable_const
  have hYcomp : AEMeasurable Y μ.completion := by
    have hh : NullMeasurable Y μ := hYm.nullMeasurable
    exact (show @Measurable (NullMeasurableSpace (ℤ → ShellField d) μ) ℝ inferInstance _ Y from hh).aemeasurable
  have hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω := hX₀.mono fun ω hw ↦ add_nonneg hw.1 hε.le
  let q := 2 * p
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr (by dsimp only [q]; linarith)
  have hNormY : (∫⁻ ω, (ENNReal.ofReal (Y ω)) ^ q ∂μ.completion) ^ (1 / q) ≤
      ENNReal.ofReal ((C₁' + 1) * ε) := by
    rw [conditional_lintegral_completion μ _ (hYm.ennreal_ofReal.pow_const q),
      ← band_nonneg_auxiliary_moment hq hYm hY₀]
    have hNormX : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C₁' * ε) := by
      rw [band_nonneg_auxiliary_moment hq hXm (hX₀.mono fun _ hw ↦ hw.1)]
      exact hXB.trans_eq (by congr 1; dsimp only [ε]; ring)
    have hεnorm : eLpNorm (fun _ : ℤ → ShellField d ↦ ε) (ENNReal.ofReal q) μ = ENNReal.ofReal ε := by
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq).ne' (IsProbabilityMeasure.ne_zero μ),
        measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hε.le]
    calc
      _ ≤ eLpNorm X (ENNReal.ofReal q) μ +
        eLpNorm (fun _ : ℤ → ShellField d ↦ ε) (ENNReal.ofReal q) μ :=
        eLpNorm_add_le hq₁
      _ ≤ _ := (add_le_add hNormX hεnorm.le).trans_eq (by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₁'.le hε.le) hε.le]; congr 1; ring)
  let R := maximalAverage M n e' obs p j a
  have hFR : ∀ᵐ (ω : NullMeasurableSpace (ℤ → ShellField d) μ) ∂μ.completion,
      ENNReal.ofReal (F ω) ^ p⁻¹ ≤ ENNReal.ofReal (Y ω) * R ω := by
    have hFR₀ : ∀ᵐ ω ∂μ, ENNReal.ofReal (F ω) ^ (1 / p) ≤ ENNReal.ofReal (Y ω) * R ω := by
      filter_upwards [hX₀] with ω hw
      have hYpos : 0 < Y ω := add_pos_of_nonneg_of_pos hw.1 hε
      have hpair := cell_difference_equation M γ cstar hM hR L' j hgap z hz ⟨a, rfl⟩ ξ hξ ω
      have he := affine_comparison_readout_le_maximal_of_inputs M n j L' hj (by omega) a ha p hp
        e' ξ he' obs ω (Y ω) hYpos e_inc_vector hpair.1 hpair.2
        (hw.2.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)))
      exact he
    have he := @Measure.ae_completion (ℤ → ShellField d) _ μ
    change Filter.Eventually (fun ω : ℤ → ShellField d ↦
      ENNReal.ofReal (F ω) ^ p⁻¹ ≤ ENNReal.ofReal (Y ω) * R ω)
      (@ae (NullMeasurableSpace (ℤ → ShellField d) μ)
        (Measure (NullMeasurableSpace (ℤ → ShellField d) μ)) inferInstance inferInstance μ.completion)
    rw [he]
    simpa only [one_div] using hFR₀
  have hobs : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, (ENNReal.ofReal (Y ω) * R ω) ^ p ∂μ.completion) ^ (1 / p) := by
    rw [← conditional_lintegral_completion μ _ hF.ennreal_ofReal.aemeasurable]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [hFR] with ω hω
    have hh := ENNReal.rpow_le_rpow hω hp₀.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₀.ne', ENNReal.rpow_one] at hh
  have horders := Maximal.order_range_bounds hγ hγ₄ hp hp'
  have hspr (g₀' : ℤ) (b : ℕ) (hg₀' : n + 2 ≤ g₀')
      (hg₁' : g₀' ≤ n + h + 1) (hj' : j = ladderScale g₀' h b)
      (hhist : maximalHistory S n g₀' h b) :
      (∫⁻ ω, (ENNReal.ofReal (Y ω) * R ω) ^ p ∂μ.completion) ^ (1 / p) ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal ((C₁' + 1) * ε) * S j ^ (1 / p) := by
    have hh := (hspat γ hγ hγ₂ p hp (by simpa only [neg_div] using hp')
      (by simpa only [neg_div] using horders.1) horders.2 M hM hR n e' he' obs g₀' hg₀' hg₁' b).2.2
      hhist a Y hYcomp hY₀
    rw [← hj'] at hh
    exact (hh.1.trans hh.2).trans (mul_le_mul' (mul_le_mul' le_rfl hNormY) le_rfl)
  let t := k - 1 - J
  have ht : (t : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hLt : L' = ladderScale g₀ h t := by
    dsimp only [L', ladderScale]
    rw [ht]
    ring
  have hbase : S (n + 2) ≤ 2 * S L' ∧ 2 * S L' < ⊤ := by
    rw [hLt]
    obtain ⟨h₁, h₂⟩ := hist.2 t t le_rfl (Nat.sub_le ..)
    exact ⟨(le_max_left _ _).trans h₁, h₂⟩
  have hsp : (∫⁻ ω, (ENNReal.ofReal (Y ω) * R ω) ^ p ∂μ.completion) ^ (1 / p) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal ((C₁' + 1) * ε) * S j ^ (1 / p) ∧ S j ≤ 2 * S L' := by
    rcases hg.1 with hbase' | ⟨a', ha', hj'⟩
    · have hJ' : j = n + 2 := hbase'
      have hstart : maximalHistory S n (n + 2) h 0 := by
        refine ⟨hist.1, ?_⟩
        intro u v huv hv
        have hu : u = 0 := by omega
        have hv : v = 0 := by omega
        simp only [hu, hv, ladderScale, Nat.cast_zero, zero_mul, add_zero, max_self]
        refine ⟨by simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2) (le_refl _), ?_⟩
        exact ENNReal.mul_lt_top (by norm_num) (hbase.1.trans_lt hbase.2)
      exact ⟨hspr (n + 2) 0 le_rfl (by omega) (by simpa only [ladderScale, Nat.cast_zero, zero_mul,
        add_zero] using hJ') hstart, hJ' ▸ hbase.1⟩
    · have hJ' : j = ladderScale g₀ h a' := hj'
      have hh' : maximalHistory S n g₀ h a' :=
        ⟨hist.1, fun u v huv hv ↦ hist.2 u v huv (hv.trans (ha'.trans (Nat.sub_le ..)))⟩
      refine ⟨hspr g₀ a' hg₀ hg₁ hJ' hh', ?_⟩
      rw [hJ', hLt]
      exact (le_max_right _ _).trans (hist.2 a' t ha' (Nat.sub_le ..)).1
  have hS : S j ^ (1 / p) ≤ 2 * S L' ^ (1 / p) := by
    have hp₁ : 1 / p ≤ (1 : ℝ) := (div_le_one hp₀).2 (by linarith)
    refine (ENNReal.rpow_le_rpow hsp.2 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp₁).trans_eq
      (ENNReal.rpow_one 2)) le_rfl
  calc
    _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal ((C₁' + 1) * ε) * S j ^ (1 / p) := hobs.trans hsp.1
    _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal ((C₁' + 1) * ε) * (2 * S L' ^ (1 / p)) :=
      mul_le_mul' le_rfl hS
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₂),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp only [C, ε]
      ring

end

end AZCondensed.Slopes
