module

public import AZCondensed.Defs.Interface.RestrictionForcing
public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Maximal.FunctionA.LocalFactor
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.Recursion.BasePoint
import AZCondensed.Maximal.FunctionA.ChildRestriction
import AZCondensed.Maximal.FunctionA.MaximalFunction
import AZCondensed.Maximal.FunctionA.LocalLaw
import AZCondensed.Maximal.FunctionA2.ChildMoments
import AZCondensed.Maximal.FunctionA2.ChildFactorization
import AZCondensed.Maximal.FunctionA2.WitnessOrder
import AZCondensed.Maximal.FunctionB.ObservationPairs
import AZCondensed.Maximal.FunctionB.PairSupremum
import AZCondensed.Maximal.FunctionB.PairExpectation
import AZCondensed.Maximal.FunctionB.SpatialBounds
import AZCondensed.Prelim.Grid.Partition

/-! # The unweighted and weighted maximal-function estimates -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise BigOperators

namespace AZCondensed.Maximal

private theorem finite_witness_family {ι α : Type*} [Fintype ι]
    (defaultValue : α) {P : ι → α → Prop} (hP : ∀ i, ∃ a : α, P i a) :
    ∃ f : ι → α, ∀ i, P i (f i) := by
  classical
  have H (s : Finset ι) : ∃ f : ι → α, ∀ i ∈ s, P i (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ defaultValue, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨a, ha⟩ := hP i
      refine ⟨Function.update f i a, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simpa only [Function.update_self] using ha
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hf j hj
  obtain ⟨f, hf⟩ := H Finset.univ
  exact ⟨f, fun i ↦ hf i (Finset.mem_univ _)⟩

/-- Proposition 6.3. The unweighted estimate on the ladder and the weighted inequalities through the
history scale hold with a common constant. -/
theorem maximal_function_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (localized_regularity :
      ∀ (d : ℕ), 2 ≤ d → ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (K : ℤ),
      let W := cube z (K + 1)
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ L : ℤ, K ≤ L →
          ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
            let uCont := shrinkingAverageLimit u.toFun
            ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
            ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
              oscillationScaled i (cube x i) u.toFun ≤
                C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
              (‖x - y‖ ≤ (3 : ℝ) ^ i →
                (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                  C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                    (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω))
    (restriction_affine_approximation :
      ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
        ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
        ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
        blockLength γ ≤ j - i →
        let W := cube y j
        let V := cube z i
        ∃ D : (ℤ → ShellField d) → ℝ,
          Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
          (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M j W (coeffField M.nu j ω) u g →
            let ξ := affineSlope z i u.toFun
            let v := harmonicCubeFun M z i ω ξ
            let g' := restrictionForcing M i j V ω u.toFun g
            sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
              ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
            Book.Ch02.vecNorm ξ ≤ D ω ∧
            ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω))
    (observations :
      let shellRestrictionSigma (L : ℤ) (U : Set (Vec d)) : MeasurableSpace (ℤ → ShellField d) :=
        ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∀ [NeZero d],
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
    (measurable_maximalAverage :
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n m : ℤ), n + 2 ≤ m → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ (obs : Observation d n) (z : Fin d → ℤ),
      let y := triadicLatticePoint (m - 2) z
      let m' : MeasurableSpace (ℤ → ShellField d) :=
        (⨆ k ≤ m, ⨆ x ∈ cube y m, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      @Measurable _ _ m' _ (maximalAverage M n e' obs p m z)) :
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
              (S (g k)) ^ (1 / p)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cobs, hCobs, _, _, hosc, _⟩ := @observations (by infer_instance)
  have hbase := exists_maximal_base_bound_of_inputs d hd cstar hcstar localized_regularity
    ⟨Cobs, hCobs, hosc⟩
  refine AZCondensed.maximal_function_of_inputs d hd cstar hcstar measurable_maximalAverage hbase
    ?_ (maximal_ladder_le_observation_moments_of_inputs d hd)
    (fun C hC ↦ weighted_maximalAverage_le_of_inputs C hC)
  obtain ⟨K₁, δ₁, hK₁, hδ₁, hδ₁', hpoint⟩ :=
    observation_average_sq_le_pair_sum_of_inputs d hd cstar hcstar hbase
  obtain ⟨K, δ₂, hK, hδ₂, _, hrest⟩ :=
    child_restriction_at_ladder_of_inputs d cstar restriction_affine_approximation
  obtain ⟨δ₃, hδ₃, _, hfactor⟩ := child_observation_le_factor (d := d)
  obtain ⟨δ₄, hδ₄, horder⟩ :=
    localized_witness_ladder_moment K₁ 2 (zero_lt_one.trans_le hK₁) (by norm_num)
  obtain ⟨K₂, δ₅, hK₂, hδ₅, _, hsepMoment⟩ :=
    separated_child_restriction_factor_moment_of_inputs observations measurable_maximalAverage hd cstar K hK
  obtain ⟨C, hC, hsum⟩ :=
    maximal_ladder_moment_le_pair_sum_of_inputs d K₁ (max 1 K₂) hK₁ (le_max_left _ _)
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅)))
  refine ⟨C, δ, hC, by dsimp [δ]; positivity, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR n e' he' obs g₀ hg₀ hg₀' k h g R S μ A B b hA hb
  obtain ⟨hγ₁, hγ₂, hγ₃, hγ₄, hγ₅⟩ :
      γ ≤ δ₁ ∧ γ ≤ δ₂ ∧ γ ≤ δ₃ ∧ γ ≤ δ₄ ∧ γ ≤ δ₅ := by
    simpa only [δ, le_min_iff] using hsmall
  have hγquarter := hγ₁.trans hδ₁'
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let Ω₀ := ℤ → ShellField d
  let Z (a : ℕ) (z : Fin d → ℤ) (ω : Ω) := childObservationFactor M n e' obs p h (g a) z ω
  let Y (a : ℕ) (z : Fin d → ℤ) := triadicLatticePoint (g a - 2) z
  let Ctr (a : ℕ) := cellIndex d (g a - 2) (g b - 2)
  let W := cube (0 : Vec d) (g b)
  let T (u : H1Function W) (x : Vec d) (i : ℤ) :=
    observationAverage n e' obs p x i (shrinkingAverageLimit u) u.grad
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hg : Monotone g := fun a j haj ↦ add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast haj : (a : ℤ) ≤ j) hh) _
  have hn (a : ℕ) : n + 2 ≤ g a := hg₀.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
  let J (a : Fin (b : ℕ)) := ↥(Ctr a)
  let (a : Fin (b : ℕ)) : Fintype (J a) :=
    (Set.finite_of_ncard_ne_zero (s := Ctr a) (by
      unfold Ctr
      rw [Prelim.ncard_cellIndex (sub_le_sub_right (hg a.isLt.le) 2)]
      positivity)).fintype
  let I := Σ a : Fin (b : ℕ), J a
  let factorBound (a : ℕ) (z : Fin d → ℤ) (D : Ω₀ → ℝ) :=
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (f : VectorL2 W),
      IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u f →
      (ENNReal.ofReal (T u (Y a z) (g a))) ^ (1 / p) ≤ ENNReal.ofReal (D ω) * Z a z ω
  let L (a : ℕ) := K * (3 : ℝ) ^ (K * Real.sqrt γ * ((g b : ℝ) - g a))
  have hWitness (t : I) : ∃ D : Ω₀ → ℝ, Measurable D ∧
      (∫⁻ ω, ENNReal.ofReal (D ω) ^ (8 * p) ∂M.P.toMeasure) ^ (1 / (8 * p)) ≤
        ENNReal.ofReal (L t.1) ∧ factorBound t.1 t.2 D := by
    let a : Fin (k + 1) := ⟨t.1, t.1.isLt.trans b.isLt⟩
    obtain ⟨_, _, D, hDm, hD₁, hD₈, hD₀⟩ :=
      hrest γ hγ hγ₂ M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k hA b hb a
        t.1.isLt t.2 t.2.property
    refine ⟨D, hDm, hD₈, hfactor γ hγ hγ₃ M cstar hM hR n p hp hpr e' he' obs
      g₀ hg₀ hg₀' t.1 b t.1.isLt t.2 t.2.property D ?_⟩
    filter_upwards [hD₁, hD₀] with ω hω hω'
    exact ⟨hω, fun u f hu ↦ (hω' u f hu).2⟩
  obtain ⟨Dw, hDw⟩ := finite_witness_family (fun _ : Ω₀ ↦ (1 : ℝ)) hWitness
  let Dc (a : ℕ) (z : Fin d → ℤ) : Ω₀ → ℝ :=
    if ht : a < b.val ∧ z ∈ Ctr a then Dw ⟨⟨a, ht.1⟩, ⟨z, ht.2⟩⟩ else fun _ ↦ 1
  have hDc (a : ℕ) (ha : a < b.val) (z : Fin d → ℤ) (hz : z ∈ Ctr a) :
      Measurable (Dc a z) ∧
        (∫⁻ ω, ENNReal.ofReal (Dc a z ω) ^ (8 * p) ∂M.P.toMeasure) ^ (1 / (8 * p)) ≤
          ENNReal.ofReal (L a) ∧ factorBound a z (Dc a z) := by
    simpa only [Dc, dite_eq_left (And.intro ha hz)] using hDw ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
  let Dchild (a : ℕ) (z : Fin d → ℤ) (ω : Ω) := ENNReal.ofReal (Dc a z ω)
  have hall : ∀ᵐ ω : Ω ∂μ, ∀ a z, a < b.val → z ∈ Ctr a →
      ∀ (u : H1Function W) (f : VectorL2 W),
        IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u f →
        (ENNReal.ofReal (T u (Y a z) (g a))) ^ (1 / p) ≤ Dchild a z ω * Z a z ω := by
    refine ae_all_iff.2 fun a ↦ ae_all_iff.2 fun z ↦ ?_
    by_cases h : a < b.val ∧ z ∈ Ctr a
    · exact (hDc a h.1 z h.2).2.2.mono fun ω hω _ _ ↦ hω
    · exact Filter.Eventually.of_forall fun _ ha hz ↦ (h ⟨ha, hz⟩).elim
  obtain ⟨D₀, hD₀, hD₀m, hpoint⟩ := hpoint γ hγ hγ₁ M hM hR n p hp hpr e' he' obs
    g₀ hg₀ hg₀' b
  have hZ (a : ℕ) (z : Fin d → ℤ) : Measurable (Z a z) := by
    have H := (child_observation_factor_local_law_of_inputs observations M γ cstar hM
      n (g a) (hn a) e' he' obs p h
      (measurable_maximalAverage M γ cstar hM hR n (g a) (hn a) p hp hpr e' he' obs) z).1
    exact H.mono (child_restrictedSigma_le_completion M (g a) (Y a z)) le_rfl
  refine hsum M n e' obs γ p hγ hγquarter hp g₀ hg₀ hg₀' k b (fun ω ↦ ENNReal.ofReal (D₀ ω))
    Dchild hA hb hD₀.ennreal_ofReal.aemeasurable ?_ ?_ ?_ ?_
  · intro a ha q hq
    have h₁ : Measurable (Dchild a q.1) :=
      (hDc a ha q.1 hq.1).1.ennreal_ofReal.nullMeasurable.measurable'
    have h₂ : Measurable (Dchild a q.2) :=
      (hDc a ha q.2 hq.2.1).1.ennreal_ofReal.nullMeasurable.measurable'
    exact (((h₁.mul h₂).mul (hZ a q.1)).mul (hZ a q.2)).aemeasurable
  · filter_upwards [hpoint, hall] with ω hω hchildren
    refine (maximalAverage_rpow_le_pair_sum_of_inputs M n e' obs γ p hp g₀ b ω K₁ (D₀ ω)
      hK₁ hω.1 (fun a z ↦ Dchild a z ω) hω.2 (fun a ha z hz ↦ hchildren a z ha hz)).trans_eq ?_
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hω.1) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  · intro a ha q hq
    let a' : Fin (k + 1) := ⟨a, ha.trans b.isLt⟩
    have h₁ := hDc a ha q.1 hq.1
    have h₂ := hDc a ha q.2 hq.2.1
    have H := hsepMoment γ hγ hγ₅ M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k b a' ha
      q.1 q.2 hq.2.2.1 (Dc a q.1) (Dc a q.2) h₁.1 h₂.1 h₁.2.1 h₂.2.1
    refine H.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
    have hgap : 0 ≤ (g b : ℝ) - g a := sub_nonneg.2 (by exact_mod_cast hg ha.le)
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hgap))
      (by positivity) (le_trans zero_le_one (le_max_left _ _))
  · let : IsProbabilityMeasure μ := ⟨M.P.2.measure_univ⟩
    exact horder γ hγ hγ₄ hγquarter p hp hpr (2 * p) (by linarith) le_rfl μ _
      hD₀.ennreal_ofReal.aemeasurable hD₀m

end AZCondensed.Maximal
