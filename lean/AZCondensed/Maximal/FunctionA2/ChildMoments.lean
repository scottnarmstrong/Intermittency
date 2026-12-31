module

public import AZCondensed.Maximal.FunctionA.LocalFactor
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.structureFunction
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.FunctionA.ChildMoment
import AZCondensed.Maximal.FunctionA.LocalLaw
import AZCondensed.Maximal.FunctionA.LocalMeasurability
import AZCondensed.Maximal.FunctionA.Translation
import AZCondensed.Maximal.FunctionA2.ChildFactorization
import AZCondensed.Maximal.FunctionA2.WitnessOrder
import AZCondensed.Maximal.FunctionA2.RestrictionTests
import AZCondensed.Maximal.FunctionB.ForcedMoments
import AZCondensed.Local.Localized.ObservationMoment
import AZCondensed.Model.Obs.Identity
import AZCondensed.Model.Meas.Observation
import AZCondensed.Model.Law.Completion
import AZCondensed.Model.Measurability.ShellRange
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Local factor moments and the separated product estimate -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem maximal_child_moment_stationary (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n i : ℤ) (hi : n + 2 ≤ i) (p : ℝ) (hp : 2 ≤ p)
    (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (z : Fin d → ℤ) :
    observationMoment M n e' obs p i z = observationMoment M n e' obs p i 0 := by
  refine (observationMoment_eq_of_inputs ?_ d γ cstar M hM hR n i hi p hp hp' e' he' obs z).1
  intro d' M' _ _ _ hR' n' i' z' e e'' hi' he he'' p' hp'
  exact Model.cell_observation_moment_eq_of_inputs M'
    (fun n m z y e' ξ hm hz hy hyz obs he' ω ↦
      Model.observationVector_dot M' n m hm z y e' hz hy hyz obs
        (fun h ↦ by rw [← vecNorm_sq_eq_vecNormSq, he' h, one_pow]) ω ξ)
    n' i' _ e e'' p' hR' hi' ⟨z', rfl⟩ he he'' hp'

/-- The completed restricted-shell σ-algebra lies in the completed ambient σ-algebra. -/
theorem child_restrictedSigma_le_completion (M : ABKModel d) (i : ℤ) (y : Vec d) :
    (⨆ k ≤ i, ⨆ x ∈ cube y i, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤
        inferInstanceAs (MeasurableSpace (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) := by
  refine sup_le ?_ (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)
  refine iSup_le fun l ↦ iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
  exact ((ShellField.measurable_eval x).comp (measurable_pi_apply l)).comap_le.trans
    (fun _ hs ↦ hs.nullMeasurableSet)

section

variable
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
      ∀ (n i : ℤ), n + 2 ≤ i → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n) (z : Fin d → ℤ),
      let y := triadicLatticePoint (i - 2) z
      let m : MeasurableSpace (ℤ → ShellField d) :=
        (⨆ k ≤ i, ⨆ x ∈ cube y i, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      @Measurable _ _ m _ (maximalAverage M n e' obs p i z))

include observations measurable_maximalAverage

/-- Equation (6.24). The intermediate moment of the local factor interpolates between its order p
and order 2p moments. -/
theorem child_observation_factor_ladder_moment_of_inputs (hd : 2 ≤ d) (cstar : ℝ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (k : ℕ),
      let h := blockLength γ
      let g := ladderScale g₀ h
      let μ := M.P.toMeasure.completion
      let R := maximalAverage M n e' obs p
      let S i := observationMoment M n e' obs p i 0
      let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω, R (g a) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
      let B := max 1 (⨆ a : Fin (k + 1), S (g a) ^ (1 / p))
      ∀ (a : Fin (k + 1)) (z : Fin d → ℤ),
      (∫⁻ ω, childObservationFactor M n e' obs p h (g a) z ω ^ (4 * p / 3) ∂μ) ^
          (3 / (2 * p)) ≤ ENNReal.ofReal C * A * (B + ENNReal.ofReal (3 ^ (-(h : ℝ) / 4)) * A) := by
  obtain ⟨C, δ, hC, hδ, hδ', hdom⟩ :=
    child_observation_factor_le_maximal d hd cstar
  refine ⟨2 * C, δ, by positivity, hδ, hδ', ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ _ k h g μ R S A B a z
  have hp0 : 0 < p := by linarith
  let i := g a
  let y := triadicLatticePoint (i - 2) z
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hi : n + 2 ≤ i := hg₀.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let J₀ (ω : ℤ → ShellField d) := ENNReal.ofReal (latticeAverage y n (i - 2)
    (fun x ↦ vecNorm (observationVector M n e' obs y i x ω) ^ p))
  let J (ω : Ω) := J₀ ω
  let Z (ω : Ω) := childObservationFactor M n e' obs p h i z ω
  let F (ω : Ω) := R i z ω
  let c := ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4))
  have hZ (ω : Ω) : Z ω = J ω ^ (1 / p) + (2 * c) * F ω := by
    change J ω ^ (1 / p) + ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * F ω = _
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hJ : Measurable J₀ := (child_observation_mean_measurable_of_inputs observations M γ cstar hM n i hi
    e' he' obs p z).1
  have hJ' : Measurable J := hJ.nullMeasurable.measurable'
  have hRm : Measurable F :=
    (measurable_maximalAverage M γ cstar hM hR n i hi p hp hpr e' he' obs z).mono
      (child_restrictedSigma_le_completion M i y) le_rfl
  have hZm : Measurable Z := by
    rw [show Z = fun ω ↦ J ω ^ (1 / p) + (2 * c) * F ω from funext hZ]
    exact (hJ'.pow_const _).add (measurable_const.mul hRm)
  have hJp : (∫⁻ ω, (J ω ^ (1 / p)) ^ p ∂μ) ^ (1 / p) ≤ B := by
    simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    change (∫⁻ ω : Ω, J₀ ω ∂μ) ^ (1 / p) ≤ B
    rw [child_lintegral_completion _ hJ]
    change observationMoment M n e' obs p i z ^ (1 / p) ≤ B
    rw [maximal_child_moment_stationary M γ cstar hM hR n i hi p hp hpr e' he' obs z]
    exact (le_iSup (fun j : Fin (k + 1) ↦ S (g j) ^ (1 / p)) a).trans (le_max_right _ _)
  have hRa : (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ A := by
    change (∫⁻ ω, maximalAverage M n e' obs p i z ω ^ (2 * p) ∂M.P.toMeasure.completion) ^
      (1 / (2 * p)) ≤ _
    rw [maximal_average_lintegral_translate]
    exact (le_iSup (fun j : Fin (k + 1) ↦ (∫⁻ ω : Ω, R (g j) 0 ω ^ (2 * p) ∂μ) ^
      (1 / (2 * p))) a).trans (le_max_right _ _)
  have hRp : (∫⁻ ω, F ω ^ p ∂μ) ^ (1 / p) ≤ A := by
    let : IsProbabilityMeasure μ := ⟨M.P.2.measure_univ⟩
    exact (lintegralRootMoment_exponent_le (μ := μ) hRm.aemeasurable hp0
      (by linarith : p ≤ 2 * p)).trans hRa
  have hZp : (∫⁻ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ B + (2 * c) * A := by
    simp_rw [hZ]
    refine (ENNReal.lintegral_Lp_add_le (hJ'.pow_const _).aemeasurable
      (measurable_const.mul hRm).aemeasurable (by linarith : 1 ≤ p)).trans ?_
    simp only [Pi.mul_apply]
    rw [show (∫⁻ ω, (2 * c * F ω) ^ p ∂μ) ^ (1 / p) =
      (2 * c) * (∫⁻ ω, F ω ^ p ∂μ) ^ (1 / p) from
      lintegralRootMoment_scale (μ := μ) hRm.aemeasurable (2 * c) hp0]
    exact add_le_add hJp (mul_le_mul' le_rfl hRp)
  have hZ2p : (∫⁻ ω, Z ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ ENNReal.ofReal C * A := by
    calc
      _ ≤ (∫⁻ ω, (ENNReal.ofReal C * F ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) := by
        exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
          ENNReal.rpow_le_rpow (hdom γ hγ hsmall M hM hR n i hi p hp hpr e' he' obs z ω)
            (by positivity)) (by positivity)
      _ = ENNReal.ofReal C * (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) :=
        lintegralRootMoment_scale hRm.aemeasurable _ (by positivity)
      _ ≤ _ := mul_le_mul' le_rfl hRa
  refine (lintegral_four_thirds_interpolation hZm hp0).trans ((mul_le_mul' hZ2p hZp).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc
    _ ≤ (ENNReal.ofReal C * A) * (2 * (B + c * A)) := by
      have hB : B ≤ 2 * B := by
        simpa only [one_mul] using (mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2) (le_rfl (a := B)))
      have hE : B + 2 * c * A ≤ 2 * (B + c * A) := by
        rw [mul_add, mul_assoc (2 : ℝ≥0∞) c A]
        exact add_le_add hB le_rfl
      exact mul_le_mul' le_rfl hE
    _ = _ := by
      change _ = 2 * ENNReal.ofReal C * A * (B + c * A)
      ac_rfl

/-- Proposition 6.3 (independent Z). Separated child factors are independent and identically
distributed,
so their product moment is the square of a single factor moment. -/
theorem separated_child_observation_factors_independent_of_inputs (hd : 2 ≤ d) (cstar : ℝ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (k : ℕ),
      let h := blockLength γ
      let g := ladderScale g₀ h
      let μ := M.P.toMeasure.completion
      let R := maximalAverage M n e' obs p
      let S i := observationMoment M n e' obs p i 0
      let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω, R (g a) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
      let B := max 1 (⨆ a : Fin (k + 1), S (g a) ^ (1 / p))
      ∀ (a : Fin (k + 1)) (z z' : Fin d → ℤ),
      let i := g a
      let y := triadicLatticePoint (i - 2) z
      let y' := triadicLatticePoint (i - 2) z'
      (1 + Real.sqrt d) * (3 : ℝ) ^ i ≤ ‖y - y'‖ →
      let Z := childObservationFactor M n e' obs p h i
      let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
      let Z₁ := fun ω : Ω ↦ Z z ω
      let Z₂ := fun ω : Ω ↦ Z z' ω
      IndepFun Z₁ Z₂ μ ∧ Measure.map Z₁ μ = Measure.map Z₂ μ ∧
      (∫⁻ ω, (Z₁ ω * Z₂ ω) ^ (4 * p / 3) ∂μ) ^ (3 / (4 * p)) =
        (∫⁻ ω, Z₁ ω ^ (4 * p / 3) ∂μ) ^ (3 / (2 * p)) ∧
      (∫⁻ ω, Z₁ ω ^ (4 * p / 3) ∂μ) ^ (3 / (2 * p)) ≤
        ENNReal.ofReal C * A * (B + ENNReal.ofReal (3 ^ (-(h : ℝ) / 4)) * A) := by
  obtain ⟨C, δ, hC, hδ, hδ', hmoment⟩ := child_observation_factor_ladder_moment_of_inputs observations measurable_maximalAverage hd cstar
  refine ⟨C, δ, hC, hδ, hδ', ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k h g μ R S A B a z z' i y y' hsep Z Ω Z₁ Z₂
  have hi : n + 2 ≤ i := hg₀.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (Int.ceil_nonneg (by positivity))))
  have hRloc := measurable_maximalAverage M γ cstar hM hR n i hi p hp hpr e' he' obs
  obtain ⟨hz, hzlaw⟩ := child_observation_factor_local_law_of_inputs observations
    M γ cstar hM n i hi e' he' obs p h hRloc z
  obtain ⟨hz', hzlaw'⟩ := child_observation_factor_local_law_of_inputs observations
    M γ cstar hM n i hi e' he' obs p h hRloc z'
  have hlaw : Measure.map Z₁ μ = Measure.map Z₂ μ := hzlaw.trans hzlaw'.symm
  have hsep' := child_cube_range_separation i hsep
  have hind := indep_ambientCompletion (Model.indep_lowerShellPoints M hM.2.2 i
    (Model.cube_isDomain y i).1.measurableSet (Model.cube_isDomain y' i).1.measurableSet hsep')
  have hindZ : IndepFun Z₁ Z₂ μ := by
    refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ ?_
    exact (Indep_iff _ _ _).1 hind _ _ (hz hs) (hz' ht)
  have hzM : Measurable Z₁ := hz.mono (child_restrictedSigma_le_completion M i y) le_rfl
  have hzM' : Measurable Z₂ := hz'.mono (child_restrictedSigma_le_completion M i y') le_rfl
  let q := 4 * p / 3
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpow : Measurable (fun t : ℝ≥0∞ ↦ t ^ q) := measurable_id.pow_const q
  have hl : (∫⁻ ω, Z₁ ω ^ q ∂μ) = ∫⁻ ω, Z₂ ω ^ q ∂μ := by
    calc
      _ = ∫⁻ t, t ^ q ∂Measure.map Z₁ μ := (lintegral_map hpow hzM).symm
      _ = ∫⁻ t, t ^ q ∂Measure.map Z₂ μ := congrArg (fun ν : Measure ℝ≥0∞ ↦ ∫⁻ t, t ^ q ∂ν) hlaw
      _ = _ := lintegral_map hpow hzM'
  have hiPow : (∫⁻ ω, Z₁ ω ^ q * Z₂ ω ^ q ∂μ) =
      (∫⁻ ω, Z₁ ω ^ q ∂μ) * ∫⁻ ω, Z₂ ω ^ q ∂μ :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hzM.pow_const q).aemeasurable (hzM'.pow_const q).aemeasurable (hindZ.comp hpow hpow)
  refine ⟨hindZ, hlaw, ?_, hmoment γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k a z⟩
  change (∫⁻ ω, (Z₁ ω * Z₂ ω) ^ q ∂μ) ^ (3 / (4 * p)) =
    (∫⁻ ω, Z₁ ω ^ q ∂μ) ^ (3 / (2 * p))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
  rw [hiPow, ← hl]
  have hr : 0 ≤ 3 / (4 * p) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_add_of_nonneg _ _ hr hr,
    show (3 : ℝ) / (4 * p) + 3 / (4 * p) = 3 / (2 * p) by ring]

/-- Equation (6.26). For two separated children, the product of the local factors and their
restriction witnesses obeys the p-moment estimate. The two witnesses are supplied with their common
8p-moment bound from the restriction lemma. -/
theorem separated_child_restriction_factor_moment_of_inputs (hd : 2 ≤ d) (cstar K : ℝ) (hK : 0 < K) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (k : ℕ),
      let h := blockLength γ
      let g := ladderScale g₀ h
      let μ := M.P.toMeasure.completion
      let R := maximalAverage M n e' obs p
      let S i := observationMoment M n e' obs p i 0
      let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω, R (g a) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
      let B := max 1 (⨆ a : Fin (k + 1), S (g a) ^ (1 / p))
      ∀ (b a : Fin (k + 1)), a < b → ∀ (z z' : Fin d → ℤ),
      let i := g a
      let y := triadicLatticePoint (i - 2) z
      let y' := triadicLatticePoint (i - 2) z'
      (1 + Real.sqrt d) * (3 : ℝ) ^ i ≤ ‖y - y'‖ →
      let Z := childObservationFactor M n e' obs p h i
      ∀ (D D' : (ℤ → ShellField d) → ℝ), Measurable D → Measurable D' →
      let L := K * (3 : ℝ) ^ (K * Real.sqrt γ * ((g b : ℝ) - i))
      (∫⁻ ω, ENNReal.ofReal (D ω) ^ (8 * p) ∂M.P.toMeasure) ^ (1 / (8 * p)) ≤ ENNReal.ofReal L →
      (∫⁻ ω, ENNReal.ofReal (D' ω) ^ (8 * p) ∂M.P.toMeasure) ^ (1 / (8 * p)) ≤ ENNReal.ofReal L →
      (∫⁻ ω, (ENNReal.ofReal (D ω) * ENNReal.ofReal (D' ω) * Z z ω * Z z' ω) ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((g b : ℝ) - i))) *
          A * (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) := by
  obtain ⟨C₀, δ, hC₀, hδ, hδ', hpair⟩ :=
    separated_child_observation_factors_independent_of_inputs observations measurable_maximalAverage hd cstar
  let C := max (2 * K) (K ^ 2 * C₀)
  refine ⟨C, δ, (by positivity : 0 < 2 * K).trans_le (le_max_left _ _), hδ, hδ', ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k h g μ R S A B b a hab z z' i y y' hsep
    Z D D' hD hD' L hm hm'
  have hp₀ : 0 < p := by linarith
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hg : Monotone g := fun j l hjl ↦ add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hjl : (j : ℤ) ≤ l) hh) _
  have hi : n + 2 ≤ i := hg₀.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
  have hgap : 0 ≤ (g b : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hg hab.le)
  obtain ⟨_, _, heq, hzBound⟩ := hpair γ hγ hsmall M hM hR n p hp hpr e' he' obs
    g₀ hg₀ hg₀' k a z z' hsep
  have hZprod := heq.trans_le hzBound
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let Z' (v : Fin d → ℤ) (ω : Ω) := Z v ω
  have hZm (v : Fin d → ℤ) : Measurable (Z' v) :=
    ((child_observation_factor_local_law_of_inputs observations
      M γ cstar hM n i hi e' he' obs p h
      (measurable_maximalAverage M γ cstar hM hR n i hi p hp hpr e' he' obs) v).1).mono
        (child_restrictedSigma_le_completion M i _) le_rfl
  let F (ω : Ω) := ENNReal.ofReal (D ω)
  let F' (ω : Ω) := ENNReal.ofReal (D' ω)
  obtain ⟨hFm, hF⟩ := lintegralRootMoment_completion M.P.toMeasure
    hD.ennreal_ofReal.aemeasurable (8 * p)
  obtain ⟨hFm', hF'⟩ := lintegralRootMoment_completion M.P.toMeasure
    hD'.ennreal_ofReal.aemeasurable (8 * p)
  have hprod := lintegralRootMoment_mul_mul_le (μ := μ) hFm hFm'
    ((hZm z).mul (hZm z')).aemeasurable hp₀
  simp only [lintegralRootMoment, show 1 / (4 * p / 3) = 3 / (4 * p) by ring] at hprod
  have hC₁ : 2 * K ≤ C := le_max_left _ _
  have hC₂ : K ^ 2 * C₀ ≤ C := le_max_right _ _
  have hconst : ENNReal.ofReal L * ENNReal.ofReal L * ENNReal.ofReal C₀ ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((g b : ℝ) - i))) := by
    rw [← ENNReal.ofReal_mul (by dsimp [L]; positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [L]
    calc
      _ = K ^ 2 * C₀ * (3 : ℝ) ^ (2 * K * Real.sqrt γ * ((g b : ℝ) - i)) := by
        rw [show 2 * K * Real.sqrt γ * ((g b : ℝ) - i) =
          K * Real.sqrt γ * ((g b : ℝ) - i) + K * Real.sqrt γ * ((g b : ℝ) - i) by ring,
          Real.rpow_add (by norm_num)]
        ring
      _ ≤ _ := mul_le_mul hC₂ (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (Real.sqrt_nonneg _)) hgap))
        (by positivity) ((by positivity : 0 ≤ 2 * K).trans hC₁)
  let E := B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A
  change (∫⁻ ω, (F ω * F' ω * Z' z ω * Z' z' ω) ^ p ∂μ) ^ (1 / p) ≤ _
  simp_rw [mul_assoc (_ * _) (Z' z _) (Z' z' _)]
  refine hprod.trans ((mul_le_mul' (mul_le_mul' (hF.trans_le hm) (hF'.trans_le hm')) hZprod).trans ?_)
  calc
    (ENNReal.ofReal L * ENNReal.ofReal L) * (ENNReal.ofReal C₀ * A * E) =
        (ENNReal.ofReal L * ENNReal.ofReal L * ENNReal.ofReal C₀) * A * E := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' hconst le_rfl) le_rfl

end

end AZCondensed.Maximal
