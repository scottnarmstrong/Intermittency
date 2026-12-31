module

public import AZCondensed.Maximal.FunctionA.LocalFactor
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.structureFunction
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.FunctionA.Translation
import AZCondensed.Maximal.FunctionA.LocalMeasurability
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The intermediate child-factor moment -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

/-- Completing a law preserves the integral of a measurable nonnegative function. -/
theorem child_lintegral_completion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω : NullMeasurableSpace Ω μ, f ω ∂μ.completion) = ∫⁻ ω, f ω ∂μ := by
  let toRaw : NullMeasurableSpace Ω μ → Ω := fun x ↦ x
  have hm : Measurable toRaw := fun _ h ↦ h.nullMeasurableSet
  have hp : MeasurePreserving toRaw μ.completion μ := ⟨hm, Measure.ext fun s hs ↦
    (Measure.map_apply hm hs).trans rfl⟩
  exact hp.lintegral_comp hf

private theorem lintegral_child_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞) :
    (∫⁻ ω, (c * f ω) ^ p ∂μ) ^ (1 / p) = c * (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one]

private theorem child_interpolation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, f ω ^ (4 * p / 3) ∂μ) ^ (3 / (2 * p)) ≤
      (∫⁻ ω, f ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) * (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hf.pow_const (2 * p)).aemeasurable
    (hf.pow_const p).aemeasurable (show 0 ≤ (1 / 3 : ℝ) by norm_num)
    (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
  have hr (c : ℝ≥0∞) : (c ^ (2 * p)) ^ (1 / 3 : ℝ) * (c ^ p) ^ (2 / 3 : ℝ) =
      c ^ (4 * p / 3) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity : 0 ≤ 2 * p * (1 / 3))
        (by positivity : 0 ≤ p * (2 / 3)),
      show 2 * p * (1 / 3) + p * (2 / 3) = 4 * p / 3 by ring]
  simp_rw [hr] at hh
  refine (ENNReal.rpow_le_rpow hh (by positivity : 0 ≤ 3 / (2 * p))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 3 : ℝ) * (3 / (2 * p)) = 1 / (2 * p) by field_simp,
    show (2 / 3 : ℝ) * (3 / (2 * p)) = 1 / p by field_simp]

/-- Equation (6.24). The intermediate moment of the local factor interpolates between its order p
and order 2p moments. -/
theorem child_observation_factor_moment_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (affine_data_bounds :
      ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
        let W := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
          ENNReal.ofReal (Real.sqrt d * vecNorm ξ) ∧
        oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
          C * vecNorm ξ *
            min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (affine_observation_average_bounds :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
        IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n j : ℤ), n + 2 ≤ j → ∀ (p : ℝ), 2 ≤ p →
        p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
        (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
        let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
        let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
          (fun x ↦ |observationValue n e' obs x
            (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
            (harmonicCubeGrad M y j ω ζ)| ^ p)
        let η := fun x ↦ observationVector M n e' obs y j x ω
        T ξ ^ (1 / p) =
          (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
        T ξ ^ (1 / p) ≤ vecNorm ξ *
          (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
          vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p))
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
    (observationMoment_eq :
      ∀ (γ cstar : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ),
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m))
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
      @Measurable _ _ m _ (maximalAverage M n e' obs p i z)) :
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
    child_observation_factor_le_maximal_of_inputs d hd cstar affine_data_bounds affine_observation_average_bounds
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
  have hle : (inferInstance : MeasurableSpace (ℤ → ShellField d)) ≤
      (inferInstance : MeasurableSpace Ω) := fun _ h ↦ h.nullMeasurableSet
  have hJ' : Measurable J := hJ.nullMeasurable.measurable'
  have hRm : Measurable F := by
    have hRloc := measurable_maximalAverage M γ cstar hM hR n i hi p hp hpr e' he' obs z
    refine hRloc.mono (sup_le ?_ ?_) le_rfl
    · refine iSup_le fun l ↦ iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
      exact (Measurable.comap_le ((ShellField.measurable_eval x).comp (measurable_pi_apply l))).trans hle
    · exact MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs
  have hZm : Measurable Z := by
    rw [show Z = fun ω ↦ J ω ^ (1 / p) + (2 * c) * F ω from funext hZ]
    exact (hJ'.pow_const _).add (measurable_const.mul hRm)
  have hJp : (∫⁻ ω, (J ω ^ (1 / p)) ^ p ∂μ) ^ (1 / p) ≤ B := by
    simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    change (∫⁻ ω : Ω, J₀ ω ∂μ) ^ (1 / p) ≤ B
    rw [child_lintegral_completion _ hJ]
    change observationMoment M n e' obs p i z ^ (1 / p) ≤ B
    rw [(observationMoment_eq γ cstar M hM hR n i hi p hp hpr e' he' obs z).1]
    exact (le_iSup (fun j : Fin (k + 1) ↦ S (g j) ^ (1 / p)) a).trans (le_max_right _ _)
  have hRa : (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ A := by
    change (∫⁻ ω, maximalAverage M n e' obs p i z ω ^ (2 * p) ∂M.P.toMeasure.completion) ^
      (1 / (2 * p)) ≤ _
    rw [maximal_average_lintegral_translate]
    exact (le_iSup (fun j : Fin (k + 1) ↦ (∫⁻ ω : Ω, R (g j) 0 ω ^ (2 * p) ∂μ) ^
      (1 / (2 * p))) a).trans (le_max_right _ _)
  have hRp : (∫⁻ ω, F ω ^ p ∂μ) ^ (1 / p) ≤ A := by
    have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (f := F) (g := fun _ ↦ 1)
      (q := 2 * p) (r := 2 * p) hp0 (by linarith) (by field_simp; ring)
      μ hRm.aemeasurable aemeasurable_const
    have hμ : μ Set.univ = 1 := M.P.2.measure_univ
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hμ] at h
    exact h.trans hRa
  have hZp : (∫⁻ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤ B + (2 * c) * A := by
    simp_rw [hZ]
    refine (ENNReal.lintegral_Lp_add_le (hJ'.pow_const _).aemeasurable
      (measurable_const.mul hRm).aemeasurable (by linarith : 1 ≤ p)).trans ?_
    simp only [Pi.mul_apply]
    rw [lintegral_child_scale hRm hp0]
    exact add_le_add hJp (mul_le_mul' le_rfl hRp)
  have hZ2p : (∫⁻ ω, Z ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ ENNReal.ofReal C * A := by
    calc
      _ ≤ (∫⁻ ω, (ENNReal.ofReal C * F ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) := by
        exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
          ENNReal.rpow_le_rpow (hdom γ hγ hsmall M hM hR n i hi p hp hpr e' he' obs z ω)
            (by positivity)) (by positivity)
      _ = ENNReal.ofReal C * (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) :=
        lintegral_child_scale hRm (by positivity) _
      _ ≤ _ := mul_le_mul' le_rfl hRa
  refine (child_interpolation hZm hp0).trans ((mul_le_mul' hZ2p hZp).trans ?_)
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

end AZCondensed.Maximal
