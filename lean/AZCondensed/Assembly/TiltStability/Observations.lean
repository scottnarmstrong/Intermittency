module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Model.Obs.Observations
import AZCondensed.Model.Obs2.Measurable
import AZCondensed.Model.Obs2.Identity
import all AZCondensed.Model.Meas.Pullback -- for the localShellSigma equation
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.TwoLevel.StartupB.Measurable

/-! The observation interfaces used by the Taylor estimates. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

private theorem tilt_window_eq {d : ℕ} (y : Vec d) (n : ℤ) :
    {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6} =
      Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) := by
  ext x
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs]
  rw [show 5 * (3 : ℝ) ^ n / 6 = 5 / 6 * (3 : ℝ) ^ n by ring]

private theorem tilt_observation_cube_mono {d : ℕ} (z : Vec d) (m : ℤ) :
    cube z (m - 1) ⊆ cube z m := by
  rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero,
    mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem tilt_increment_offset_continuous {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : vecNorm e' = 1)
    (r : ℝ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (ω : ℤ → ShellField d) :
    Continuous (fun υ : cube (0 : Vec d) 0 ↦
      observationVector M n e' (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) z m y ω) := by
  let V := cube (0 : Vec d) 0
  let x₀ (υ : V) := y + (3 : ℝ) ^ n • υ.val
  let x₁ (υ : V) := x₀ υ + r • e'
  have hinside (υ : V) : x₀ υ ∈ cube z m ∧ x₁ υ ∈ cube z m := by
    obtain ⟨hK, _, h₀, h₁⟩ := Model.observationWindow_geometry n m z y e' υ.val r
      hm hz hy hyz he hr.1 hr.2 υ.property
    exact ⟨tilt_observation_cube_mono z m (hK h₀), tilt_observation_cube_mono z m (hK h₁)⟩
  have hc₀ : Continuous x₀ := continuous_const.add
    (continuous_subtype_val.const_smul ((3 : ℝ) ^ n) :
      Continuous (fun υ : V ↦ (3 : ℝ) ^ n • (υ.val : Vec d)))
  have hc₁ : Continuous x₁ := hc₀.add continuous_const
  change Continuous (fun υ : V ↦ _)
  apply continuous_pi
  intro i
  have hu := (harmonicCubeFun_continuousRepresentative M z m ω (Pi.single i 1)).1
  exact ((hu.comp_continuous hc₁ (fun υ ↦ (hinside υ).2)).sub
    (hu.comp_continuous hc₀ (fun υ ↦ (hinside υ).1))).div_const r

private theorem tilt_measurable_swap_uncurry {Ω V E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V] [MeasurableSpace V]
    [SecondCountableTopology V] [OpensMeasurableSpace V] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : V → Ω → E} (hc : ∀ ω, Continuous (fun υ ↦ F υ ω))
    (hm : ∀ υ, Measurable (F υ)) :
    Measurable (fun t : Ω × V ↦ F t.2 t.1) :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap

private theorem tilt_increment_joint_measurable {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : vecNorm e' = 1)
    (r : ℝ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) :
    Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
      observationVector M n e' (some ⟨(r, t.2.val), hr.1, hr.2, t.2.property⟩) z m y t.1) := by
  let V := cube (0 : Vec d) 0
  let F (υ : V) (ω : ℤ → ShellField d) :=
    observationVector M n e' (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) z m y ω
  have hsection (υ : V) : Measurable (F υ) :=
    TwoLevel.measurable_startup_observation_of_inner M n m z y e'
      (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) hm hyz he
  have hcontinuous (ω : ℤ → ShellField d) : Continuous (fun υ ↦ F υ ω) :=
    tilt_increment_offset_continuous M n m z y e' hm hz hy hyz he r hr ω
  change Measurable (fun t : (ℤ → ShellField d) × V ↦ F t.2 t.1)
  exact tilt_measurable_swap_uncurry (F := F) hcontinuous hsection

/-- Lemma 3.5 in the coordinate-window formulation used by the Taylor estimates. -/
theorem tilt_stability_observations :
  let shellRestrictionSigma {d : ℕ} (L : ℤ) (U : Set (Vec d)) :
      MeasurableSpace (ℤ → ShellField d) :=
    ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
  let completedShellRestrictionSigma {d : ℕ} (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
      MeasurableSpace (ℤ → ShellField d) :=
    shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
  let observationNeighborhood {d : ℕ} (y : Vec d) (n : ℤ) : Set (Vec d) :=
    {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
  ∀ (d : ℕ) [NeZero d],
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
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ) := by
  dsimp only
  intro d hd
  cases d with
  | zero => exact (hd.out rfl).elim
  | succ d =>
    obtain ⟨C, hC, _, _, hbounds⟩ := Model.observations_of_inputs d
    refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
    · intro M γ cstar hM n m z y e' hm hz hy hyz
      have h := Model.observationVectors_measurable M n m z y e' hm hz hy hyz
      refine ⟨TwoLevel.measurable_startup_observationVector M n m z y e' none
        (Model.observation_cube_subset hm hyz) (fun _ hnone ↦ by cases hnone), h.1, ?_⟩
      intro he
      have hzero : (0 : Vec (d + 1)) ∈ cube 0 0 := by
        rw [Prelim.mem_cube_iff_coord]
        simp
      have hlt : (3 : ℝ) ^ (n - 2) < (3 : ℝ) ^ (n - 1) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      refine ⟨?_, fun r hr ↦ ⟨tilt_increment_joint_measurable M n m z y e' hm hz hy hyz he r hr,
        h.2 he r hr.1 hr.2⟩⟩
      rw [tilt_window_eq]
      exact (Model.observationWindow_geometry n m z y e' 0 _ hm hz hy hyz he hlt le_rfl hzero).1
    · intro M γ cstar hM hR n m z e e' hm he he' p hp
      exact Model.cell_observation_moment_eq M n m _ e e' p hR hm ⟨z, rfl⟩ he he' hp
    · intro n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu
      have h := hbounds n m z y e' υ r hm hz hy hyz he hr hr' hυ
      have hb := ((isCompact_closedBall _ _).image_of_continuousOn
        (hu.mono (h.1.trans (tilt_observation_cube_mono z m)))).isBounded
      rw [tilt_window_eq, ← Real.diam_eq hb]
      exact h.2.1 u hu
    · classical
      intro Ω _ μ _ n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu hU q hq
      let U := cube z m
      have hUset : MeasurableSet U := (Model.cube_isDomain z m).1.measurableSet
      let v (ω : Ω) : H1Function U :=
        { u ω with
          toFun := U.indicator (u ω).toFun
          memL2 := (memLp_congr_ae ((ae_restrict_mem hUset).mono fun _ hx ↦
            Set.indicator_of_mem hx _)).2 (u ω).memL2
          hasWeakGradient := fun i φ hφ hc hs ↦
            (setIntegral_congr_fun hUset fun x hx ↦ by rw [Set.indicator_of_mem hx]).trans
              ((u ω).hasWeakGradient i φ hφ hc hs) }
      have hv : ∀ ω, ContinuousOn (v ω).toFun U := fun ω ↦
        (hu ω).congr fun _ hx ↦ Set.indicator_of_mem hx _
      have hV : Measurable (fun t : Ω × Vec (d + 1) ↦ (v t.1).toFun t.2) := by
        have hdom : MeasurableSet {t : Ω × Vec (d + 1) | t.2 ∈ U} := measurable_snd hUset
        have hrestrict : Measurable (fun t : {t : Ω × Vec (d + 1) | t.2 ∈ U} ↦
            (u t.val.1).toFun t.val.2) :=
          hU.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk (h := fun t ↦ t.property)))
        simpa only [v, Set.indicator, Set.mem_ofPred_eq, dite_eq_ite] using
          hrestrict.dite (g := fun _ ↦ (0 : ℝ)) measurable_const hdom
      have hgeo := Model.observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
      have hK : Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ⊆ U :=
        hgeo.1.trans (tilt_observation_cube_mono z m)
      have h₀ : y + (3 : ℝ) ^ n • υ ∈ U := hK hgeo.2.2.1
      have h₁ : y + (3 : ℝ) ^ n • υ + r • e' ∈ U := hK hgeo.2.2.2
      have hsub (x : Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)) : x.val ∈ U := hK x.property
      have hbound := (hbounds n m z y e' υ r hm hz hy hyz he hr hr' hυ).2.2 μ v hv hV q hq
      simp only [v, Set.indicator_of_mem h₀, Set.indicator_of_mem h₁,
        Set.indicator_of_mem (hsub _)] at hbound
      rw [tilt_window_eq, ← iSup_subtype'' _ (fun x ↦ eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)]
      exact hbound

end AZCondensed.Assembly
