module

public import AZCondensed.Maximal.FunctionA.LocalFactor
public import AZCondensed.Frozen.Defs.structureFunction
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.FunctionA.AffineTranslation
import AZCondensed.Maximal.FunctionA.Translation
import AZCondensed.Maximal.FunctionA.LocalMeasurability
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.Grid.Cover
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Locality and translation of the child observation factor -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.Book.Ch01 (volumeAverage_translateSet_eq_comp_addRight)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (volumeAverageVec_congr_ae)
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- Both increment endpoints of a lattice cell lie inside the child cube. -/
theorem child_grid_endpoints {n i : ℤ} (hi : n + 2 ≤ i)
    (b : Fin d → ℤ) (hb : b ∈ cellIndex d n (i - 2)) {e' : Vec d} (he' : vecNorm e' = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (3 : ℝ) ^ (n - 1))
    {υ : Vec d} (hυ : υ ∈ cube 0 0) :
    let x := triadicLatticePoint n b + (3 : ℝ) ^ n • υ
    x ∈ cube 0 i ∧ x + r • e' ∈ cube 0 i := by
  intro x
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hr'' : r ≤ (3 : ℝ) ^ n / 3 := by
    simpa only [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] using hr'
  let u := triadicLatticePoint n b
  have hsub : cube (0 : Vec d) (i - 1) ⊆ cube 0 i :=
    (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
      simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hc : x ∈ Metric.closedBall u (5 / 6 * (3 : ℝ) ^ n) ∧
      x + r • e' ∈ Metric.closedBall u (5 / 6 * (3 : ℝ) ^ n) := by
    have hrad : 0 ≤ 5 / 6 * (3 : ℝ) ^ n := mul_nonneg (by norm_num) hn.le
    simp only [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrad]
    constructor <;> intro l
    · have hυl := Prelim.mem_cube_iff_coord.1 hυ l
      simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hυl
      change |u l + (3 : ℝ) ^ n * υ l - u l| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hn]
      linarith only [mul_le_mul_of_nonneg_left hυl.le hn.le, hn]
    · have hυl := Prelim.mem_cube_iff_coord.1 hυ l
      simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hυl
      have hel : |e' l| ≤ 1 := he' ▸ PiLp.norm_apply_le (WithLp.toLp 2 e') l
      change |u l + (3 : ℝ) ^ n * υ l + r * e' l - u l| ≤ _
      rw [show u l + (3 : ℝ) ^ n * υ l + r * e' l - u l =
        (3 : ℝ) ^ n * υ l + r * e' l by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hn, abs_of_nonneg hr]
      linarith only [mul_le_mul_of_nonneg_left hυl.le hn.le,
        mul_le_of_le_one_right hr hel, hr'']
  exact ⟨hsub (Prelim.observation_region_interior hi hb hc.1).2.2,
    hsub (Prelim.observation_region_interior hi hb hc.2).2.2⟩

private theorem child_observationVector_translate (M : ABKModel d) (n i : ℤ) (hi : n + 2 ≤ i)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (y : Vec d) (b : Fin d → ℤ) (hb : b ∈ cellIndex d n (i - 2)) (ω : ℤ → ShellField d) :
    let x := triadicLatticePoint n b
    observationVector M n e' obs y i (y + x) ω =
      observationVector M n e' obs 0 i x (ShellField.translateSequence y ω) := by
  intro x
  let V := cube y i
  let U := cube (0 : Vec d) i
  have hUV : V = translateSet y U := by rw [maximal_cube_shift, zero_add]
  let a := (coeffField M.nu i ω : CoeffField d)
  let ω' := ShellField.translateSequence y ω
  let a' := (coeffField M.nu i ω' : CoeffField d)
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 i).1, (Model.cube_isDomain 0 i).2.1⟩
  let hV : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain y i).1, (Model.cube_isDomain y i).2.1⟩
  let ha := coeffField_isUniformlyElliptic M.nu_pos i ω hV.2
  let hb' := coeffField_isUniformlyElliptic M.nu_pos i ω' hU.2
  have hshift : (fun x ↦ a (x + y)) = a' := maximal_coeff_shift M i y ω
  let _ : NeZero d := neZero_of_model M
  funext l
  let ξ : Vec d := Pi.single l 1
  let F := harmonicCubeFun M y i ω ξ
  let G := harmonicCubeGrad M y i ω ξ
  let F' := harmonicCubeFun M 0 i ω' ξ
  let G' := harmonicCubeGrad M 0 i ω' ξ
  have htr :
      (fun x ↦ F (x + y)) =ᵐ[volume.restrict U] (fun x ↦ F' x + vecDot ξ y) ∧
      (fun x ↦ G (x + y)) =ᵐ[volume.restrict U] G' := by
    have hb : IsUniformlyElliptic U (fun x ↦ a (x + y)) := by rw [hshift]; exact hb'
    obtain ⟨hv, hg⟩ := affine_solution_translate y hUV hU hV a ha hb ξ
    let b₀ : {a : CoeffField d // IsUniformlyElliptic U a} := ⟨_, hb⟩
    let b₁ : {a : CoeffField d // IsUniformlyElliptic U a} := ⟨_, hb'⟩
    have he : b₀ = b₁ := Subtype.ext hshift
    have hv' := congrArg (fun b : {a : CoeffField d // IsUniformlyElliptic U a} ↦
      solutionFun U hU b.1 b.2 ξ 0) he
    have hg' := congrArg (fun b : {a : CoeffField d // IsUniformlyElliptic U a} ↦
      solutionGrad U hU b.1 b.2 ξ 0) he
    exact ⟨hv.trans (Filter.Eventually.of_forall fun x ↦
      congrArg (· + vecDot ξ y) (congrFun hv' x)), hg.trans (Filter.EventuallyEq.of_eq hg')⟩
  change observationValue n e' obs (y + x) (shrinkingAverageLimit F) G =
    observationValue n e' obs x (shrinkingAverageLimit F') G'
  cases obs with
  | none =>
      have hcell : cube x n ⊆ U := (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
        rw [sub_zero]
        exact (Prelim.latticePoint_margin (show n ≤ i - 2 by omega) hb).trans
          (sub_le_sub_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)) _))
      simp only [observationValue]
      congr 1
      rw [add_comm y x, ← maximal_cube_shift]
      have htran : volumeAverageVec (translateSet y (cube x n)) G =
          volumeAverageVec (cube x n) (fun v ↦ G (v + y)) := by
        funext j
        exact volumeAverage_translateSet_eq_comp_addRight y (cube x n) _
      rw [htran, volumeAverageVec_congr_ae (ae_restrict_of_ae_restrict_of_subset hcell htr.2)]
  | some rv =>
      obtain ⟨hcont, hrep⟩ := harmonicCubeFun_continuousRepresentative M 0 i ω' ξ
      have hf : Set.EqOn (fun s ↦ shrinkingAverageLimit F (s + y))
          (fun s ↦ shrinkingAverageLimit F' s + vecDot ξ y) U := by
        intro s hs
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU.1 s hs
        have hball : euclideanBall s δ ⊆ U := fun _ hz ↦ hsub (euclideanBall_subset_metricBall hδ hz)
        change shrinkingAverageLimit F (s + y) = shrinkingAverageLimit F' s + vecDot ξ y
        rw [← maximal_representative_shift]
        have hrep' : (fun t ↦ shrinkingAverageLimit F' t + vecDot ξ y) =ᵐ[volume.restrict U]
            fun t ↦ F' t + vecDot ξ y := hrep.mono fun _ hz ↦ congrArg (· + vecDot ξ y) hz
        exact shrinkingAverageLimit_eq_of_local hδ ((hcont.mono hball).add continuousOn_const)
          (ae_restrict_of_ae_restrict_of_subset hball (hrep'.trans htr.1.symm))
      obtain ⟨hfirst, hsecond⟩ := child_grid_endpoints hi b hb he'
        ((zpow_pos (by norm_num) _).le.trans rv.2.1.le) rv.2.2.1 rv.2.2.2
      let v := x + (3 : ℝ) ^ n • rv.val.2
      have h₁ : y + x + (3 : ℝ) ^ n • rv.val.2 = v + y := by dsimp [v]; abel
      have h₂ : y + x + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' = v + rv.val.1 • e' + y := by
        dsimp [v]
        abel
      change (shrinkingAverageLimit F (y + x + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e') -
        shrinkingAverageLimit F (y + x + (3 : ℝ) ^ n • rv.val.2)) / rv.val.1 = _
      rw [h₂, h₁]
      have hv₁ := hf hfirst
      have hv₂ := hf hsecond
      change shrinkingAverageLimit F (v + y) = shrinkingAverageLimit F' v + vecDot ξ y at hv₁
      change shrinkingAverageLimit F (v + rv.val.1 • e' + y) =
        shrinkingAverageLimit F' (v + rv.val.1 • e') + vecDot ξ y at hv₂
      rw [hv₁, hv₂, add_sub_add_right_eq_sub]
      rfl

private theorem child_factor_translate (M : ABKModel d) (n i : ℤ) (hi : n + 2 ≤ i)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (p : ℝ) (h : ℤ)
    (z : Fin d → ℤ) (ω : ℤ → ShellField d) :
    let y := triadicLatticePoint (i - 2) z
    childObservationFactor M n e' obs p h i z ω =
      childObservationFactor M n e' obs p h i 0 (ShellField.translateSequence y ω) := by
  intro y
  have h₀ : triadicLatticePoint (d := d) (i - 2) 0 = 0 := by
    funext l
    simp [triadicLatticePoint]
  rw [childObservationFactor, childObservationFactor, h₀, maximal_average_translate M n e' obs p i z ω]
  congr 3
  unfold latticeAverage
  congr 1
  apply finsum_congr
  intro b
  classical
  by_cases hb : b ∈ cellIndex d n (i - 2)
  · simp only [finsum_eq_if, ite_eq_left hb, zero_add]
    change vecNorm (observationVector M n e' obs y i (y + triadicLatticePoint n b) ω) ^ p =
      vecNorm (observationVector M n e' obs 0 i (triadicLatticePoint n b)
        (ShellField.translateSequence y ω)) ^ p
    rw [child_observationVector_translate M n i hi e' he' obs y b hb ω]
  · simp only [finsum_eq_if, ite_eq_right hb]

/-- Proposition 6.3 (Z locality). The local factor is measurable in the restricted shells. The
factors at an admissible translated centre and at the origin have the same law. -/
theorem child_observation_factor_local_law_of_inputs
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
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (n i : ℤ) (hi : n + 2 ≤ i) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (h : ℤ)
    (measurable_maximalAverage :
      ∀ z : Fin d → ℤ,
      let y := triadicLatticePoint (i - 2) z
      let m : MeasurableSpace (ℤ → ShellField d) :=
        (⨆ k ≤ i, ⨆ x ∈ cube y i, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      @Measurable _ _ m _ (maximalAverage M n e' obs p i z)) (z : Fin d → ℤ) :
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let y := triadicLatticePoint (i - 2) z
    let Z := childObservationFactor M n e' obs p h i
    @Measurable _ _ (
      (⨆ k ≤ i, ⨆ x ∈ cube y i, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) _ (Z z) ∧
      Measure.map (fun ω : Ω ↦ Z z ω) μ = Measure.map (fun ω : Ω ↦ Z 0 ω) μ := by
  intro Ω μ y Z
  have hle : (inferInstance : MeasurableSpace (ℤ → ShellField d)) ≤
      (inferInstance : MeasurableSpace Ω) := fun _ h ↦ h.nullMeasurableSet
  have hloc (z' : Fin d → ℤ) :
      let y' := triadicLatticePoint (i - 2) z'
      @Measurable _ _ (
        (⨆ k ≤ i, ⨆ x ∈ cube y' i, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) _ (Z z') := by
    intro y'
    have hJ := (child_observation_mean_measurable_of_inputs observations M γ cstar hM n i hi e'
      he' obs p z').2
    change @Measurable _ _ ((⨆ k ≤ i, ⨆ x ∈ cube y' i, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) _ (fun ω ↦
      ENNReal.ofReal (latticeAverage y' n (i - 2)
        (fun x ↦ vecNorm (observationVector M n e' obs y' i x ω) ^ p)) ^ (1 / p) +
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * maximalAverage M n e' obs p i z' ω)
    exact (hJ.pow_const (1 / p)).add (measurable_const.mul (measurable_maximalAverage z'))
  have hZ₀ : Measurable (fun ω : Ω ↦ Z 0 ω) := by
    refine (hloc 0).mono (sup_le ?_ ?_) le_rfl
    · refine iSup_le fun l ↦ iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
      exact (Measurable.comap_le ((ShellField.measurable_eval x).comp (measurable_pi_apply l))).trans hle
    · exact MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs
  refine ⟨hloc z, ?_⟩
  have htr : (fun ω : Ω ↦ Z z ω) =
      (fun ω : Ω ↦ Z 0 ω) ∘ (ShellField.translateSequence y : Ω → Ω) :=
    funext (child_factor_translate M n i hi e' he' obs p h z)
  have hm := (shell_translate_completion M y).2
  rw [htr]
  exact (Measure.map_map hZ₀ hm.measurable).symm.trans
    (congrArg (Measure.map (fun ω : Ω ↦ Z 0 ω)) hm.map_eq)

end AZCondensed.Maximal
