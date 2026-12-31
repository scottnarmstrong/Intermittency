module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.Measurable
import AnomalousScaling.Ext.Increment.Specification
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Pullback.Solution
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Rigid motions of cutoff solutions and stationarity of increment vectors

The pullback in AZ Lemma 5.2(b) gives a fibrewise equality of the solution
carriers. The endpoint limits extend the translation identity to every shift
in Lemma 14.14(b).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise Topology

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

/-- Pullback of a homogeneous cutoff solution, as an almost-everywhere identity. -/
theorem increment_solutionFun_ae_pullback {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) (l : ℤ)
    {U : Set (Vec d)} (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : cube (0 : Vec d) l = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (fun x ↦ TwoLevel.solutionFun U hU (coeffField ν l ω)
        (coeffField_isUniformlyElliptic hν l ω hU.2.1) ξ 0 (matVecMul R (x + y)))
      =ᵐ[volume.restrict (cube (0 : Vec d) l)] fun x ↦
        TwoLevel.solutionFun (cube (0 : Vec d) l) (cube_isDomain 0 l)
          (coeffField ν l (envPull R y ω))
          (coeffField_isUniformlyElliptic hν l (envPull R y ω) (cube_isDomain 0 l).2.1)
          (matVecMul (matTranspose R) ξ) 0 x + vecDot ξ (matVecMul R y) := by
  let V := cube (0 : Vec d) l
  let hC := cube_isDomain (0 : Vec d) l
  let a := coeffField ν l ω
  let ha := coeffField_isUniformlyElliptic hν l ω hU.2.1
  let b := coeffField ν l (envPull R y ω)
  let hb := coeffField_isUniformlyElliptic hν l (envPull R y ω) hC.2.1
  have he : rigidPull R y a = (b : CoeffField d) := rigidPull_coeffField hR y ν l ω
  have hbe : IsUniformlyElliptic V (rigidPull R y a) := he ▸ hb
  have hg : ∀ᵐ x ∂volume.restrict V, (0 : VectorL2 V) x = rigidPullVec R y (0 : VectorL2 U) x := by
    have hmp := measurePreserving_cubeMotion hR y hV
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_zero (Vec d) 2 (volume.restrict U))] with x hx hx'
    rw [hx, rigidPullVec, hx']
    change (0 : Vec d) = (matTranspose R).mulVec 0
    exact (Matrix.mulVec_zero _).symm
  have h := (solution_rigidPull hR y hUc (isOpenBoundedConvexDomain_cube_zero l) hV hU hC
    ha hbe ξ 0 0 hg).1
  have hrepl (c : CoeffField d) (hc : IsUniformlyElliptic V c) (hc' : c = b) :
      TwoLevel.solutionFun V hC c hc (matVecMul (matTranspose R) ξ) 0 =
        TwoLevel.solutionFun V hC b hb (matVecMul (matTranspose R) ξ) 0 := by
    subst c
    rfl
  change _ =ᵐ[volume.restrict V] fun x ↦ _ + _
  rw [← hrepl _ hbe he]
  exact h

/-- Coordinate increments computed using any integrable continuous coordinate representatives. -/
theorem incrementVector_eq_continuousEndpoints {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (l - 2))
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d)
    (i : Fin d) {v : Vec d → ℝ}
    (hvc : ContinuousOn v (cube (latticePt n z) l))
    (hvi : IntegrableOn v (cube (latticePt n z) l))
    (hva : v =ᵐ[volume.restrict (cube (latticePt n z) l)]
      TwoLevel.solutionFun (cube (latticePt n z) l) (cube_isDomain _ l) (coeffField ν l ω)
        (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1) (Pi.single i 1) 0) :
    let x := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
    incrementVector hν n l hl z z' hz ϑ r hr e' he' ω i = (v (x + r • e') - v x) / r := by
  intro x
  have hx := increment_endpoints_mem_cube hl hz ϑ ((zpow_pos (by norm_num) _).trans hr.1).le hr.2 he'
  have hv (t : Vec d) (ht : t ∈ cube (latticePt n z) l) :=
    tendsto_increment_ballAverage (cube_isDomain (latticePt n z) l).1 hvc hvi hva.symm ht
  rw [incrementVector]
  dsimp only
  rw [(hv x hx.1).limUnder_eq, (hv (x + r • e') hx.2).limUnder_eq]

omit [NeZero d] in
private theorem latticePt_increment_zero (n : ℤ) : latticePt n (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [latticePt]

omit [NeZero d] in
private theorem latticePt_increment_add (n : ℤ) (z y : Fin d → ℤ) :
    latticePt n (z + y) = latticePt n z + latticePt n y := by
  ext i
  simp [latticePt, Int.cast_add, mul_add]

/-- Joint coordinate representatives on an axis-aligned cube. -/
theorem exists_measurable_increment_coordinates (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (c : Vec d) (l : ℤ) :
    ∃ v : Fin d → (ℤ → ShellField d) → Vec d → ℝ,
      (∀ i, Measurable (Function.uncurry (v i))) ∧
      ∀ i ω, ContinuousOn (v i ω) (cube c l) ∧ IntegrableOn (v i ω) (cube c l) ∧
        v i ω =ᵐ[volume.restrict (cube c l)]
          TwoLevel.solutionFun (cube c l) (cube_isDomain c l) (coeffField ν l ω)
            (coeffField_isUniformlyElliptic hν l ω (cube_isDomain c l).2.1) (Pi.single i 1) 0 := by
  choose v hm hv using fun i : Fin d ↦
    exists_measurable_cutoffSolution hd (LocalStability.isOpenBoundedConvexDomain_cube c l)
      (cube_isDomain c l) hν l id
      (fun x _ j k ↦ (measurable_apply_entry x j k).comp (measurable_coeffField ν l))
      (Pi.single i 1)
  exact ⟨v, hm, hv⟩

private theorem measurable_increment_family (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {n l : ℤ} (hl : n + 2 ≤ l) (z : Fin d → ℤ) (ϑ : cube (0 : Vec d) 0)
    {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    (z' : cellIndex d n (l - 2) → Fin d → ℤ)
    (hz' : ∀ y, z' y - z ∈ cellIndex d n (l - 2)) :
    Measurable fun ω y ↦ incrementVector hν n l hl z (z' y) (hz' y) ϑ r hr e' he' ω := by
  obtain ⟨v, hm, hv⟩ := exists_measurable_increment_coordinates hd hν (latticePt n z) l
  refine Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦ ?_
  let x := latticePt n (z' y) + (3 : ℝ) ^ n • ϑ.1
  have heq (ω : ℤ → ShellField d) :=
    incrementVector_eq_continuousEndpoints hν hl z (z' y) (hz' y) ϑ hr he' ω i
      (hv i ω).1 (hv i ω).2.1 (hv i ω).2.2
  have hvx (t : Vec d) : Measurable fun ω ↦ v i ω t :=
    (hm i).comp (measurable_id.prodMk measurable_const)
  change Measurable (fun ω ↦ incrementVector hν n l hl z (z' y) (hz' y) ϑ r hr e' he' ω i)
  rw [funext heq]
  exact ((hvx (x + r • e')).sub (hvx x)).div_const r

/-- The full family of cell increments has a translation invariant law for every shift. -/
theorem increment_family_stationary (hd : 2 ≤ d) (M : ABKModel d) (hrot : IsRotationInvariant M)
    {n l : ℤ} (hl : n + 2 ≤ l) (z : Fin d → ℤ) (ϑ : cube (0 : Vec d) 0)
    {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    let X := fun ω (y : cellIndex d n (l - 2)) ↦
      incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω
    let Y := fun ω (y : cellIndex d n (l - 2)) ↦
      incrementVector M.nu_pos n l hl 0 y (by simp) ϑ r hr e' he' ω
    AEMeasurable X M.P.toMeasure ∧ AEMeasurable Y M.P.toMeasure ∧
      Measure.map X M.P.toMeasure = Measure.map Y M.P.toMeasure := by
  intro X Y
  let c := latticePt n z
  have hmX : Measurable X := measurable_increment_family hd M.nu_pos hl z ϑ hr he'
    (fun y ↦ z + y.1) (fun y ↦ by simp)
  have hmY : Measurable Y := measurable_increment_family hd M.nu_pos hl 0 ϑ hr he'
    Subtype.val (fun y ↦ by simp)
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone (w : Vec d) : matVecMul (1 : Mat d) w = w := Matrix.one_mulVec w
  have hEq : X = Y ∘ envPull 1 c := by
    funext ω y i
    let ω' := envPull 1 c ω
    let U := cube c l
    let V := cube (0 : Vec d) l
    let ξ : Vec d := Pi.single i 1
    obtain ⟨u, huc, hui, hua⟩ := exists_cutoffSolution_continuousOn hd
      (LocalStability.isOpenBoundedConvexDomain_cube c l) (cube_isDomain c l) M.nu_pos l ω ξ
    obtain ⟨v, hvc, hvi, hva⟩ := exists_cutoffSolution_continuousOn hd
      (isOpenBoundedConvexDomain_cube_zero l) (cube_isDomain 0 l) M.nu_pos l ω' ξ
    have hpre : V = (fun x ↦ x + c) ⁻¹' U := by
      have hrot' : rotCube (1 : Mat d) c l = U := by
        rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
      simpa only [hone, hrot'] using cube_zero_eq_preimage_rotCube h1 c l
    have hpre' : V = (fun x ↦ matVecMul (1 : Mat d) (x + c)) ⁻¹' U := by
      simpa only [hone] using hpre
    have hm := measurePreserving_cubeMotion h1 c hpre'
    have hpb := increment_solutionFun_ae_pullback h1 c l
      (LocalStability.isOpenBoundedConvexDomain_cube c l) (cube_isDomain c l) hpre' M.nu_pos ω ξ
    have hae : (fun x ↦ u (x + c)) =ᵐ[volume.restrict V] fun x ↦ v x + vecDot ξ c := by
      filter_upwards [hm.quasiMeasurePreserving.ae hua, hpb, hva] with x hx hp hv
      simp only [hone, matTranspose, Matrix.transpose_one] at hx hp
      rw [hx, hp, hv]
    have hpoint : Set.EqOn (fun x ↦ u (x + c)) (fun x ↦ v x + vecDot ξ c) V :=
      Measure.eqOn_open_of_ae_eq hae (cube_isDomain (0 : Vec d) l).1
        (huc.comp (continuous_id.add continuous_const).continuousOn
          (fun x hx ↦ show x ∈ (fun t ↦ t + c) ⁻¹' U from hpre ▸ hx)) (hvc.add continuousOn_const)
    let x := latticePt n y + (3 : ℝ) ^ n • ϑ.1
    have hx : x ∈ V ∧ x + r • e' ∈ V := by
      simpa only [latticePt_increment_zero] using increment_endpoints_mem_cube hl
        (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ϑ
        ((zpow_pos (by norm_num) _).trans hr.1).le hr.2 he'
    have hX := incrementVector_eq_continuousEndpoints M.nu_pos hl z (z + y) (by simp)
      ϑ hr he' ω i huc hui hua
    have hva' (t : Vec d) (ht : t = 0) : v =ᵐ[volume.restrict (cube t l)]
        TwoLevel.solutionFun (cube t l) (cube_isDomain t l) (coeffField M.nu l ω')
          (coeffField_isUniformlyElliptic M.nu_pos l ω' (cube_isDomain t l).2.1) ξ 0 := by
      subst t
      exact hva
    have hY := incrementVector_eq_continuousEndpoints M.nu_pos hl 0 y (by simp)
      ϑ hr he' ω' i (by simpa only [latticePt_increment_zero] using hvc)
      (by simpa only [latticePt_increment_zero] using hvi)
      (hva' _ (latticePt_increment_zero n))
    change X ω y i = Y ω' y i
    rw [show X ω y i = _ from hX, show Y ω' y i = _ from hY]
    have hbase : latticePt n (z + y.1) + (3 : ℝ) ^ n • ϑ.1 = x + c := by
      rw [latticePt_increment_add]
      dsimp only [x, c]
      abel
    have heq₀ : u (x + c) = v x + vecDot ξ c := hpoint hx.1
    have heq₁ : u (x + r • e' + c) = v (x + r • e') + vecDot ξ c := hpoint hx.2
    rw [hbase, add_right_comm x c, heq₀, heq₁, add_sub_add_right_eq_sub]
  rw [hEq, ← Measure.map_map hmY (measurable_envPull 1 c), map_envPull M hrot h1]

end AnomalousScaling
