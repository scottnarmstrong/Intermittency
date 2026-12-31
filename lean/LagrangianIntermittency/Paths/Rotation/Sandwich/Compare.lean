module

public import LagrangianIntermittency.Paths.Rotation.Sandwich.Weak
public import LagrangianIntermittency.Paths.Rotation.Sandwich.Geometry
public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Viscous.Tests.Cube
public import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Viscous.Data.Series

/-!
# The sandwich step (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

For two samples `j, j'` whose anchored streams are related by `k̃' = Rᵗ k̃(R ·) R`, the one-step cube
resolvent of `j'` on `Q_m` is at most the one of `j` on `Q_{m+d}` composed with `R`, for nonnegative
loads.  Proof: transport the `Q_{m+d}` solution by `R` (B1.1; it solves the equation of `j'` on
`R⁻¹Q_{m+d} ⊇ Q_m`) and compare on the convex domains with SS's `killedWeak_domain_mono`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
  SpontaneousStochasticity SpontaneousStochasticity.Viscous MarkovProcess.Semigroup
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Paths

variable {d : ℕ} {γ : ℝ}

/-- The one-step cube iterate carries the weak equation with the ambient load `g`. -/
private theorem lirotB1_cubeIterate_spec [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν : {v : ℝ // 0 < v})
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : PositiveShift) (g : Vec d →ᵇ ℝ) :
    ∃ u : H10Function (openCube z r),
      (u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)]
        fun x => viscousCubeIterate hd hγ j ν z hr [(lam, restrictBCF (openCube z r) g)] x) ∧
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hγ j x)
        (openCube z r) (fun x => g x - lam * u.toH1Function.toFun x) u.toH1Function := by
  classical
  have hone (x : Vec d) {Q : Set (Vec d)} (f : Q →ᵇ ℝ) (hx : x ∈ Q) :
      extendCubeDatum Q f x = f ⟨x, hx⟩ := by
    rw [extendCubeDatum_apply, dite_eq_left hx]
  obtain ⟨-, u, hu, hw⟩ := viscousCubeRep_spec hγ j ν hd z hr lam lam.2.le
    (extendCubeDatum (openCube z r) (restrictBCF (openCube z r) g *
      restrictCubeContinuous z r (ContinuousMap.const _ 1)))
    (measurable_extendCubeDatum z r _) (abs_extendCubeDatum_le_norm z r _)
  refine ⟨u, hu, ?_⟩
  rw [funext (viscousAnalyticData_a hγ j ν hd)] at hw
  refine IsScalarForcedWeakSolution.congr_datum hw ?_
  refine (ae_restrict_iff' (viscousCube_domain z r).isOpen.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => ?_)
  beta_reduce
  rw [hone x _ hx]
  simp [restrictBCF, restrictCubeContinuous]

private theorem lirotB1_coeff {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (ν : ℝ)
    {k k' : Mat d} (hk : k' = matTranspose R * k * R) :
    ν • (1 : Mat d) + k' = matTranspose R * (ν • (1 : Mat d) + k) * R := by
  rw [hk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    orthogonal_transpose_mul hR]

/-- A.e. `≤` of continuous functions on an open set gives `≤` everywhere on it. -/
private theorem lirotB1_le_of_ae_le {U : Set (Vec d)} (hU : IsOpen U) {f g : Vec d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ᵐ x ∂volume.restrict U, f x ≤ g x) {y : Vec d}
    (hy : y ∈ U) : f y ≤ g y := by
  have := Measure.eqOn_open_of_ae_eq (f := fun x => max (f x) (g x)) (g := g)
    (h.mono fun x hx => max_eq_right hx) hU (hf.max hg).continuousOn hg.continuousOn hy
  exact le_of_max_le_left this.le

/-- B1.3: the sandwich step, generic in two samples related by `R`. -/
theorem lirotB1_cubeIterate_le [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j j' : OmegaReg d γ} (ν : {v : ℝ // 0 < v}) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hjj' : ∀ x, anchoredStream hγ j' x = matTranspose R * anchoredStream hγ j (matVecMul R x) * R)
    (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) (m : ℕ) {y : Vec d}
    (hy : y ∈ openCube 0 (2 * 3 ^ m)) :
    viscousCubeIterate hd hγ j' ν 0 (r := 2 * 3 ^ m) (by positivity)
        [(lam, restrictBCF (openCube 0 (2 * 3 ^ m)) g)] y ≤
      viscousCubeIterate hd hγ j ν 0 (r := 2 * 3 ^ (m + d)) (by positivity)
        [(lam, restrictBCF (openCube 0 (2 * 3 ^ (m + d))) (g.compContinuous (rotVecMap R)))]
          (matVecMul R y) := by
  have hrm : (0 : ℝ) < 2 * 3 ^ m := by positivity
  have hrM : (0 : ℝ) < 2 * 3 ^ (m + d) := by positivity
  have hQm := viscousCube_domain (0 : Vec d) (2 * 3 ^ m)
  have hQM := viscousCube_domain (0 : Vec d) (2 * 3 ^ (m + d))
  have hV := lirotB1_isOpenBoundedConvexDomain_preimage hR hQM
  have hsub := lirotB1_openCube_subset_preimage hR m
  obtain ⟨u', hu'ae, hu'⟩ := lirotB1_cubeIterate_spec hd hγ j' ν 0 hrm lam g
  obtain ⟨u, huae, hu⟩ := lirotB1_cubeIterate_spec hd hγ j ν 0 hrM lam (g.compContinuous (rotVecMap R))
  have hmp : MeasurePreserving (matVecMul R) (volume.restrict (matVecMul R ⁻¹' openCube (0 : Vec d) (2 * 3 ^ (m + d))))
      (volume.restrict (openCube (0 : Vec d) (2 * 3 ^ (m + d)))) :=
    (measurePreserving_matVecMul_orthogonal hR).restrict_preimage hQM.isOpen.measurableSet
  -- the transported solution
  have hw := (lirotB1_isScalarForcedWeakSolution_iff hR rfl _ _ u.toH1Function
    (H10Function.rotatePull hR rfl u).toH1Function (lirotB1_rotatePull_grad hR rfl u)).2 hu
  have hcoef : (fun x => matTranspose R * (ν.1 • (1 : Mat d) + anchoredStream hγ j (matVecMul R x)) * R) =
      fun x => ν.1 • (1 : Mat d) + anchoredStream hγ j' x :=
    funext fun x => (lirotB1_coeff hR ν.1 (hjj' x)).symm
  rw [hcoef] at hw
  have hw' := IsScalarForcedWeakSolution.congr_datum hw (g' := fun x => g x - lam *
    (H10Function.rotatePull hR rfl u).toH1Function.toFun x) (by
      refine (ae_restrict_iff' hV.isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
      beta_reduce
      rw [lirotB1_rotatePull_toFun]
      change g x - _ = g (matVecMul (matTranspose R) (matVecMul R x)) - _
      rw [matVecMul_transpose_matVecMul hR])
  have hEll := partEllipticity (viscousAnalyticData hγ j' ν hd) hQm
  rw [funext (viscousAnalyticData_a hγ j' ν hd)] at hEll
  have hmono := Resolvent.killedWeak_domain_mono hV hQm ⟨0, by simp [openCube]⟩ hsub ν.2 lam.2.le
    (Filter.Eventually.of_forall (anchoredStream_skew hγ j')) hEll
    (H10Function.rotatePull hR rfl u) u' hw' hu'
    (Filter.Eventually.of_forall fun x => hg x)
  have hqmp := hmp.quasiMeasurePreserving.ae_eq_comp huae
  have hmono2 : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) (2 * 3 ^ m)),
      viscousCubeIterate hd hγ j' ν 0 hrm [(lam, restrictBCF (openCube 0 (2 * 3 ^ m)) g)] x ≤
        viscousCubeIterate hd hγ j ν 0 hrM
          [(lam, restrictBCF (openCube 0 (2 * 3 ^ (m + d))) (g.compContinuous (rotVecMap R)))]
            (matVecMul R x) := by
    filter_upwards [hmono, hu'ae, ae_restrict_of_ae_restrict_of_subset hsub hqmp] with x h1 h2 h3
    rw [← h2]
    refine h1.2.trans_eq ?_
    rw [lirotB1_rotatePull_toFun]
    exact h3
  exact lirotB1_le_of_ae_le hQm.isOpen (ContinuousMap.continuous _)
    ((ContinuousMap.continuous _).comp (Matrix.mulVecLin R).continuous_of_finiteDimensional)
    hmono2 hy

end LagrangianIntermittency.Paths
