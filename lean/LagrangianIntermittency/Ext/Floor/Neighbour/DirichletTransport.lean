module

public import SpontaneousStochasticity.Brown.Dirichlet
import LagrangianIntermittency.Ext.Floor.Neighbour.DirichletLower
import LagrangianIntermittency.Ext.Floor.Neighbour.DirichletUpper
import SpontaneousStochasticity.Scale.WeakTransport
import SpontaneousStochasticity.Gridholder.ABK
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Exports.HomogenizationP3
import AnomalousScaling.Exports.LagrangianP2
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Affine scaling of the scalar indicator comparator

For `sections/06-floor.tex:135`, pull both the equation and the half-tile
volume condition back to the unit cube using the same affine map. -/

public section

open MeasureTheory Homogenization SpontaneousStochasticity
open DivergenceFormProcess.Form Algsuperdiff.Section5.Support
open scoped ENNReal Pointwise

namespace LagrangianIntermittency.Floor.Neighbour

variable {d : ℕ}

private noncomputable def cubeAffine (z : Vec d) {r : ℝ} (hr : 0 < r) : Vec d ≃ᵐ Vec d :=
  (MeasurableEquiv.smul₀ r hr.ne').trans (Homeomorph.addRight z).toMeasurableEquiv

private theorem cubeAffine_image (z : Vec d) {r : ℝ} (hr : 0 < r) (S : Set (Vec d)) :
    cubeAffine z hr '' S = translateSet z (r • S) := by
  rw [← image_addRight_eq_translateSet, ← Set.image_smul, Set.image_image]
  rfl

private theorem cubeAffine_map (z : Vec d) {r : ℝ} (hr : 0 < r) (S : Set (Vec d)) :
    Measure.map (cubeAffine z hr) (volume.restrict S) =
      ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict (cubeAffine z hr '' S) := by
  rw [cubeAffine_image]
  change Measure.map ((fun x : Vec d => x + z) ∘ (fun x : Vec d => r • x)) _ = _
  have hadd : Measurable (fun x : Vec d => x + z) := measurable_id.add_const z
  rw [← Measure.map_map hadd (measurable_const_smul r),
    map_smul_volume_restrict hr, Measure.map_smul,
    (measurePreserving_addRight_restrict_translateSet z (r • S)).map_eq]
  exact hadd.aemeasurable

private theorem indicator_pullback (z : Vec d) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (Q E : Set (Vec d)) (hE : MeasurableSet E)
    (w : H10Function (translateSet z (r • Q)))
    (hw : IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) _
      (E.indicator (fun _ => σ * (r ^ 2)⁻¹)) w.toH1Function)
    (hQ : IsOpenBoundedConvexDomain Q) :
    let F := cubeAffine z hr
    let v := (w.untranslate z).unscale hr
    IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) Q
      ((F ⁻¹' E).indicator (fun _ => 1)) v.toH1Function := by
  classical
  dsimp only
  let F := cubeAffine z hr
  let v := (w.untranslate z).unscale hr
  let E' := F ⁻¹' E
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  refine ⟨(memLp_const (1 : ℝ)).indicator (F.measurable hE), fun φ => ?_⟩
  have hscale : r⁻¹ • (r • Q) = Q := by
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let φ' : H10Function (r⁻¹ • (r • Q)) := hscale.symm ▸ φ
  have hcast {A B : Set (Vec d)} (h : A = B) (p : H10Function A) :
      (h ▸ p : H10Function B).toH1Function.toFun = p.toH1Function.toFun ∧
        (h ▸ p : H10Function B).toH1Function.grad = p.toH1Function.grad := by
    cases h
    exact ⟨rfl, rfl⟩
  obtain ⟨hφ'val, hφ'grad⟩ : φ'.toH1Function.toFun = φ.toH1Function.toFun ∧
      φ'.toH1Function.grad = φ.toH1Function.grad := hcast hscale.symm φ
  let ψ := (φ'.unscale (inv_pos.mpr hr)).translate z
  have hψ (x : Vec d) : ψ.toH1Function.toFun (F x) = φ.toH1Function.toFun x ∧
      ψ.toH1Function.grad (F x) = r⁻¹ • φ.toH1Function.grad x := by
    change ψ.toH1Function.toFun (r • x + z) = _ ∧ ψ.toH1Function.grad (r • x + z) = _
    simp only [ψ, H10Function.translate_toH1Function, H1Function.translate_toFun,
      H1Function.translate_grad, add_sub_cancel_right, H10Function.unscale_toH1Function,
      H1Function.unscale_toFun, H1Function.unscale_grad, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, hφ'val, hφ'grad, and_self]
  have hchange (p : Vec d → ℝ) :
      (∫ x in Q, p (F x)) = (r ^ d)⁻¹ * ∫ x in translateSet z (r • Q), p x := by
    rw [← integral_map_equiv F, cubeAffine_map, cubeAffine_image, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have htest := congrArg (fun t : ℝ => (r ^ d)⁻¹ * t) (hw.2 ψ)
  rw [← hchange, ← hchange] at htest
  have hleft (x : Vec d) :
      vecDot (matVecMul (σ • (1 : Mat d)) (w.toH1Function.grad (F x)))
          (ψ.toH1Function.grad (F x)) =
        (σ * r⁻¹) * vecDot (w.toH1Function.grad (F x)) (φ.toH1Function.grad x) := by
    rw [(hψ x).2, matVecMul_smul_one, vecDot_smul_left, vecDot_smul_right]
    ring
  have hright (x : Vec d) :
      E.indicator (fun _ => σ * (r ^ 2)⁻¹) (F x) * ψ.toH1Function.toFun (F x) =
        (σ * (r ^ 2)⁻¹) * (E'.indicator (fun _ => 1) x * φ.toH1Function.toFun x) := by
    rw [(hψ x).1, Set.indicator_apply, Set.indicator_apply]
    change (if F x ∈ E then _ else _) * _ = _ * ((if F x ∈ E then _ else _) * _)
    split_ifs <;> simp only [one_mul, zero_mul, mul_zero]
  have hv (x : Vec d) : v.toH1Function.grad x = r • w.toH1Function.grad (F x) := by
    rfl
  simp only [hleft, hright, integral_const_mul] at htest
  change (∫ x in Q, vecDot (matVecMul (1 : Mat d) (v.toH1Function.grad x))
    (φ.toH1Function.grad x)) = ∫ x in Q, E'.indicator (fun _ => 1) x * φ.toH1Function.toFun x
  simp only [matVecMul_one, hv, vecDot_smul_left, integral_const_mul]
  apply mul_left_cancel₀ (show σ * (r ^ 2)⁻¹ ≠ 0 by positivity)
  have hc : σ * (r ^ 2)⁻¹ * r = σ * r⁻¹ := by field_simp
  rwa [← mul_assoc, hc]

/-- At every center and side length, the normalized indicator solution
has the unit upper bound and the same positive interior lower bound as
the unit-cube solution. -/
theorem indicator_poisson_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ β : ℝ, 0 < β ∧ ∀ (z : Vec d) {r σ : ℝ}, 0 < r → 0 < σ →
      ∀ E : Set (Vec d), MeasurableSet E →
      E ⊆ Metric.closedBall z (r / 18) →
      volume (Metric.closedBall z (r / 18)) ≤ 2 * volume E →
      ∀ w : H10Function (openCube z r),
        IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) (openCube z r)
          (E.indicator (fun _ => σ * (r ^ 2)⁻¹)) w.toH1Function →
        (∀ᵐ x ∂volume.restrict (openCube z r), w.toH1Function x ≤ 1 / 8) ∧
          ∀ᵐ x ∂volume.restrict (Metric.closedBall z (r / 3)), β ≤ w.toH1Function x := by
  classical
  obtain ⟨β, hβ, hlower⟩ := floor_unitCube_indicator_poisson_lower d hd
  refine ⟨β, hβ, ?_⟩
  intro z r σ hr hσ E hE hsub hvol w hw
  let Q := openCube (0 : Vec d) 1
  let F := cubeAffine z hr
  let E' := F ⁻¹' E
  have hcube : openCube z r = translateSet z (r • Q) := by
    simpa only [sub_self, smul_zero, div_self hr.ne'] using Scale.openCube_eq_affine_image z z r hr
  have hball (a : ℝ) :
      F '' Metric.closedBall (0 : Vec d) a = Metric.closedBall z (r * a) := by
    rw [cubeAffine_image, smul_closedBall' hr.ne' _ _, smul_zero, Real.norm_eq_abs, abs_of_pos hr]
    ext x
    simp only [mem_translateSet_iff_sub_mem, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  have htile : F '' Metric.closedBall (0 : Vec d) (1 / 18) = Metric.closedBall z (r / 18) := by
    rw [hball, mul_one_div]
  have hinner : F '' Metric.closedBall (0 : Vec d) (1 / 3) = Metric.closedBall z (r / 3) := by
    rw [hball, mul_one_div]
  have hsub' : E' ⊆ Metric.closedBall (0 : Vec d) (1 / 18) := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := htile.symm ▸ hsub hx
    exact F.injective heq ▸ hy
  have hvolimage (S : Set (Vec d)) :
      volume S = ENNReal.ofReal ((r ^ d)⁻¹) * volume (F '' S) := by
    have hh := congrArg (fun μ : Measure (Vec d) => μ Set.univ) (cubeAffine_map z hr S)
    change Measure.map F (volume.restrict S) Set.univ = _ at hh
    simpa only [F.map_apply, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] using hh
  have hEimage : F '' E' = E := Set.image_preimage_eq E F.surjective
  have hvol' : volume (Metric.closedBall (0 : Vec d) (1 / 18)) ≤ 2 * volume E' := by
    rw [hvolimage _, hvolimage E', htile, hEimage,
      mul_left_comm (2 : ℝ≥0∞)]
    exact mul_le_mul' le_rfl hvol
  revert hw w
  rw [hcube]
  intro w hw
  let v := (w.untranslate z).unscale hr
  have hv := indicator_pullback z hr hσ Q E hE w hw (Resolvent.killed_openCube_domain 0 1)
  have hvload : ∀ x ∈ Q, E'.indicator (fun _ => (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x _
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hUpper := (floor_unitCube_poisson_bounds hd 0 hvload v hv).mono fun _ hx => hx.2
  have hUnit : Q = openCubeSet (originCube d 0) := by
    simpa only [zpow_zero, cubeSetAt_zero_eq_openCubeSet] using
      (Gridholder.gridholder_cubeSetAt_eq_openCube (0 : Vec d) 0).symm
  have hLower (p : H10Function Q)
      (hp : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) Q
        (E'.indicator (fun _ => 1)) p.toH1Function) :
      ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Vec d) (1 / 3)), β ≤ p.toH1Function x := by
    revert hp p
    rw [hUnit]
    exact hlower E' (F.measurable hE) hsub' hvol'
  have transfer {S : Set (Vec d)} {P : Vec d → Prop}
      (h : ∀ᵐ x ∂volume.restrict S, P (F x)) : ∀ᵐ x ∂volume.restrict (F '' S), P x := by
    have hh := F.measurableEmbedding.ae_map_iff.mpr h
    rw [cubeAffine_map, Measure.ae_ennreal_smul_measure_iff (by positivity)] at hh
    exact hh
  constructor
  · have h := transfer (P := fun x => w.toH1Function x ≤ 1 / 8) hUpper
    change ∀ᵐ x ∂volume.restrict (cubeAffine z hr '' Q), w.toH1Function x ≤ 1 / 8 at h
    rwa [cubeAffine_image] at h
  · have h := transfer (P := fun x => β ≤ w.toH1Function x) (hLower v hv)
    rwa [hinner] at h

end LagrangianIntermittency.Floor.Neighbour
