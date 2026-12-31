module

public import SpontaneousStochasticity.Localexit.PoissonComparison
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import AnomalousScaling.Exports.HomogenizationP3

/-! # The slab barrier for the Poisson problem on the unit cube: the slab lemmas of SS at the origin, and the comparison with the barrier for a load `g ≤ 1`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form SpontaneousStochasticity
open Algsuperdiff.Section5.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The barrier `1/8 - x_i²/2` of the unit cube (adapted from SS, `Localexit/PoissonBarriers.lean`). -/
noncomputable def ivpre_slab (i : Fin d) (x : Vec d) : ℝ := 1 / 8 - (1 / 2) * (x i) ^ 2

/-- The barrier is twice continuously differentiable (adapted from SS, `Localexit/PoissonBarriers.lean`). -/
theorem ivpre_slab_smooth (i : Fin d) : ContDiff ℝ 2 (ivpre_slab i) := by unfold ivpre_slab; fun_prop

/-- The barrier solves `Δw = -1` (adapted from SS, `Localexit/PoissonBarriers.lean`). -/
theorem ivpre_slab_div (i : Fin d) (x : Vec d) :
    vecFieldDiv (fun x j => fderiv ℝ (ivpre_slab i) x (basisVec j)) x = -1 := by
  have hcoord (j : Fin d) : (fun x => fderiv ℝ (ivpre_slab i) x (basisVec j)) =
      if j = i then fun x => -(x i) else fun _ => 0 := by
    funext w
    have hc : DifferentiableAt ℝ (fun x : Vec d => (x i) ^ 2) w := by fun_prop
    have h := fderiv_coord_sub_const_sq_apply_basisVec i j 0 w
    simp only [Pi.zero_apply, sub_zero] at h
    unfold ivpre_slab
    rw [fderiv_const_sub, fderiv_const_mul hc, neg_apply, smul_apply, h]
    split_ifs <;> simp
  unfold vecFieldDiv
  simp_rw [hcoord]
  rw [Finset.sum_eq_single i]
  · have h := fderiv_coord_sub_const_apply_basisVec i i 0 x
    simp only [Pi.zero_apply, sub_zero] at h
    rw [ite_eq_left rfl, fderiv_fun_neg, neg_apply, h]
    simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The barrier is nonnegative on the unit cube (adapted from SS, `Localexit/PoissonBarriers.lean`). -/
theorem ivpre_slab_nonneg (i : Fin d) {x : Vec d} (hx : x ∈ openCube (0 : Vec d) 1) :
    0 ≤ ivpre_slab i x := by
  have hi := hx i (Set.mem_univ _)
  simp only [Pi.zero_apply, zero_add, zero_sub] at hi
  unfold ivpre_slab
  nlinarith [hi.1, hi.2]

/-- Upper bound for `-Δw = g`, `g ≤ 1`, with zero trace on the unit cube (no continuous representative).
Adapted from SS, `Localexit/PoissonBarriers.lean`. -/
theorem ivpre_poisson_le [NeZero d] {g : Vec d → ℝ} {w : H10Function (openCube (0 : Vec d) 1)}
    (hw : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube (0 : Vec d) 1) g w.toH1Function)
    (hg : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), g x ≤ 1) :
    ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 1), w.toH1Function.toFun x ≤ 1 / 8 := by
  let Q := openCube (0 : Vec d) 1
  let i : Fin d := ⟨0, NeZero.pos d⟩
  have hQ := Trace.trace_openCube_domain (0 : Vec d) 1
  have hg' : (fun x => min (g x) 1) =ᵐ[volume.restrict Q] g := by
    filter_upwards [hg] with x hx using min_eq_left hx
  have hw' : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) Q (fun x => min (g x) 1)
      w.toH1Function :=
    ⟨hw.1.ae_eq hg'.symm, fun φ ↦ (hw.2 φ).trans (integral_congr_ae
      (by filter_upwards [hg'] with x hx using by rw [hx]))⟩
  let s := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    ((ivpre_slab_smooth i).of_le (by norm_num))
  have hs := Localexit.localexit_smooth_poisson hQ (ivpre_slab_smooth i)
  simp only [ivpre_slab_div, neg_neg] at hs
  have hq : MemH10 Q (fun x => max ((-s).toFun x) 0) := by
    obtain ⟨p, hp, _⟩ := exists_h1_max_sub_const hQ (-s) 0
    simp only [sub_zero] at hp
    rw [← hp]
    refine memH10_of_ae_eq_h10 hQ p 0 (ae_restrict_of_forall_mem hQ.isOpen.measurableSet ?_)
    intro x hx
    rw [hp]
    simp only [H1Function.neg_toFun, show (0 : H10Function Q).toH1Function = 0 from rfl,
      H1Function.zero_toFun, Pi.zero_apply]
    change max (-ivpre_slab i x) 0 = 0
    exact max_eq_right (neg_nonpos.mpr (ivpre_slab_nonneg i hx))
  have htrace : MemH10 Q (fun x => (w.toH1Function - s).toFun x - (-s).toFun x) := by
    convert w.memH10 using 1
    funext x
    simp only [H1Function.sub_toFun, H1Function.neg_toFun]
    ring
  have hp : MemH10 Q (fun x => max ((w.toH1Function - s).toFun x) 0) := by
    have h := memH10_max_sub_matched hQ (w.toH1Function - s) (-s) htrace 0
    simp only [sub_zero] at h
    convert memH10_add h hq using 1
    funext x
    exact (sub_add_cancel _ _).symm
  have hc := Localexit.localexit_poisson_compare hQ hw' hs (fun x _ => min_le_right _ _) (by
    simpa only [H1Function.sub_toFun, Pi.sub_apply] using hp)
  filter_upwards [hc] with x hx
  exact hx.trans (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _)))

end IntermittentField
