module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.CubeEmbedding.Extension
import Homogenization.Sobolev.W1p.ConvexApproxSmoothing.PointwiseBounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The face identity for a continuous Sobolev function on an interior box.
The classical divergence theorem passes to the limit by Sobolev smoothing
and uniform approximation on the box. -/

public section

open MeasureTheory Homogenization Homogenization.H1Function Filter
open scoped ENNReal Topology ContDiff

namespace AZCondensed.Model

private theorem smoothApprox_uniform {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U)
    (hu : ContinuousOn u.toFun (closure U)) {x0 : Vec d} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x0 r ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ U, |(convexApproxSmoothH1 hU u x0 hr n).toFun x - u.toFun x| ≤ δ := by
  let f : C(closure U, ℝ) := ⟨fun x ↦ u.toFun x, continuousOn_iff_continuous_domRestrict.1 hu⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq isClosed_closure
  have hgu : ∀ x ∈ U, g x = u.toFun x := fun x hx ↦
    congrArg (fun h : C(closure U, ℝ) ↦ h ⟨x, subset_closure hx⟩) hg
  let ρ := unitConvexApproxKernel (d := d)
  have hρ : IsConvexApproxKernel ρ := isConvexApproxKernel_unitConvexApproxKernel
  filter_upwards [eventually_forall_abs_unitConvexApproxSequence_sub_le_of_continuous
      hU g.continuous hball hr.le hδ,
    (tendsto_order.1 tendsto_unitConvexApproxScale_zero).2 1 zero_lt_one] with n hn hn' x hx
  have hs : 0 < unitConvexApproxScale n := unitConvexApproxScale_pos_meanZero n
  rw [← hgu x hx, convexApproxSmoothH1_toFun,
    convexApproxSmoothRepresentative_eq_convexApproxSmoothing_of_mem hU hρ hx hball hr hs hn']
  have he : convexApproxSmoothing ρ u.toFun x0 r (unitConvexApproxScale n) x =
      unitConvexApproxSequence g x0 r n x := by
    unfold unitConvexApproxSequence convexApproxSmoothing
    apply setIntegral_congr_fun (isClosed_tsupport ρ).measurableSet
    intro z hz
    simp only [convexApproxIntegrand_apply]
    rw [← hgu _ (convexApproxSample_mem_of_tsupport_subset_closedBall hU hx hball
      hρ.support_subset_closedBall hz hr.le hs.le hn'.le)]
  rw [he]
  exact hn hx

private theorem tendsto_integral_grad_smoothApprox {d : ℕ} {U S : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U) (hS : S ⊆ U)
    {x0 : Vec d} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall x0 r ⊆ U) (i : Fin d) :
    Tendsto (fun n ↦ ∫ x in S, (convexApproxSmoothH1 hU u x0 hr n).grad x i)
      atTop (𝓝 (∫ x in S, u.grad x i)) := by
  let μ := volume.restrict S
  let ν := volume.restrict U
  let ψ := convexApproxSmoothH1 hU u x0 hr
  have hμν : μ ≤ ν := Measure.restrict_mono hS le_rfl
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  have hlim := tendsto_eLpNorm_grad_convexApproxSmoothH1 hU u hr hball i
  apply tendsto_integral_of_L1' (μ := μ)
    (fun x ↦ u.grad x i) (Eventually.of_forall fun n ↦ ((ψ n).gradMemL2 i).integrable one_le_two |>.mono_measure hμν)
  let c : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hc : c ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have hlim' := ENNReal.Tendsto.mul_const (b := c) hlim (Or.inr hc)
  rw [zero_mul] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' ?_ ?_
  · intro n
    exact zero_le
  · intro n
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((((ψ n).gradMemL2 i).sub (u.gradMemL2 i)).aestronglyMeasurable.mono_measure hμν)).trans ?_
    change eLpNorm (fun x ↦ (ψ n).grad x i - u.grad x i) 2 μ * c ≤
      eLpNorm (fun x ↦ (ψ n).grad x i - u.grad x i) 2 ν * c
    gcongr

private theorem tendsto_face_integral_smoothApprox {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U)
    (hu : ContinuousOn u.toFun (closure U)) {x0 : Vec d} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x0 r ⊆ U) {k : ℕ} {S : Set (Vec k)}
    (hS : IsCompact S) {T : Vec k → Vec d} (hT : Continuous T) (hTU : Set.MapsTo T S U) :
    Tendsto (fun n ↦ ∫ x in S, (convexApproxSmoothH1 hU u x0 hr n).toFun (T x))
      atTop (𝓝 (∫ x in S, u.toFun (T x))) := by
  let ψ := convexApproxSmoothH1 hU u x0 hr
  have hψ (n : ℕ) : Continuous (ψ n).toFun := by
    rw [show (ψ n).toFun = convexApproxSmoothRepresentative U (unitConvexApproxKernel (d := d))
        u x0 r (unitConvexApproxScale n) from convexApproxSmoothH1_toFun hU u x0 hr n]
    exact (contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
      isConvexApproxKernel_unitConvexApproxKernel one_le_two u.memL2 hr
      (unitConvexApproxScale_pos_meanZero n)).continuous
  have huc : ContinuousOn (fun x ↦ u.toFun (T x)) S :=
    hu.comp hT.continuousOn (fun x hx ↦ subset_closure (hTU hx))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |u.toFun (T x)| + 1)
    (Eventually.of_forall fun n ↦ ((hψ n).comp hT).aestronglyMeasurable) ?_
    (huc.abs.add continuousOn_const |>.integrableOn_compact hS) ?_
  · filter_upwards [smoothApprox_uniform hU u hu hr hball zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    have hb := abs_add_le ((ψ n).toFun (T x) - u.toFun (T x)) (u.toFun (T x))
    rw [sub_add_cancel] at hb
    linarith only [hb, hn _ (hTU hx)]
  · filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [smoothApprox_uniform hU u hu hr hball (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn _ (hTU hx)).trans_lt (half_lt_self hε)

theorem observation_face_mapsTo_box {d : ℕ} (a b : Vec (d + 1)) (i : Fin (d + 1))
    {t : ℝ} (ht : t ∈ Set.Icc (a i) (b i)) :
    Set.MapsTo (@Fin.insertNth d (fun _ ↦ ℝ) i t)
      (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Set.Icc a b) := by
  intro x hx
  constructor <;> intro j
  · by_cases hj : j = i
    · subst j; simpa only [Fin.insertNth_apply_same] using ht.1
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove]; exact hx.1 k
  · by_cases hj : j = i
    · subst j; simpa only [Fin.insertNth_apply_same] using ht.2
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove]; exact hx.2 k

theorem observation_continuous_insertNth_real {d : ℕ} (i : Fin (d + 1)) (t : ℝ) :
    Continuous (@Fin.insertNth d (fun _ ↦ ℝ) i t) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j; simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ : Vec d ↦ t)
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [Fin.insertNth_apply_succAbove] using (continuous_apply k : Continuous fun x : Vec d ↦ x k)

/-- On an interior closed rectangular box the integral of each weak derivative
is the difference of the integrals of the continuous representative on its faces. -/
theorem integral_grad_box_eq_faces {d : ℕ} {U : Set (Vec (d + 1))}
    (hU : IsOpenBoundedConvexDomain U) (u : H1Function U)
    (hu : ContinuousOn u.toFun (closure U)) {x0 : Vec (d + 1)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x0 r ⊆ U) (a b : Vec (d + 1)) (hab : a ≤ b)
    (hbox : Set.Icc a b ⊆ U) (i : Fin (d + 1)) :
    (∫ x in Set.Icc a b, u.grad x i) =
      (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u.toFun (i.insertNth (b i) x)) -
      ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u.toFun (i.insertNth (a i) x) := by
  classical
  let ψ := convexApproxSmoothH1 hU u x0 hr
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n).toFun := by
    rw [show (ψ n).toFun = convexApproxSmoothRepresentative U (unitConvexApproxKernel (d := d + 1))
        u x0 r (unitConvexApproxScale n) from convexApproxSmoothH1_toFun hU u x0 hr n]
    exact contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
      isConvexApproxKernel_unitConvexApproxKernel one_le_two u.memL2 hr
      (unitConvexApproxScale_pos_meanZero n)
  have hgrad (n : ℕ) (x : Vec (d + 1)) :
      (ψ n).grad x i = fderiv ℝ (ψ n).toFun x (Pi.single i 1) := by
    rw [show (ψ n).grad = _ from convexApproxSmoothH1_grad hU u x0 hr n,
      show (ψ n).toFun = _ from convexApproxSmoothH1_toFun hU u x0 hr n]
    simp [basisVec]
  let S := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hTmem (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) : Set.MapsTo (@Fin.insertNth d (fun _ ↦ ℝ) i t) S U :=
    (observation_face_mapsTo_box a b i ht).mono_right hbox
  have hfront := tendsto_face_integral_smoothApprox hU u hu hr hball (S := S)
    isCompact_Icc (observation_continuous_insertNth_real i (b i)) (hTmem _ ⟨hab i, le_rfl⟩)
  have hback := tendsto_face_integral_smoothApprox hU u hu hr hball (S := S)
    isCompact_Icc (observation_continuous_insertNth_real i (a i)) (hTmem _ ⟨le_rfl, hab i⟩)
  refine tendsto_nhds_unique (tendsto_integral_grad_smoothApprox hU u hbox hr hball i)
    ((hfront.sub hback).congr fun n ↦ ?_)
  let F (j : Fin (d + 1)) : Vec (d + 1) → ℝ := if j = i then (ψ n).toFun else 0
  have hF (j : Fin (d + 1)) : ContDiff ℝ ∞ (F j) := by
    dsimp [F]; split_ifs; exact hψ n; exact contDiff_const
  have hsum (x : Vec (d + 1)) :
      (∑ j, fderiv ℝ (F j) x (Pi.single j 1)) = (ψ n).grad x i := by
    rw [Finset.sum_eq_single i]
    · rw [show F i = (ψ n).toFun by simp [F], hgrad]
    · intro j _ hj; simp [F, hj]
    · simp
  have hi : IntegrableOn (fun x ↦ ∑ j, fderiv ℝ (F j) x (Pi.single j 1)) (Set.Icc a b) := by
    simp_rw [hsum]
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
    exact IntegrableOn.mono_set (((ψ n).gradMemL2 i).integrable one_le_two) hbox
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun j x ↦ fderiv ℝ (F j) x) ∅ Set.countable_empty
    (fun j ↦ (hF j).continuous.continuousOn)
    (fun x _ j ↦ ((hF j).differentiable (by simp) x).hasFDerivAt) hi
  rw [Finset.sum_eq_single i] at hdiv
  · simpa only [hsum, F, ite_eq_left rfl] using hdiv.symm
  · intro j _ hj; simp [F, hj]
  · simp

end AZCondensed.Model
