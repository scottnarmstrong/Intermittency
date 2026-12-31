module

public import MatrixChaos.Composition.Driver.Euler
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-! # Local invertibility and injectivity of continuous differentiable cocycles

On a short time interval the derivative is close to the identity near the current
position. The cocycle and the chain rule propagate this along each trajectory.
-/

public section

open Set Filter
open scoped NNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compFlow_clopen_of_eventually_iff {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ u, ∀ᶠ v in 𝓝 u, v ∈ S ↔ u ∈ S) : IsClopen S := by
  refine ⟨?_, isOpen_iff_mem_nhds.mpr fun u hu => (h u).mono fun v hv => hv.mpr hu⟩
  rw [← isOpen_compl_iff]
  exact isOpen_iff_mem_nhds.mpr fun u hu => (h u).mono fun v hv => fun h' => hu (hv.mp h')

private theorem compFlow_injective_clm_of_norm_sub_lt_one {d : ℕ} {A : E d →L[ℝ] E d}
    (h : ‖A - 1‖ < 1) : Function.Injective A := by
  intro x y he
  have ha : A (x - y) = 0 := by rw [map_sub, he, sub_self]
  have hb := (A - 1).le_opNorm (x - y)
  simp only [sub_apply, one_apply_eq_self,
    ha, zero_sub, norm_neg] at hb
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_le_of_gt (by nlinarith only [mul_pos (sub_pos.mpr h) hp])) hb

private theorem compFlow_time_path {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → E d → E d}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => F p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1}) {s t : ℝ≥0} (x : E d) :
    Continuous (fun u : Icc s t => F s u x) :=
  hF.comp_continuous (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
    fun u => u.2.1

private theorem compFlow_short_derivative_continuous {d : ℕ}
    {J : ℝ≥0 → ℝ≥0 → E d → (E d →L[ℝ] E d)}
    (hJ : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => J p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1}) {s t : ℝ≥0} (u : Icc s t) :
    Continuous (fun p : Icc s t × E d => J (min u.1 p.1.1) (max u.1 p.1.1) p.2) :=
  hJ.comp_continuous
    ((continuous_const.min (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_const.max (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    fun _ => (min_le_left _ _).trans (le_max_left _ _)

private theorem compFlow_diag_derivative {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → E d → E d}
    {J : ℝ≥0 → ℝ≥0 → E d → (E d →L[ℝ] E d)}
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hId : ∀ s, F s s = id) (u : ℝ≥0) (x : E d) : J u u x = 1 := by
  have h := hD u u le_rfl x
  rw [hId] at h
  exact h.unique (hasFDerivAt_id x)

private theorem compFlow_derivative_cocycle {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → E d → E d}
    {J : ℝ≥0 → ℝ≥0 → E d → (E d →L[ℝ] E d)}
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hcomp : ∀ r s t, r ≤ s → s ≤ t → F r t = F s t ∘ F r s)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) (x : E d) :
    J r t x = (J s t (F r s x)).comp (J r s x) := by
  have h := hD r t (hrs.trans hst) x
  rw [hcomp r s t hrs hst] at h
  exact h.unique ((hD s t hst (F r s x)).comp x (hD r s hrs x))

private theorem compFlow_injective_derivative {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → E d → E d}
    {J : ℝ≥0 → ℝ≥0 → E d → (E d →L[ℝ] E d)}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => F p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hJ : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => J p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hId : ∀ s, F s s = id)
    (hcomp : ∀ r s t, r ≤ s → s ≤ t → F r t = F s t ∘ F r s)
    {s t : ℝ≥0} (hst : s ≤ t) (x : E d) : Function.Injective (J s t x) := by
  let I := Icc s t
  let S : Set I := {u | Function.Injective (J s u x)}
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hS : IsClopen S := by
    refine compFlow_clopen_of_eventually_iff fun u => ?_
    let a (v : I) : I := ⟨min u.1 v.1, le_min u.2.1 v.2.1, (min_le_left _ _).trans u.2.2⟩
    have ha : Continuous a :=
      (continuous_const.min continuous_subtype_val).subtype_mk _
    have hcont := (compFlow_short_derivative_continuous hJ u).comp
      (continuous_id.prodMk ((compFlow_time_path hF x).comp ha))
    have hnear : ∀ᶠ v : I in 𝓝 u,
        ‖J (min u.1 v.1) (max u.1 v.1) (F s (a v) x) - 1‖ < 1 := by
      have hh := Metric.continuousAt_iff'.mp (hcont.continuousAt (x := u)) 1 zero_lt_one
      filter_upwards [hh] with v hv
      simpa only [a, min_self, max_self, compFlow_diag_derivative hD hId, dist_eq_norm, id_eq,
        Function.comp_apply] using hv
    filter_upwards [hnear] with v hv
    have hinj := compFlow_injective_clm_of_norm_sub_lt_one hv
    have eq (p q : I) (hpq : p.1 ≤ q.1)
        (hp : Function.Injective (J p q (F s p x))) :
        Function.Injective (J s q x) ↔ Function.Injective (J s p x) := by
      rw [compFlow_derivative_cocycle hD hcomp p.2.1 hpq x]
      exact ⟨fun h _ _ e => h (congrArg (J p q (F s p x)) e), fun h => hp.comp h⟩
    rcases le_total u.1 v.1 with h | h
    · exact eq u v h (by simpa only [a, min_eq_left h, max_eq_right h] using hinj)
    · exact (eq v u h (by simpa only [a, min_eq_right h, max_eq_left h] using hinj)).symm
  have hne : S.Nonempty := ⟨⟨s, le_rfl, hst⟩, by
    change Function.Injective (J s s x)
    rw [compFlow_diag_derivative hD hId]
    exact Function.injective_id⟩
  have ht : (⟨t, hst, le_rfl⟩ : I) ∈ S := by rw [hS.eq_univ hne]; trivial
  exact ht

private theorem compFlow_injective_cocycle {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → E d → E d}
    {J : ℝ≥0 → ℝ≥0 → E d → (E d →L[ℝ] E d)}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => F p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hJ : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × E d => J p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hId : ∀ s, F s s = id)
    (hcomp : ∀ r s t, r ≤ s → s ≤ t → F r t = F s t ∘ F r s)
    {s t : ℝ≥0} (hst : s ≤ t) : Function.Injective (F s t) := by
  intro x y hxy
  let I := Icc s t
  let S : Set I := {u | F s u x = F s u y}
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hS : IsClopen S := by
    refine ⟨isClosed_eq (compFlow_time_path hF x) (compFlow_time_path hF y), ?_⟩
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    let z := F s u x
    have hy : F s u y = z := hu.symm
    obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp
      ((compFlow_short_derivative_continuous hJ u).continuousAt (x := (u, z))) (1 / 2) (by norm_num)
    have hJ' (v : I) (hv : dist v u < ε) (w : E d) (hw : dist w z < ε) :
        ‖J (min u.1 v.1) (max u.1 v.1) w - 1‖ ≤ 1 / 2 := by
      have h := hb (x := (v, w)) (by rw [Prod.dist_eq]; exact max_lt hv hw)
      simpa only [min_self, max_self, compFlow_diag_derivative hD hId, dist_eq_norm]
        using h.le
    have hnear (w : E d) := Metric.continuousAt_iff'.mp
      ((compFlow_time_path hF (s := s) (t := t) w).continuousAt (x := u)) ε hε
    filter_upwards [Metric.ball_mem_nhds u hε, hnear x, hnear y] with v hv hxv hyv
    rw [hy] at hyv
    rcases le_total u.1 v.1 with h | h
    · change F s v x = F s v y
      rw [hcomp s u v u.2.1 h]
      exact congrArg (F u v) hu
    · have hJ'' (w : E d) (hw : w ∈ Metric.ball z ε) : ‖J v u w - 1‖ ≤ 1 / 2 := by
        simpa only [min_eq_right h, max_eq_left h] using hJ' v hv w hw
      have hm (w : E d) : HasFDerivAt (fun z => F v u z - z) (J v u w - 1) w :=
        (hD v u h w).sub (hasFDerivAt_id w)
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hm w).differentiableAt)
        (fun w hw => (hm w).fderiv.symm ▸ hJ'' w hw) (convex_ball z ε) (xs := hxv) (ys := hyv)
      have he : F v u (F s v x) = F v u (F s v y) := by
        have hxy' : F s u x = F s u y := hu
        rw [hcomp s v u v.2.1 h] at hxy'
        exact hxy'
      rw [he, sub_sub_sub_cancel_left] at hd
      change F s v x = F s v y
      have hn : ‖F s v y - F s v x‖ = 0 := by
        rw [norm_sub_rev (F s v x) (F s v y)] at hd
        linarith only [hd, norm_nonneg (F s v y - F s v x)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  have hne : S.Nonempty := ⟨⟨t, hst, le_rfl⟩, hxy⟩
  have h : (⟨s, le_rfl, hst⟩ : I) ∈ S := by rw [hS.eq_univ hne]; trivial
  change F s s x = F s s y at h
  simpa only [hId, id_eq] using h

/-- A spatially (C^1) continuous cocycle on ordered times has injective maps and
every spatial derivative is invertible. -/
theorem compFlow_cocycle_injective {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hJ : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => J p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hId : ∀ s, F s s = id)
    (hcomp : ∀ r s t, r ≤ s → s ≤ t → F r t = F s t ∘ F r s)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Function.Injective (F s t) ∧ ∀ x, Function.Bijective (J s t x) := by
  refine ⟨compFlow_injective_cocycle hF hJ hD hId hcomp hst, fun x => ?_⟩
  have hi := compFlow_injective_derivative hF hJ hD hId hcomp hst x
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

end MatrixChaos
