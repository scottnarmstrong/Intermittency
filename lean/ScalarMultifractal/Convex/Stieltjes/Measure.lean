module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes
import ScalarMultifractal.Convex.Stieltjes.OneSided

/-! # The second derivative of a convex function as a measure

For `f` convex on `J = (a, b)`, `secondDerivMeasure hf` is the Borel measure on `ℝ` carried by `J`
with `f''([r, s]) = f'_+(s) - f'_-(r)` for `r ≤ s` in `J` (`sections/02-results.tex:224-226`,
`sections/10-typical.tex:62-66`). The derivative may be unbounded at the ends of `J`, so the measure
is built from the Stieltjes function `f'_+` on the ordered space `J`, not on `ℝ`. -/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.Convex.Stieltjes

variable {a b r s x : ℝ} {f : ℝ → ℝ}

private theorem mem_interior_Ioo (hx : x ∈ Ioo a b) : x ∈ interior (Ioo a b) := by
  rwa [isOpen_Ioo.interior_eq]

private theorem compactIccSpace_Ioo : CompactIccSpace (Ioo a b) where
  isCompact_Icc {r s} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (r : ℝ)) (b := s) using 1
    ext x
    simp only [mem_image, Subtype.exists]
    exact ⟨fun ⟨y, _, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨x, ordConnected_Ioo.out r.2 s.2 h, h, rfl⟩⟩

private theorem tendsto_val_nhdsWithin (x : Ioo a b) (t : Set ℝ) :
    Tendsto ((↑) : Ioo a b → ℝ) (𝓝[(↑) ⁻¹' t] x) (𝓝[t] (x : ℝ)) :=
  continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin fun _ h ↦ h

/-- `f'_+` as a Stieltjes function on the ordered space `(a, b)`. -/
private noncomputable def rightDerivStieltjes (hf : ConvexOn ℝ (Ioo a b) f) :
    StieltjesFunction (Ioo a b) where
  toFun x := derivWithin f (Ioi (x : ℝ)) x
  mono' x y hxy :=
    hf.monotoneOn_rightDeriv (mem_interior_Ioo x.2) (mem_interior_Ioo y.2) hxy
  right_continuous' x := continuousWithinAt_Ioi_iff_Ici.1
    ((tendsto_rightDeriv_nhdsGT hf (mem_interior_Ioo x.2)).comp (tendsto_val_nhdsWithin x _))

private theorem leftLim_rightDerivStieltjes (hf : ConvexOn ℝ (Ioo a b) f) (x : Ioo a b) :
    Function.leftLim (rightDerivStieltjes hf) x = derivWithin f (Iio (x : ℝ)) x :=
  leftLim_eq_of_tendsto
    ((tendsto_rightDeriv_nhdsLT hf (mem_interior_Ioo x.2)).comp (tendsto_val_nhdsWithin x _))

/-- The second derivative of the convex function `f` on `(a, b)`: the measure carried by `(a, b)`
with `f''((r, s]) = f'_+(s) - f'_+(r)`. -/
noncomputable def secondDerivMeasure (hf : ConvexOn ℝ (Ioo a b) f) : Measure ℝ :=
  haveI := compactIccSpace_Ioo (a := a) (b := b)
  (rightDerivStieltjes hf).measure.map (↑)

theorem secondDerivMeasure_compl (hf : ConvexOn ℝ (Ioo a b) f) :
    secondDerivMeasure hf (Ioo a b)ᶜ = 0 := by
  rw [secondDerivMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Ioo.compl]
  simp

/-- `f''((r, s]) = f'_+(s) - f'_+(r)`. -/
theorem secondDerivMeasure_Ioc (hf : ConvexOn ℝ (Ioo a b) f) (hr : r ∈ Ioo a b)
    (hs : s ∈ Ioo a b) : secondDerivMeasure hf (Ioc r s) =
      ENNReal.ofReal (derivWithin f (Ioi s) s - derivWithin f (Ioi r) r) := by
  have := compactIccSpace_Ioo (a := a) (b := b)
  rw [secondDerivMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Ioc]
  exact (rightDerivStieltjes hf).measure_Ioc ⟨r, hr⟩ ⟨s, hs⟩

/-- `f''([r, s]) = f'_+(s) - f'_-(r)`. -/
theorem secondDerivMeasure_Icc (hf : ConvexOn ℝ (Ioo a b) f) (hr : r ∈ Ioo a b)
    (hs : s ∈ Ioo a b) : secondDerivMeasure hf (Icc r s) =
      ENNReal.ofReal (derivWithin f (Ioi s) s - derivWithin f (Iio r) r) := by
  have := compactIccSpace_Ioo (a := a) (b := b)
  rw [secondDerivMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Icc]
  exact ((rightDerivStieltjes hf).measure_Icc ⟨r, hr⟩ ⟨s, hs⟩).trans
    (by rw [leftLim_rightDerivStieltjes]; rfl)

/-- `f''((r, s)) = f'_-(s) - f'_+(r)`. -/
theorem secondDerivMeasure_Ioo (hf : ConvexOn ℝ (Ioo a b) f) (hr : r ∈ Ioo a b)
    (hs : s ∈ Ioo a b) : secondDerivMeasure hf (Ioo r s) =
      ENNReal.ofReal (derivWithin f (Iio s) s - derivWithin f (Ioi r) r) := by
  have := compactIccSpace_Ioo (a := a) (b := b)
  rw [secondDerivMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
  exact ((rightDerivStieltjes hf).measure_Ioo (a := ⟨r, hr⟩) (b := ⟨s, hs⟩)).trans
    (by rw [leftLim_rightDerivStieltjes]; rfl)

/-- `f''([r, s)) = f'_-(s) - f'_-(r)`. -/
theorem secondDerivMeasure_Ico (hf : ConvexOn ℝ (Ioo a b) f) (hr : r ∈ Ioo a b)
    (hs : s ∈ Ioo a b) : secondDerivMeasure hf (Ico r s) =
      ENNReal.ofReal (derivWithin f (Iio s) s - derivWithin f (Iio r) r) := by
  have := compactIccSpace_Ioo (a := a) (b := b)
  rw [secondDerivMeasure, Measure.map_apply measurable_subtype_coe measurableSet_Ico]
  exact ((rightDerivStieltjes hf).measure_Ico ⟨r, hr⟩ ⟨s, hs⟩).trans
    (by rw [leftLim_rightDerivStieltjes, leftLim_rightDerivStieltjes])

/-- The atom of `f''` at `x` is the jump `f'_+(x) - f'_-(x)`. -/
theorem secondDerivMeasure_singleton (hf : ConvexOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) :
    secondDerivMeasure hf {x} =
      ENNReal.ofReal (derivWithin f (Ioi x) x - derivWithin f (Iio x) x) := by
  rw [← Icc_self, secondDerivMeasure_Icc hf hx hx]

/-- `f''` has no atom exactly where `f` is differentiable. -/
theorem secondDerivMeasure_singleton_eq_zero_iff (hf : ConvexOn ℝ (Ioo a b) f)
    (hx : x ∈ Ioo a b) : secondDerivMeasure hf {x} = 0 ↔ DifferentiableAt ℝ f x := by
  have hx' := mem_interior_Ioo hx
  rw [secondDerivMeasure_singleton hf hx, ENNReal.ofReal_eq_zero, sub_nonpos]
  refine ⟨fun h ↦ (hasDerivAt_of_leftDeriv_eq_rightDeriv hf hx'
    ((hf.leftDeriv_le_rightDeriv_of_mem_interior hx').antisymm h)).differentiableAt, fun h ↦ ?_⟩
  rw [h.derivWithin (uniqueDiffWithinAt_Ioi x), h.derivWithin (uniqueDiffWithinAt_Iio x)]

/-- `f''` is finite on the compact subsets of `(a, b)`. -/
theorem secondDerivMeasure_lt_top (hf : ConvexOn ℝ (Ioo a b) f) {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ Ioo a b) : secondDerivMeasure hf K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  refine (measure_mono (subset_Icc_csInf_csSup hK.bddBelow hK.bddAbove)).trans_lt ?_
  rw [secondDerivMeasure_Icc hf (hKJ (hK.sInf_mem hne)) (hKJ (hK.sSup_mem hne))]
  exact ENNReal.ofReal_lt_top

/-- Continuous functions with compact support in `(a, b)` are `f''`-integrable. -/
theorem integrable_secondDerivMeasure (hf : ConvexOn ℝ (Ioo a b) f) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hJ : tsupport φ ⊆ Ioo a b) :
    Integrable φ (secondDerivMeasure hf) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 ?_
  exact Measure.integrableOn_of_bounded (secondDerivMeasure_lt_top hf hc hJ).ne
    hφ.aestronglyMeasurable (ae_of_all _ hC)

/-- `f''` is the only measure carried by `(a, b)` with `f''((r, s]) = f'_+(s) - f'_+(r)`. -/
theorem eq_secondDerivMeasure (hf : ConvexOn ℝ (Ioo a b) f) {ν : Measure ℝ}
    (hν : ν (Ioo a b)ᶜ = 0)
    (h : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a b, r < s →
      ν (Ioc r s) = ENNReal.ofReal (derivWithin f (Ioi s) s - derivWithin f (Ioi r) r)) :
    ν = secondDerivMeasure hf := by
  have key : ν.comap ((↑) : Ioo a b → ℝ) = (secondDerivMeasure hf).comap (↑) := by
    have hI (r s : Ioo a b) : ((↑) : Ioo a b → ℝ) '' Ioc r s = Ioc (r : ℝ) s := by
      ext x
      simp only [mem_image, Subtype.exists]
      exact ⟨fun ⟨y, _, h, e⟩ ↦ e ▸ h,
        fun h ↦ ⟨x, ordConnected_Ioo.out r.2 s.2 (Ioc_subset_Icc_self h), h, rfl⟩⟩
    have hE := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := a) (b := b))
    refine Measure.ext_of_Ioc' _ _ (fun r s hrs ↦ ?_) fun r s hrs ↦ ?_
    · rw [hE.comap_apply, hI, h r r.2 s s.2 hrs]
      exact ENNReal.ofReal_ne_top
    · rw [hE.comap_apply, hE.comap_apply, hI, h r r.2 s s.2 hrs,
        secondDerivMeasure_Ioc hf r.2 s.2]
  have hm := congrArg (Measure.map ((↑) : Ioo a b → ℝ)) key
  rwa [map_comap_subtype_coe measurableSet_Ioo, map_comap_subtype_coe measurableSet_Ioo,
    Measure.restrict_eq_self_of_ae_mem (s := Ioo a b) (mem_ae_iff.2 hν),
    Measure.restrict_eq_self_of_ae_mem (s := Ioo a b)
      (mem_ae_iff.2 (secondDerivMeasure_compl hf))] at hm

/-- For `f ∈ C²(a, b)` the measure `f''` has the density `f''`. -/
theorem secondDerivMeasure_eq_withDensity (hf : ConvexOn ℝ (Ioo a b) f) {f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' (Ioo a b)) :
    secondDerivMeasure hf =
      (volume.restrict (Ioo a b)).withDensity fun x ↦ ENNReal.ofReal (f'' x) := by
  have hR (x : ℝ) (hx : x ∈ Ioo a b) : derivWithin f (Ioi x) x = f' x :=
    (hf' x hx).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  have h0 (x : ℝ) (hx : x ∈ Ioo a b) : 0 ≤ f'' x := by
    have hm : MonotoneOn f' (Ioo a b) := (hf.monotoneOn_rightDeriv.mono
      isOpen_Ioo.interior_eq.ge).congr hR
    rw [← (hf'' x hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hx)]
    exact hm.derivWithin_nonneg
  refine (eq_secondDerivMeasure hf ?_ fun r hr s hs hrs ↦ ?_).symm
  · rw [withDensity_apply _ measurableSet_Ioo.compl, Measure.restrict_restrict
      measurableSet_Ioo.compl]
    simp
  have hsub : Icc r s ⊆ Ioo a b := ordConnected_Ioo.out hr hs
  have hsub' := Ioc_subset_Icc_self.trans hsub
  have hi : IntervalIntegrable f'' volume r s :=
    (hc.mono (by rwa [uIcc_of_le hrs.le])).intervalIntegrable
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 hsub', hR r hr, hR s hs,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hf'' x (hsub (by rwa [uIcc_of_le hrs.le] at hx))) hi,
    intervalIntegral.integral_of_le hrs.le, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs.le).1 hi)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ h0 x (hsub' hx)))]

/-- If convex functions converge pointwise on `(a, b)`, the masses of `(r, s]` converge at
differentiability orders `r`, `s` of the limit. -/
theorem tendsto_secondDerivMeasure_Ioc {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) (hg : ∀ i, ConvexOn ℝ (Ioo a b) (g i))
    (hlim : ∀ z ∈ Ioo a b, Tendsto (fun i ↦ g i z) l (𝓝 (f z)))
    (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) (hdr : DifferentiableAt ℝ f r)
    (hds : DifferentiableAt ℝ f s) :
    Tendsto (fun i ↦ secondDerivMeasure (hg i) (Ioc r s)) l
      (𝓝 (secondDerivMeasure hf (Ioc r s))) := by
  have hlim' : ∀ z ∈ interior (Ioo a b), Tendsto (fun i ↦ g i z) l (𝓝 (f z)) :=
    fun z hz ↦ hlim z (interior_subset hz)
  simp only [secondDerivMeasure_Ioc _ hr hs]
  rw [hdr.derivWithin (uniqueDiffWithinAt_Ioi r), hds.derivWithin (uniqueDiffWithinAt_Ioi s)]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    ((tendsto_rightDeriv_of_tendsto hf hg hlim' (mem_interior_Ioo hs) hds).sub
      (tendsto_rightDeriv_of_tendsto hf hg hlim' (mem_interior_Ioo hr) hdr))

end ScalarMultifractal.Convex.Stieltjes
