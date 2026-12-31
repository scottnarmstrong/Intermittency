module

public import IntermittentField.Frozen.Defs.incrementMoment
import IntermittentField.Ext.Increments.Observable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurability of the increments, their direction supremum, and their annealed moments. -/

public section

open MeasureTheory Homogenization AnomalousScaling TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem inc_sphere_observable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → Vec d → Vec d → ℝ}
    (hU : Measurable (fun z : Ω × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2))
    (hUc : ∀ ω, Continuous (fun z : Vec d × Vec d ↦ U ω z.1 z.2)) {p : ℝ} (hp : 0 ≤ p) (r : ℝ) :
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let G (ω : Ω) (e v : Sph) :=
      ENNReal.ofReal (volumeAverage (cube 0 (-2)) (fun x ↦
        |U ω (WithLp.ofLp e.val) (x + r • WithLp.ofLp v.val) - U ω (WithLp.ofLp e.val) x| ^ p))
    Measurable (fun z : Ω × Sph × Sph ↦ G z.1 z.2.1 z.2.2) ∧
      ∀ ω, Continuous (fun z : Sph × Sph ↦ G ω z.1 z.2) := by
  intro Sph G
  let dir (e : Sph) : Vec d := WithLp.ofLp e.val
  have hc : Continuous dir := (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  obtain ⟨hm, hcont⟩ := inc_observable hU hUc hp
  constructor
  · have he : Measurable (fun z : Ω × Sph × Sph ↦ dir z.2.1) :=
      hc.measurable.comp (measurable_fst.comp measurable_snd)
    have hv : Measurable (fun z : Ω × Sph × Sph ↦ r • dir z.2.2) :=
      (hc.measurable.comp (measurable_snd.comp measurable_snd)).const_smul r
    exact ENNReal.measurable_ofReal.comp (hm.comp (measurable_fst.prodMk (he.prodMk hv)))
  · intro ω
    have hdir : Continuous (fun z : Sph × Sph ↦ (dir z.1, r • dir z.2)) :=
      (hc.comp continuous_fst).prodMk ((hc.comp continuous_snd).const_smul r)
    exact ENNReal.continuous_ofReal.comp ((hcont ω).comp hdir)

private theorem inc_sample_transfer {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace ι]
    [SeparableSpace ι] [MeasurableSpace ι] {μ : Measure Ω} [SFinite μ]
    {F G : Ω → ι → ι → ℝ≥0∞}
    (hg : Measurable (fun z : Ω × ι × ι ↦ G z.1 z.2.1 z.2.2))
    (hcont : ∀ ω, Continuous (fun z : ι × ι ↦ G ω z.1 z.2))
    (heq : ∀ᵐ ω ∂μ, ∀ e v, F ω e v = G ω e v) :
    (∀ e v, AEMeasurable (fun ω ↦ F ω e v) μ) ∧
      AEMeasurable (fun ω ↦ ⨆ (e : ι) (v : ι), F ω e v) μ ∧
      Measurable (fun z : ι × ι ↦ ∫⁻ ω, F ω z.1 z.2 ∂μ) := by
  have hgfixed (e v) : Measurable (fun ω ↦ G ω e v) :=
    hg.comp (measurable_id.prodMk (measurable_const (a := (e, v))))
  refine ⟨fun e v ↦ (hgfixed e v).aemeasurable.congr (heq.mono fun ω h ↦ (h e v).symm), ?_, ?_⟩
  · have hs : Measurable (fun ω ↦ ⨆ z : ι × ι, G ω z.1 z.2) :=
      by
        have h := measurable_iSup_of_lowerSemicontinuous
          (f := fun z : ι × ι ↦ fun ω ↦ G ω z.1 z.2)
          (fun z ↦ hgfixed z.1 z.2) (fun ω ↦ (hcont ω).lowerSemicontinuous)
        rw [show (fun ω ↦ ⨆ z : ι × ι, G ω z.1 z.2) =
          (⨆ z : ι × ι, fun ω ↦ G ω z.1 z.2) from funext fun ω ↦ (iSup_apply
            (f := fun z : ι × ι ↦ fun x ↦ G x z.1 z.2) (a := ω)).symm]
        exact h
    refine hs.aemeasurable.congr (heq.mono fun ω hw ↦ ?_)
    change (⨆ z : ι × ι, G ω z.1 z.2) = ⨆ (e : ι) (v : ι), F ω e v
    rw [iSup_prod]
    simp only [hw]
  · have hs : Measurable (fun z : ι × ι ↦ ∫⁻ ω, G ω z.1 z.2 ∂μ) := hg.lintegral_prod_left
    convert hs using 1
    funext z
    exact lintegral_congr_ae (heq.mono fun ω hw ↦ hw z.1 z.2)

/-- At each radius one measurable version treats every pair simultaneously. -/
theorem inc_sampleProperties {d : ℕ} (hd : 2 ≤ d) (M : ABKModel d)
    {U : (ℤ → ShellField d) → Vec d → Vec d → ℝ}
    (hU : Measurable (fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2))
    (hUc : ∀ ω, Continuous (fun z : Vec d × Vec d ↦ U ω z.1 z.2))
    (hEq : haveI : NeZero d := ⟨by omega⟩
      ∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω)
    (p : ℝ) (hp : 2 ≤ p) (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))) :
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let F (ω : ℤ → ShellField d) (e v : Sph) :=
      ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp) e (radialDisplacement r hr v) ω)
    (∀ e v, AEMeasurable (fun ω ↦ F ω e v) M.P.toMeasure) ∧
      AEMeasurable (fun ω ↦ ⨆ (e : Sph) (v : Sph), F ω e v) M.P.toMeasure ∧
      Measurable (fun z : Sph × Sph ↦ incrementMoment M p hp r hr z.1 z.2) := by
  let : NeZero d := ⟨by omega⟩
  intro Sph F
  let G (ω : ℤ → ShellField d) (e v : Sph) :=
    ENNReal.ofReal (volumeAverage (cube 0 (-2)) (fun x ↦
      |U ω (WithLp.ofLp e.val) (x + r • WithLp.ofLp v.val) - U ω (WithLp.ofLp e.val) x| ^ p))
  obtain ⟨hg, hcont⟩ := inc_sphere_observable hU hUc (zero_lt_two.trans_le hp).le r
  have heq : ∀ᵐ ω ∂M.P.toMeasure, ∀ e v, F ω e v = G ω e v := by
    filter_upwards [hEq] with ω hw e v
    have hz : WithLp.ofLp (radialDisplacement r hr v).val = r • WithLp.ofLp v.val := rfl
    simp only [F, G, inviscidIncrement, hz, hw]
  exact inc_sample_transfer hg hcont heq

end IntermittentField
