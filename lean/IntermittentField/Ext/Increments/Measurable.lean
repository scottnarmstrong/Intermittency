module

public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Frozen.inviscidSolution_eq
import IntermittentField.Inviscid.Bridge.Measurability
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Oscillation.Sum.Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A jointly measurable representative of the inviscid solution on the conull selection event. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

private theorem inc_aemeasurable_continuousMap {d : ℕ} [NeZero d] {m : ℤ} {e : Vec d}
    {P : Measure (ℤ → ShellField d)}
    (hsel : ∀ᵐ ω ∂P, ∃! u, IsInviscidLimit m e ω u) :
    AEMeasurable (fun ω ↦ (⟨fun x : closure (cube (0 : Vec d) m) ↦ inviscidSolution m e ω x,
      (continuous_inviscidSolution m e ω).comp continuous_subtype_val⟩ :
        C(closure (cube (0 : Vec d) m), ℝ))) P := by
  let D := cube (0 : Vec d) m
  let K := closure D
  let μ : Measure (Vec d) := volume.restrict D
  let σ : Measure K := μ.comap Subtype.val
  have hD := cube_isDomain (0 : Vec d) m
  have hK : IsCompact K := by
    rw [show K = closure (cube (0 : Vec d) m) from rfl, Dimension.closure_cube_eq]
    exact isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm : MeasurePreserving (Subtype.val : K → Vec d) σ μ := by
    have H := measurePreserving_subtype_coe (μa := μ) (isClosed_closure (s := D)).measurableSet
    have hrestrict : μ.restrict K = μ := by
      unfold μ
      rw [Measure.restrict_restrict isClosed_closure.measurableSet,
        Set.inter_eq_right.mpr (subset_closure : D ⊆ closure D)]
    rw [hrestrict] at H
    exact H
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hD.2.1.measure_lt_top⟩
  let : IsFiniteMeasure σ := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : K → Vec d)),
      hm.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact measure_lt_top μ Set.univ⟩
  let : σ.IsOpenPosMeasure := ⟨by
    intro U hU hUn
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hUn
    have hVD : (V ∩ D).Nonempty := by
      have := mem_closure_iff.1 x.property V hV hx
      simpa only [Set.inter_comm] using this
    have hμ : 0 < μ V := by
      rw [show μ V = _ from Measure.restrict_apply hV.measurableSet]
      exact (hV.inter hD.1).measure_pos volume hVD
    rw [hm.measure_preimage hV.measurableSet.nullMeasurableSet]
    exact hμ.ne'⟩
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 σ) := borel _
  let : BorelSpace (Lp ℝ 2 σ) := ⟨rfl⟩
  let T : C(K, ℝ) →L[ℝ] Lp ℝ 2 σ := ContinuousMap.toLp 2 σ ℝ
  have hT : MeasurableEmbedding T :=
    T.continuous.measurableEmbedding (ContinuousMap.toLp_injective σ)
  let f (ω : ℤ → ShellField d) : C(K, ℝ) :=
    ⟨fun x ↦ inviscidSolution m e ω x, (continuous_inviscidSolution m e ω).comp continuous_subtype_val⟩
  change AEMeasurable f P
  apply hT.aemeasurable_comp_iff.mp
  let ν : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j ↦ (ν j).2⟩)
  let ℓ : C(K, ℝ) := ⟨fun x ↦ vecDot e x.val, (show Continuous (vecDot e) by unfold vecDot; fun_prop).comp
    continuous_subtype_val⟩
  let G (j : ℕ) (ω : ℤ → ShellField d) : Lp ℝ 2 μ :=
    ZeroTraceSobolev.toL2 (solutionZeroTrace D hD (coeffField (ν j).1 m ω)
      (coeffField_isUniformlyElliptic (ν j).2 m ω hD.2.1) e 0)
  let L (j : ℕ) (ω : ℤ → ShellField d) := T ℓ + Lp.compMeasurePreserving Subtype.val hm (G j ω)
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := L) (fun j ↦ ?_) ?_
  · have hG := (ivbridge_measurable_solution (d := d) m e).comp_measurable
      (measurable_const.prodMk (f := fun _ : ℤ → ShellField d ↦ ν j) measurable_id)
    have hc : Continuous (fun w : ZeroTraceSobolev D ↦
        T ℓ + Lp.compMeasurePreserving Subtype.val hm (ZeroTraceSobolev.toL2 w)) :=
      continuous_const.add ((Lp.isometry_compMeasurePreserving hm).continuous.comp
        (ZeroTraceSobolev.toL2 (U := D)).continuous)
    exact (hc.comp_stronglyMeasurable hG).aemeasurable
  · filter_upwards [hsel] with ω hω
    obtain ⟨u, hu, -⟩ := hω
    have ht := (hu.2.2.comp hν)
    rw [← inviscidSolution_eq hu] at ht
    let V (j : ℕ) (x : Vec d) := vecDot e x + G j ω x - inviscidSolution m e ω x
    have heq (j : ℕ) : eLpNorm (fun x : K ↦ V j x) 2 σ =
        eLpNorm (⇑(L j ω - T (f ω))) 2 σ := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (L j ω) (T (f ω)),
        Lp.coeFn_add (T ℓ) (Lp.compMeasurePreserving Subtype.val hm (G j ω)),
        ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) σ (𝕜 := ℝ) ℓ,
        ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) σ (𝕜 := ℝ) (f ω),
        Lp.coeFn_compMeasurePreserving (G j ω) hm] with x h₁ h₂ h₃ h₄ h₅
      dsimp only [L, V] at *
      rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, show T ℓ x = vecDot e x.val from h₃,
        show T (f ω) x = inviscidSolution m e ω x from h₄, h₅]
      rfl
    have hbound (j : ℕ) : eLpNorm (⇑(L j ω - T (f ω))) 2 σ ≤
        eLpNorm (V j) ⊤ μ * μ Set.univ ^ (1 / 2 : ℝ) := by
      have hV : AEStronglyMeasurable (V j) μ :=
        (((show Continuous (vecDot e) by unfold vecDot; fun_prop).aestronglyMeasurable.add
          (Lp.aestronglyMeasurable (G j ω))).sub (continuous_inviscidSolution m e ω).aestronglyMeasurable)
      rw [← heq]
      change eLpNorm (V j ∘ Subtype.val) 2 σ ≤ _
      rw [eLpNorm_comp_measurePreserving hV hm]
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (2 : ℝ≥0∞)) le_top hV
    have hzero : Tendsto (fun j ↦ eLpNorm (⇑(L j ω - T (f ω))) 2 σ) atTop (𝓝 0) := by
      have hlim : Tendsto (fun j ↦ eLpNorm (V j) ⊤ μ) atTop (𝓝 0) := ht
      have hfin : μ Set.univ ^ (1 / 2 : ℝ) ≠ ⊤ := by finiteness
      have hprod := (ENNReal.tendsto_mul (Or.inr hfin) (Or.inr ENNReal.zero_ne_top)).comp
        (hlim.prodMk_nhds tendsto_const_nhds)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul, Function.comp_def] using hprod) (fun _ ↦ bot_le) hbound
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm, Lp.norm_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hzero


/-- A jointly measurable version, agreeing with the selected field for all slopes and spatial
points on one conull event. -/
theorem inc_exists_measurable_solution {d : ℕ} [NeZero d] {P : Measure (ℤ → ShellField d)}
    {m : ℤ} (hsel : ∀ᵐ ω ∂P, ∀ e : Vec d, ∃! u, IsInviscidLimit m e ω u)
    (hlin : ∀ᵐ ω ∂P, ∀ (a b : ℝ) (e e' : Vec d),
      inviscidSolution m (a • e + b • e') ω =
        a • inviscidSolution m e ω + b • inviscidSolution m e' ω) :
    ∃ U : (ℤ → ShellField d) → Vec d → Vec d → ℝ,
      Measurable (fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2) ∧
      (∀ᵐ ω ∂P, ∀ e, U ω e = inviscidSolution m e ω) ∧
      (∀ ω, Continuous (fun z : Vec d × Vec d ↦ U ω z.1 z.2)) := by
  classical
  let K := closure (cube (0 : Vec d) m)
  have hKc : IsCompact K := by
    change IsCompact (closure (cube (0 : Vec d) m))
    rw [Dimension.closure_cube_eq]
    exact isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let f (i : Fin d) (ω : ℤ → ShellField d) : C(K, ℝ) :=
    ⟨fun x ↦ inviscidSolution m (Pi.single i 1) ω x,
      (continuous_inviscidSolution m _ ω).comp continuous_subtype_val⟩
  have hf (i : Fin d) : AEMeasurable (f i) P :=
    inc_aemeasurable_continuousMap (hsel.mono fun _ h ↦ h (Pi.single i 1))
  -- Use continuous representatives on a common measurable conull set and the affine
  -- functions on its complement. This preserves continuity across the cube boundary.
  have heq : ∀ᵐ ω ∂P, ∀ i, (hf i).mk (f i) ω = f i ω :=
    ae_all_iff.2 fun i ↦ (hf i).ae_eq_mk.symm
  obtain ⟨S, hSc, hS, hgood⟩ :=
    IsMeasurablyGenerated.exists_measurable_subset (heq.and (hsel.and hlin))
  let u (ω : ℤ → ShellField d) (i : Fin d) (x : Vec d) :=
    if h : x ∈ K ∧ ω ∈ S then (hf i).mk (f i) ω ⟨x, h.1⟩ else x i
  have hu (ω) (hω : ω ∈ S) (i) : u ω i = inviscidSolution m (Pi.single i 1) ω := by
    funext x
    by_cases hx : x ∈ K
    · simp only [u, dite_eq_left (show x ∈ K ∧ ω ∈ S from ⟨hx, hω⟩), (hgood hω).1 i]
      rfl
    · obtain ⟨w, hw, -⟩ := (hgood hω).2.1 (Pi.single i 1)
      rw [inviscidSolution_eq hw, hw.2.1 x (notMem_of_notMem_closure hx)]
      simp [u, hx, vecDot, Pi.single_apply]
  refine ⟨fun ω e x ↦ ∑ i, e i * u ω i x, ?_, ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)).mul ?_
    have hK : MeasurableSet K := isClosed_closure.measurableSet
    let T : Set ((ℤ → ShellField d) × Vec d × Vec d) := {z | z.2.2 ∈ K ∧ z.1 ∈ S}
    have hT : MeasurableSet T :=
      (hK.preimage (measurable_snd.comp measurable_snd)).inter (hS.preimage measurable_fst)
    change Measurable (fun z ↦ if h : z ∈ T then (hf i).mk (f i) z.1 ⟨z.2.2, h.1⟩ else z.2.2 i)
    refine Measurable.dite (f := fun z : T ↦ (hf i).mk (f i) z.val.1 ⟨z.val.2.2, z.property.1⟩)
      (g := fun z : (Tᶜ : Set _) ↦ z.val.2.2 i) ?_ ?_ hT
    · exact (continuous_eval.measurable.comp
        (((hf i).measurable_mk.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
          (((measurable_snd.comp measurable_snd).comp measurable_subtype_coe).subtype_mk)))
    · exact (measurable_pi_apply i).comp ((measurable_snd.comp measurable_snd).comp measurable_subtype_coe)
  · filter_upwards [hSc] with ω hω e
    simp_rw [hu ω hω]
    exact (exosc_linear_sum (U := fun e ↦ inviscidSolution m e ω) (hgood hω).2.2 e).symm
  · intro ω
    have hc (i) : Continuous (u ω i) := by
      by_cases hω : ω ∈ S
      · rw [hu ω hω]
        exact continuous_inviscidSolution _ _ _
      · have he : u ω i = fun x ↦ x i := funext fun x ↦ dite_eq_right (fun h ↦ hω h.2)
        rw [he]
        exact continuous_apply i
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul ((hc i).comp continuous_snd)

end IntermittentField
