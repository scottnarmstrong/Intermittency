module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import MatrixChaos.Composition.Inverse.Sup
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform norms and moduli of continuity of random fields

A random continuous field on a set `D` has measurable uniform norms and moduli of continuity on the
compact subsets of `D`, and its derivative at a point is measurable. These are the measurability facts
behind the `L^p(P; C^0(K))` norms in Lemma 3.5.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

/-- The norm of `C^0(K)`, with values in `[0, ∞]`. -/
@[expose] noncomputable def supNormOn {E V : Type*} [NormedAddCommGroup V] (K : Set E) (f : E → V) :
    ℝ≥0∞ :=
  ⨆ x ∈ K, ‖f x‖ₑ

/-- The modulus of continuity `sup {|f x - f y| : x, y ∈ K, |x - y| ≤ δ}`. -/
@[expose] noncomputable def oscOn {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    (K : Set E) (δ : ℝ) (f : E → V) : ℝ≥0∞ :=
  supNormOn {z : E × E | z.1 ∈ K ∧ z.2 ∈ K ∧ ‖z.1 - z.2‖ ≤ δ} fun z => f z.1 - f z.2

/-- A random field on `D` with continuous realizations. -/
structure IsRandomField {Ω E V : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [TopologicalSpace V]
    (D : Set E) (F : Ω → E → V) : Prop where
  continuousOn : ∀ ω, ContinuousOn (F ω) D
  stronglyMeasurable : ∀ x ∈ D, StronglyMeasurable fun ω => F ω x

section SupNorm

variable {E V : Type*} [NormedAddCommGroup V] {K : Set E} {f g : E → V}

theorem enorm_le_supNormOn {x : E} (hx : x ∈ K) : ‖f x‖ₑ ≤ supNormOn K f :=
  le_iSup₂ (f := fun x (_ : x ∈ K) => ‖f x‖ₑ) x hx

theorem supNormOn_le {C : ℝ≥0∞} (h : ∀ x ∈ K, ‖f x‖ₑ ≤ C) : supNormOn K f ≤ C := iSup₂_le h

theorem supNormOn_mono {K' : Set E} (h : K ⊆ K') : supNormOn K f ≤ supNormOn K' f :=
  supNormOn_le fun _ hx => enorm_le_supNormOn (h hx)

theorem supNormOn_congr (h : ∀ x ∈ K, f x = g x) : supNormOn K f = supNormOn K g :=
  iSup_congr fun x => iSup_congr fun hx => by rw [h x hx]

theorem supNormOn_add_le : supNormOn K (fun x => f x + g x) ≤ supNormOn K f + supNormOn K g :=
  supNormOn_le fun _ hx => (enorm_add_le _ _).trans
    (add_le_add (enorm_le_supNormOn hx) (enorm_le_supNormOn hx))

theorem supNormOn_sub_le : supNormOn K (fun x => f x - g x) ≤ supNormOn K f + supNormOn K g :=
  supNormOn_le fun _ hx => enorm_sub_le.trans
    (add_le_add (enorm_le_supNormOn hx) (enorm_le_supNormOn hx))

theorem supNormOn_const_smul_le [NormedSpace ℝ V] (c : ℝ) :
    supNormOn K (fun x => c • f x) ≤ ‖c‖ₑ * supNormOn K f :=
  supNormOn_le fun _ hx => by rw [enorm_smul]; exact mul_le_mul_right (enorm_le_supNormOn hx) _

theorem supNormOn_ne_top [TopologicalSpace E] (hK : IsCompact K) (hf : ContinuousOn f K) :
    supNormOn K f ≠ ∞ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (supNormOn_le fun x hx => ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x hx)

end SupNorm

section Osc

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] {K : Set E} {f : E → V}

theorem enorm_sub_le_oscOn {δ : ℝ} {x y : E} (hx : x ∈ K) (hy : y ∈ K) (h : ‖x - y‖ ≤ δ) :
    ‖f x - f y‖ₑ ≤ oscOn K δ f :=
  enorm_le_supNormOn (f := fun z : E × E => f z.1 - f z.2) (x := (x, y)) ⟨hx, hy, h⟩

theorem oscOn_le (δ : ℝ) : oscOn K δ f ≤ 2 * supNormOn K f :=
  supNormOn_le fun z hz => enorm_sub_le.trans (by
    rw [two_mul]
    exact add_le_add (enorm_le_supNormOn hz.1) (enorm_le_supNormOn hz.2.1))

theorem tendsto_oscOn (hK : IsCompact K) (hf : ContinuousOn f K) {ι : Type*} {l : Filter ι}
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0)) : Tendsto (fun i => oscOn K (δ i) f) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε' : ε = ∞
  · exact Eventually.of_forall fun _ => hε' ▸ le_top
  have hu := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf) ε.toReal
    (ENNReal.toReal_pos hε.ne' hε')
  obtain ⟨η, hη, h⟩ := hu
  filter_upwards [hδ.eventually_lt_const hη] with i hi
  refine supNormOn_le fun z hz => ?_
  have h1 := h z.1 hz.1 z.2 hz.2.1 (by rw [dist_eq_norm]; exact hz.2.2.trans_lt hi)
  rw [dist_eq_norm] at h1
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal h1.le).trans ENNReal.ofReal_toReal_le

end Osc

namespace IsRandomField

variable {Ω E V : Type*} [MeasurableSpace Ω]

section Basic

variable [TopologicalSpace E] [NormedAddCommGroup V] {D K : Set E} {F G : Ω → E → V}

theorem mono (h : IsRandomField D F) (hK : K ⊆ D) : IsRandomField K F :=
  ⟨fun ω => (h.continuousOn ω).mono hK, fun x hx => h.stronglyMeasurable x (hK hx)⟩

theorem congr (h : IsRandomField D F) (he : ∀ ω, ∀ x ∈ D, G ω x = F ω x) : IsRandomField D G :=
  ⟨fun ω => (h.continuousOn ω).congr (he ω), fun x hx => by
    simpa only [fun ω => he ω x hx] using h.stronglyMeasurable x hx⟩

theorem add (hF : IsRandomField D F) (hG : IsRandomField D G) :
    IsRandomField D fun ω x => F ω x + G ω x :=
  ⟨fun ω => (hF.continuousOn ω).add (hG.continuousOn ω),
    fun x hx => (hF.stronglyMeasurable x hx).add (hG.stronglyMeasurable x hx)⟩

theorem sub (hF : IsRandomField D F) (hG : IsRandomField D G) :
    IsRandomField D fun ω x => F ω x - G ω x :=
  ⟨fun ω => (hF.continuousOn ω).sub (hG.continuousOn ω),
    fun x hx => (hF.stronglyMeasurable x hx).sub (hG.stronglyMeasurable x hx)⟩

theorem const_smul [NormedSpace ℝ V] (hF : IsRandomField D F) (c : ℝ) :
    IsRandomField D fun ω x => c • F ω x :=
  ⟨fun ω => (hF.continuousOn ω).const_smul c, fun x hx => (hF.stronglyMeasurable x hx).const_smul c⟩

theorem of_deterministic {f : E → V} (hf : ContinuousOn f D) : IsRandomField D fun _ : Ω => f :=
  ⟨fun _ => hf, fun _ _ => stronglyMeasurable_const⟩

/-- The uniform norm of a random field is a random variable. -/
theorem measurable_supNormOn [SecondCountableTopology E] (hF : IsRandomField K F) :
    Measurable fun ω => supNormOn K (F ω) := by
  have h := compFlow_measurable_iSup (X := K) (A := fun x ω => ‖F ω x‖ₑ)
    (fun x => (hF.stronglyMeasurable x x.2).enorm)
    (fun ω => (continuousOn_iff_continuous_domRestrict.1 (hF.continuousOn ω)).enorm)
  simpa only [supNormOn, iSup_subtype'] using h

end Basic

/-- The modulus of continuity of a random field is a random variable. -/
theorem measurable_oscOn [NormedAddCommGroup E] [SecondCountableTopology E] [NormedAddCommGroup V]
    {K : Set E} {F : Ω → E → V} (hF : IsRandomField K F) (δ : ℝ) :
    Measurable fun ω => oscOn K δ (F ω) := by
  refine measurable_supNormOn (F := fun ω (z : E × E) => F ω z.1 - F ω z.2) ⟨fun ω => ?_, ?_⟩
  · exact ((hF.continuousOn ω).comp continuousOn_fst fun z hz => hz.1).sub
      ((hF.continuousOn ω).comp continuousOn_snd fun z hz => hz.2.1)
  · exact fun z hz => (hF.stronglyMeasurable _ hz.1).sub (hF.stronglyMeasurable _ hz.2.1)

/-- The value of a random field at a random point is a random variable. -/
theorem stronglyMeasurable_comp [NormedAddCommGroup E] [SecondCountableTopology E]
    [NormedAddCommGroup V] {D : Set E} {F : Ω → E → V} (hF : IsRandomField D F) {Y : Ω → E}
    (hY : StronglyMeasurable Y) (hYD : ∀ ω, Y ω ∈ D) : StronglyMeasurable fun ω => F ω (Y ω) := by
  borelize E
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (y : D) ω => F ω y) (fun ω => continuousOn_iff_continuous_domRestrict.1 (hF.continuousOn ω))
    (fun y => hF.stronglyMeasurable y y.2)
  exact h.comp_measurable ((hY.measurable.subtype_mk (h := hYD)).prodMk measurable_id)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The derivative of a random field at a point where it is differentiable is a random variable. -/
theorem stronglyMeasurable_fderiv {D : Set E} (hD : IsOpen D) {F : Ω → E → V}
    (hF : IsRandomField D F) {x : E} (hx : x ∈ D) (hd : ∀ ω, DifferentiableAt ℝ (F ω) x) :
    StronglyMeasurable fun ω => fderiv ℝ (F ω) x := by
  classical
  have happ (v : E) : StronglyMeasurable fun ω => fderiv ℝ (F ω) x v := by
    let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have ht : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n => (by positivity : (0 : ℝ) < t n).ne'⟩
    have hc : Tendsto (fun n => x + t n • v) atTop (𝓝 x) := by
      have h : Continuous fun s : ℝ => x + s • v := by fun_prop
      have h' : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by simpa using h.tendsto 0
      exact h'.comp (ht.mono_right nhdsWithin_le_nhds)
    refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) ω =>
      if x + t n • v ∈ D then (t n)⁻¹ • (F ω (x + t n • v) - F ω x) else 0) (fun n => ?_)
      (tendsto_pi_nhds.2 fun ω => ?_)
    · by_cases h : x + t n • v ∈ D
      · simp only [h, ite_true]
        exact ((hF.stronglyMeasurable _ h).sub (hF.stronglyMeasurable x hx)).const_smul _
      · simp only [h, ite_false]
        exact stronglyMeasurable_const
    · have h1 := ((hd ω).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp ht
      refine h1.congr' ?_
      filter_upwards [hc (hD.mem_nhds hx)] with n hn
      exact (ite_eq_left (show x + t n • v ∈ D from hn)).symm
  let b := Module.finBasis ℝ E
  have hsum : (fun ω => fderiv ℝ (F ω) x) = fun ω => ∑ i,
      ContinuousLinearMap.smulRightL ℝ E V (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℝ (F ω) x (b i)) := by
    funext ω
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (happ _)

end IsRandomField

end MatrixChaos
