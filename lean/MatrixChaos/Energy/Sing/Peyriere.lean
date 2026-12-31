module

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Product measures for a random finite measure and singularity from summable threshold bounds. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace MatrixChaos.Energy

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [mV : MeasurableSpace V]

/-- Integrating a family of finite measures that is measurable on the completion gives a
measure on the ordinary product, with the expected section formula. -/
theorem exists_integratedSectionMeasure (P : Measure Ω) (κ : Ω → Measure V)
    (hfin : ∀ ω, IsFiniteMeasure (κ ω))
    (hm : Measurable (fun ω : NullMeasurableSpace Ω P => κ ω)) :
    ∃ Q : Measure (Ω × V), ∀ s : Set (Ω × V), MeasurableSet s →
      AEMeasurable (fun ω => κ ω (Prod.mk ω ⁻¹' s)) P ∧
        Q s = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' s) ∂P := by
  let K : Kernel (NullMeasurableSpace Ω P) V := ⟨κ, hm⟩
  let F (ω : NullMeasurableSpace Ω P) : Measure (Ω × V) := (κ ω).map (Prod.mk (ω : Ω))
  have he (s : Set (Ω × V)) (hs : MeasurableSet s) (ω : Ω) :
      F ω s = κ ω (Prod.mk ω ⁻¹' s) := Measure.map_apply measurable_prodMk_left hs
  have hid : @Measurable (NullMeasurableSpace Ω P) Ω _ mΩ id :=
    fun s hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Ω P) Ω _ mΩ id P.completion = P :=
    Measure.ext fun _ hs => Measure.map_apply hid hs
  have hsec (s : Set (Ω × V)) (hs : MeasurableSet s) :
      Measurable (fun ω : NullMeasurableSpace Ω P => κ ω (Prod.mk (ω : Ω) ⁻¹' s)) := by
    have hs' : @MeasurableSet (NullMeasurableSpace Ω P × V) _ s :=
      hs.preimage (hid.prodMap measurable_id)
    exact K.measurable_kernel_prodMk_left_of_finite hs' hfin
  have hF : Measurable F := Measure.measurable_of_measurable_coe _ fun s hs => by
    convert hsec s hs using 1
    exact funext (he s hs)
  refine ⟨P.completion.bind F, fun s hs => ?_⟩
  have hsm := NullMeasurable.aemeasurable (hsec s hs)
  refine ⟨hsm, ?_⟩
  rw [Measure.bind_apply hs hF.aemeasurable]
  calc
    _ = ∫⁻ ω : NullMeasurableSpace Ω P, κ ω (Prod.mk (ω : Ω) ⁻¹' s) ∂P.completion :=
      lintegral_congr (he s hs)
    _ = _ := ((lintegral_map' (hmap.symm ▸ hsm) hid.aemeasurable).symm).trans
      (congrArg (fun μ => ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' s) ∂μ) hmap)

/-- An equality on adapted rectangles extends to all sets in the smaller product
sigma-algebra. -/
theorem eq_on_subsigma_prod_of_rectangles {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Q R : @Measure (Ω × V) (mΩ.prod mV)} [IsFiniteMeasure Q]
    (h : ∀ (G : Set Ω) (A : Set V), MeasurableSet[m] G → MeasurableSet A →
      Q (G ×ˢ A) = R (G ×ˢ A))
    {s : Set (Ω × V)} (hs : MeasurableSet[m.prod mV] s) : Q s = R s := by
  have hu : Q univ = R univ := by simpa only [univ_prod_univ] using h univ univ .univ .univ
  have hle : m.prod mV ≤ mΩ.prod mV := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hset : ∀ t ∈ Set.image2 Set.prod {G | MeasurableSet[m] G} {A | MeasurableSet A},
      Q t = R t := by
    rintro _ ⟨G, hG, A, hA, rfl⟩
    exact h G A hG hA
  exact ext_on_measurableSpace_of_generate_finite (@Prod.instMeasurableSpace Ω V mΩ mV)
    (μ := Q) (ν := R) _ hset hle
    (@generateFrom_prod Ω V m mV).symm (@isPiSystem_prod Ω V m mV) hu hs

/-- Summable probabilities of opposite threshold events yield singularity, fiber by fiber. -/
theorem ae_section_singular_of_summable {P : Measure Ω} {μ : Measure V} [SFinite μ]
    {κ : Ω → Measure V} {Q : Measure (Ω × V)}
    (hQ : ∀ s : Set (Ω × V), MeasurableSet s → Q s = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' s) ∂P)
    (hκ : ∀ s : Set (Ω × V), MeasurableSet s →
      AEMeasurable (fun ω => κ ω (Prod.mk ω ⁻¹' s)) P)
    {s : ℕ → Set (Ω × V)} (hs : ∀ n, MeasurableSet (s n))
    (hsmall : (∑' n, (P.prod μ) (s n)) ≠ ∞)
    (hlarge : (∑' n, Q (s n)ᶜ) ≠ ∞) :
    ∀ᵐ ω ∂P, κ ω ⟂ₘ μ := by
  let T := ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), s n
  have hT : MeasurableSet T :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hs n
  have hQnull : Q Tᶜ = 0 := by
    apply ae_iff.1
    filter_upwards [ae_eventually_notMem hlarge] with p hp
    simpa only [mem_ofPred_eq, notMem_compl_iff, T, mem_iUnion, mem_iInter, eventually_atTop] using hp
  have hPnull : (P.prod μ) T = 0 := by
    apply measure_mono_null (t := {p | ¬ p ∉ T}) (fun _ hp => not_not_intro hp)
    apply ae_iff.1
    filter_upwards [ae_eventually_notMem hsmall] with p hp
    intro hpT
    obtain ⟨k, hk⟩ : ∃ k, ∀ n ≥ k, p ∈ s n := by
      simpa only [T, mem_iUnion, mem_iInter] using hpT
    obtain ⟨l, hl⟩ := eventually_atTop.1 hp
    exact hl (max k l) (le_max_right _ _) (hk _ (le_max_left _ _))
  have h1 := (lintegral_eq_zero_iff' (hκ Tᶜ hT.compl)).1 ((hQ Tᶜ hT.compl).symm.trans hQnull)
  have h2 := Measure.measure_ae_null_of_prod_null hPnull
  filter_upwards [h1, h2] with ω hω hω'
  exact ⟨(Prod.mk ω ⁻¹' T)ᶜ, (measurable_prodMk_left hT).compl,
    (preimage_compl.trans rfl : Prod.mk ω ⁻¹' Tᶜ = (Prod.mk ω ⁻¹' T)ᶜ) ▸ hω,
    by simpa only [compl_compl, Pi.zero_apply] using hω'⟩

/-- The probability of a large density and the size-biased probability of a small density
are both bounded by the half-moment of the density. -/
theorem density_threshold_bounds {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {u : S → ℝ} (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x) :
    μ {x | 1 ≤ u x} ≤ ∫⁻ x, ENNReal.ofReal (u x ^ (1 / 2 : ℝ)) ∂μ ∧
    (μ.withDensity fun x => ENNReal.ofReal (u x)) {x | 1 ≤ u x}ᶜ ≤
      ∫⁻ x, ENNReal.ofReal (u x ^ (1 / 2 : ℝ)) ∂μ := by
  let s := {x | 1 ≤ u x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hu
  constructor
  · rw [← one_mul (μ s), ← lintegral_indicator_const hs]
    exact lintegral_mono fun x => by
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hx (by norm_num))
      · rw [indicator_of_notMem hx]
        exact bot_le
  · rw [withDensity_apply _ hs.compl, ← lintegral_indicator hs.compl]
    exact lintegral_mono fun x => by
      by_cases hx : x ∈ sᶜ
      · rw [indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        have hle : u x ≤ 1 := le_of_not_ge hx
        calc
          u x = u x ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (hu₀ x) hle (by norm_num) (by norm_num)
      · rw [indicator_of_notMem hx]
        exact bot_le

end MatrixChaos.Energy
