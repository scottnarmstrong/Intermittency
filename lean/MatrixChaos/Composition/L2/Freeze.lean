module

public import MatrixChaos.Composition.Driver.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.Driver.TwoPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Increments of a flow driver at points known before them

For `u ≤ u'` and random points `X, Y` measurable at time `u`, freezing gives the moments of
`V_{u'}(Y) - V_u(Y)` and of the difference of the increments at `X` and `Y`, and the conditional
centring of the increment (`sections/07-pf-composition.tex:3`: the increments of the driver are
martingale increments).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The increment at a random point measurable at the final time is measurable at that time. -/
theorem IsFlowDriver.measurable_increment_comp (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable[𝓕 u'] Y) : Measurable[𝓕 u'] fun ω => V u' ω (Y ω) - V u ω (Y ω) := by
  let _ : MeasurableSpace Ω := 𝓕 u'
  have hj := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y ω => V u' ω y - V u ω y)
    (fun ω => (h.smooth u' ω).continuous.sub (h.smooth u ω).continuous)
    (fun y => (h.measurable_increment ⟨hu, huu'⟩ ⟨hu.trans huu', le_rfl⟩ hu' y).stronglyMeasurable)
  exact (hj.comp_measurable (hY.prodMk measurable_id)).measurable

/-- Moments of the increments and of their two-point differences, with one constant. -/
theorem IsFlowDriver.exists_increment_moments [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (p : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ u u', s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ x y,
      (Integrable (fun ω => ‖V u' ω x - V u ω x‖ ^ p) P ∧
        ∫ ω, ‖V u' ω x - V u ω x‖ ^ p ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2)) ∧
      (Integrable (fun ω => ‖(V u' ω x - V u ω x) - (V u' ω y - V u ω y)‖ ^ p) P ∧
        ∫ ω, ‖(V u' ω x - V u ω x) - (V u' ω y - V u ω y)‖ ^ p ∂P ≤
          A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ‖x - y‖ ^ p) := by
  obtain ⟨C₀, h₀⟩ := h.moment p
  obtain ⟨C₁, h₁⟩ := h.integral_norm_jet_sub_rpow_le p
  refine ⟨max (max C₀ C₁) 0, le_max_right _ _, fun u u' hu huu' hu' x y => ?_⟩
  have a := h₀ 0 (by omega) u u' x hu huu' hu'
  have b := h₁ 0 (by omega) u u' x y hu huu' hu'
  simp only [norm_iteratedFDeriv_zero] at a
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at b
  have hC₀ : C₀ ≤ max (max C₀ C₁) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁ : C₁ ≤ max (max C₀ C₁) 0 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨⟨a.1, a.2.trans ?_⟩, b.1, b.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  · gcongr

variable [IsProbabilityMeasure P]

/-- Freezing a moment bound: if `E‖Φ(y)‖^p ≤ M y` for a field `Φ` independent of `𝒢`, then
`E[‖Φ(Y)‖^p | 𝒢] ≤ M Y` for a `𝒢`-measurable point `Y`. -/
private theorem flowDriver_freeze_moment {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {Φ : Ω → E → G}
    (hc : ∀ ω, Continuous (Φ ω)) (hm : ∀ y, @Measurable Ω G mΩ _ fun ω => Φ ω y)
    (hind : Indep (⨆ y, MeasurableSpace.comap (fun ω => Φ ω y) inferInstance) 𝒢 P)
    {Y : Ω → E} (hY : Measurable[𝒢] Y) {p : ℕ} {M : E → ℝ}
    (hM : ∀ y, Integrable (fun ω => ‖Φ ω y‖ ^ p) P ∧ ∫ ω, ‖Φ ω y‖ ^ p ∂P ≤ M y)
    (hMY : Integrable (fun ω => M (Y ω)) P) :
    Integrable (fun ω => ‖Φ ω (Y ω)‖ ^ p) P ∧
      P[fun ω => ‖Φ ω (Y ω)‖ ^ p | 𝒢] ≤ᵐ[P] (fun ω => M (Y ω)) ∧
      ∫ ω, ‖Φ ω (Y ω)‖ ^ p ∂P ≤ ∫ ω, M (Y ω) ∂P := by
  let _ : MeasurableSpace Ω := mΩ
  have hY' : @Measurable Ω E mΩ _ Y := hY.mono h𝒢 le_rfl
  have hΦ : StronglyMeasurable fun ω => Φ ω (Y ω) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y ω => Φ ω y) hc
      fun y => (hm y).stronglyMeasurable).comp_measurable (hY'.prodMk measurable_id)
  have h0 : ∀ ω y, 0 ≤ ‖Φ ω y‖ ^ p := fun _ _ => pow_nonneg (norm_nonneg _) _
  have henorm : ∀ g : G, ‖g‖ₑ ^ p = ENNReal.ofReal (‖g‖ ^ p) := fun g => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfin : ∫⁻ ω, ‖Φ ω (Y ω)‖ₑ ^ p ∂P ≤ ∫⁻ ω, ENNReal.ofReal (M (Y ω)) ∂P := by
    have hfr := lintegral_mul_comp_randomPoint (P := P) h𝒢 hc hm hind hY (H := fun _ => 1)
      measurable_const (h := fun _ g => ‖g‖ₑ ^ p)
      ((ENNReal.continuous_pow p).comp (continuous_enorm.comp continuous_snd))
    simp only [one_mul] at hfr
    rw [hfr]
    refine lintegral_mono fun ω => ?_
    simp only [henorm]
    rw [← ofReal_integral_eq_lintegral_ofReal (hM (Y ω)).1 (ae_of_all _ fun ω' => h0 ω' _)]
    exact ENNReal.ofReal_le_ofReal (hM (Y ω)).2
  have hint : Integrable (fun ω => ‖Φ ω (Y ω)‖ ^ p) P := by
    refine ⟨(hΦ.norm.pow p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => h0 ω _)).2 ?_⟩
    simp only [← henorm]
    exact hfin.trans_lt hMY.lintegral_lt_top
  have hce : P[fun ω => ‖Φ ω (Y ω)‖ ^ p | 𝒢] ≤ᵐ[P] fun ω => M (Y ω) := by
    filter_upwards [condExp_comp_randomPoint (P := P) h𝒢 hc hm hind hY
      (h := fun _ g => ‖g‖ ^ p) (continuous_snd.norm.pow p) hint] with ω hω
    exact hω.trans_le (hM (Y ω)).2
  refine ⟨hint, hce, ?_⟩
  rw [← integral_condExp (μ := P) (f := fun ω => ‖Φ ω (Y ω)‖ ^ p) h𝒢]
  exact integral_mono_ae integrable_condExp hMY hce

omit [IsProbabilityMeasure P] in
private theorem flowDriver_memLp_of_integrable_pow {G : Type*} [NormedAddCommGroup G]
    {f : Ω → G} (hf : AEStronglyMeasurable f P) {p : ℕ} (hp : p ≠ 0)
    (h : Integrable (fun ω => ‖f ω‖ ^ p) P) : MemLp f p P :=
  (integrable_norm_rpow_iff hf (Nat.cast_ne_zero.2 hp) (ENNReal.natCast_ne_top p)).1
    (by simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using h)

/-- The increment at a point measurable at the initial time: moments. -/
theorem IsFlowDriver.increment_at_adapted (h : IsFlowDriver P 𝓕 s₀ Λ V) {p : ℕ} (hp : p ≠ 0)
    {A : ℝ} {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    (hmom : ∀ y, Integrable (fun ω => ‖V u' ω y - V u ω y‖ ^ p) P ∧
      ∫ ω, ‖V u' ω y - V u ω y‖ ^ p ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2))
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[𝓕 u] Y) :
    MemLp (fun ω => V u' ω (Y ω) - V u ω (Y ω)) p P ∧
      ∫ ω, ‖V u' ω (Y ω) - V u ω (Y ω)‖ ^ p ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) := by
  have hc : ∀ ω, Continuous fun y => V u' ω y - V u ω y := fun ω =>
    (h.smooth u' ω).continuous.sub (h.smooth u ω).continuous
  have hm : ∀ y, Measurable fun ω => V u' ω y - V u ω y := fun y =>
    (h.measurable u' y).sub (h.measurable u y)
  have key := flowDriver_freeze_moment (P := P) (h.le u) hc hm (h.indep u u' hu huu' hu') hY
    (p := p) (M := fun _ => A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2)) hmom (integrable_const _)
  have haem : AEStronglyMeasurable (fun ω => V u' ω (Y ω) - V u ω (Y ω)) P :=
    ((h.measurable_increment_comp hu huu' hu' (hY.mono (h.mono u u' hu huu') le_rfl)).mono
      (h.le u') le_rfl).aestronglyMeasurable
  exact ⟨flowDriver_memLp_of_integrable_pow haem hp key.1, by simpa using key.2.2⟩

/-- The increment at a point measurable at the initial time is conditionally centred. -/
theorem IsFlowDriver.condExp_increment_at_adapted (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable[𝓕 u] Y)
    (hint : Integrable (fun ω => V u' ω (Y ω) - V u ω (Y ω)) P) :
    P[fun ω => V u' ω (Y ω) - V u ω (Y ω) | 𝓕 u] =ᵐ[P] 0 := by
  have hc : ∀ ω, Continuous fun y => V u' ω y - V u ω y := fun ω =>
    (h.smooth u' ω).continuous.sub (h.smooth u ω).continuous
  have hm : ∀ y, Measurable fun ω => V u' ω y - V u ω y := fun y =>
    (h.measurable u' y).sub (h.measurable u y)
  have hfix : ∀ y, Integrable (fun ω => V u' ω y - V u ω y) P := fun y => by
    obtain ⟨A, -, hA⟩ := h.exists_increment_moments 1
    have := (hA u u' hu huu' hu' y y).1.1
    simp only [pow_one] at this
    exact (integrable_norm_iff (hm y).aestronglyMeasurable).1 this
  have hco : ∀ i : Fin d, ∀ᵐ ω ∂P,
      (P[fun ω => V u' ω (Y ω) - V u ω (Y ω) | 𝓕 u] ω) i = 0 := fun i => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := 𝓕 u) hint
    have h2 := condExp_comp_randomPoint (P := P) (h.le u) hc hm (h.indep u u' hu huu' hu') hY
      (h := fun _ g => g i) ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint)
    filter_upwards [h1, h2] with ω e₁ e₂
    refine e₁.trans (e₂.trans ?_)
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hfix (Y ω))).trans ?_
    rw [h.centred u u' (Y ω) hu huu' hu', map_zero]
  filter_upwards [ae_all_iff.2 hco] with ω hω
  exact PiLp.ext hω

/-- Two points measurable at the initial time: the conditional moment of the difference of the
increments. -/
theorem IsFlowDriver.increment_sub_at_adapted (h : IsFlowDriver P 𝓕 s₀ Λ V) {p : ℕ} (hp : p ≠ 0)
    {A : ℝ} {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    (hmom : ∀ x y, Integrable (fun ω => ‖(V u' ω x - V u ω x) - (V u' ω y - V u ω y)‖ ^ p) P ∧
      ∫ ω, ‖(V u' ω x - V u ω x) - (V u' ω y - V u ω y)‖ ^ p ∂P ≤
        A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ‖x - y‖ ^ p)
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable[𝓕 u] X) (hY : Measurable[𝓕 u] Y)
    (hXY : Integrable (fun ω => ‖X ω - Y ω‖ ^ p) P) :
    MemLp (fun ω => (V u' ω (X ω) - V u ω (X ω)) - (V u' ω (Y ω) - V u ω (Y ω))) p P ∧
      P[fun ω => ‖(V u' ω (X ω) - V u ω (X ω)) - (V u' ω (Y ω) - V u ω (Y ω))‖ ^ p | 𝓕 u]
        ≤ᵐ[P] (fun ω => A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ‖X ω - Y ω‖ ^ p) ∧
      ∫ ω, ‖(V u' ω (X ω) - V u ω (X ω)) - (V u' ω (Y ω) - V u ω (Y ω))‖ ^ p ∂P ≤
        A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ∫ ω, ‖X ω - Y ω‖ ^ p ∂P := by
  let Φ : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ω z => (V u' ω z.1 - V u ω z.1) - (V u' ω z.2 - V u ω z.2)
  have hc₀ : ∀ ω, Continuous fun y => V u' ω y - V u ω y := fun ω =>
    (h.smooth u' ω).continuous.sub (h.smooth u ω).continuous
  have hc : ∀ ω, Continuous (Φ ω) := fun ω =>
    ((hc₀ ω).comp continuous_fst).sub ((hc₀ ω).comp continuous_snd)
  have hm : ∀ z, Measurable fun ω => Φ ω z := fun z =>
    ((h.measurable u' _).sub (h.measurable u _)).sub ((h.measurable u' _).sub (h.measurable u _))
  have hind : Indep (⨆ z, MeasurableSpace.comap (fun ω => Φ ω z) inferInstance) (𝓕 u) P := by
    refine indep_of_indep_of_le_left (h.indep u u' hu huu' hu') (iSup_le fun z => ?_)
    have hle : ∀ y, Measurable[⨆ x, MeasurableSpace.comap (fun ω => V u' ω x - V u ω x)
        inferInstance] fun ω => V u' ω y - V u ω y := fun y =>
      measurable_iff_comap_le.2
        (le_iSup (fun x => MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance) y)
    exact measurable_iff_comap_le.1 ((hle z.1).fun_sub (hle z.2))
  have key := flowDriver_freeze_moment (P := P) (h.le u) hc hm hind (Y := fun ω => (X ω, Y ω))
    (hX.prodMk hY) (p := p)
    (M := fun z => A * ((u' - u : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ‖z.1 - z.2‖ ^ p)
    (fun z => hmom z.1 z.2) (hXY.const_mul _)
  have hmeas : ∀ Z : Ω → EuclideanSpace ℝ (Fin d), Measurable[𝓕 u] Z →
      Measurable fun ω => V u' ω (Z ω) - V u ω (Z ω) := fun Z hZ =>
    (h.measurable_increment_comp hu huu' hu' (hZ.mono (h.mono u u' hu huu') le_rfl)).mono
      (h.le u') le_rfl
  refine ⟨flowDriver_memLp_of_integrable_pow
    ((hmeas X hX).sub (hmeas Y hY)).aestronglyMeasurable hp key.1, key.2.1,
    key.2.2.trans_eq (integral_const_mul _ _)⟩

end MatrixChaos
