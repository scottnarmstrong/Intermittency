module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Filter.Curry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import AnomalousScaling.Model.Basic.Domains

/-! # The marked moment of a composition: the limit argument

Source: *The intermittent field*, `sections/10-second.tex:144-150` (Steps 3 and 4 of the proof of
Theorem 3.15(c)). `sccomp_limit` is the analytic core. Let `V_N` be maps bounded by `1` on `D` (the
sign differences `δU`), `Y_N` random maps of `D` into itself which depend on the extra randomness
only (`Ψ`), and `Z_N` fields depending on the shells only, with `γ_N⁻¹ V_N → c Z_N` in `L²` of the
uniform norm on `K = [-1/4, 1/4]^d`. If the marks `LL_N` and `Z_N` have uniform moments, `Z_N` has a
modulus of continuity small in `L²`, and `∫_K E|Y_N − x|^p ≤ C γ_N^{p/2}` with `p > 2`, then
`γ_N⁻¹ E[⟨V_N ∘ Y_N, w⟩ LL_N] − c E[⟨Z_N, w⟩ LL_N] → 0`, `⟨F, w⟩ = −∫_D F_i w`, for a continuous
weight `w` which vanishes outside `3^{-2} D`.

The paper's `f_γ` and `f` do not occur: since `Y_N` lives on its own factor, the probability of the
bad event `|Y_N x − x| ≥ η` factors out (Chebyshev), and on the good event the pathwise bound is
integrated directly.
-/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling Metric
open scoped ENNReal Pointwise

namespace IntermittentField

/-- `u v ≤ t⁻¹ u² + t v²` in `ℝ≥0∞`. -/
theorem sccomp_young (u v : ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤) :
    u * v ≤ t⁻¹ * u ^ 2 + t * v ^ 2 := by
  rcases le_total u (t * v) with h | h
  · refine le_add_of_le_right ((mul_le_mul_left h v).trans_eq ?_)
    ring
  · have hv : v ≤ t⁻¹ * u := by
      calc v = t⁻¹ * (t * v) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ht ht', one_mul]
        _ ≤ t⁻¹ * u := mul_le_mul_right h _
    refine le_add_of_le_left ((mul_le_mul_right hv u).trans_eq ?_)
    ring

/-- `E[f g] → 0` if `E[f²] → 0` and `E[g²]` is bounded; `f` need not be measurable. -/
theorem sccomp_tendsto_mul {ι α : Type*} [MeasurableSpace α] {l : Filter ι} (μ : ι → Measure α)
    (f g : ι → α → ℝ≥0∞) (hg : ∀ a, Measurable (g a)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hgC : ∀ a, ∫⁻ x, g a x ^ 2 ∂μ a ≤ C)
    (hf : Tendsto (fun a ↦ ∫⁻ x, f a x ^ 2 ∂μ a) l (𝓝 0)) :
    Tendsto (fun a ↦ ∫⁻ x, f a x * g a x ∂μ a) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨t, ht0, ht⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε2
  have ht0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht0.ne'
  filter_upwards [hf.eventually_le_const (u := t * (ε / 2))
    (pos_iff_ne_zero.2 (mul_ne_zero ht0' hε2))] with a ha
  calc ∫⁻ x, f a x * g a x ∂μ a
      ≤ ∫⁻ x, (t : ℝ≥0∞)⁻¹ * f a x ^ 2 + t * g a x ^ 2 ∂μ a :=
        lintegral_mono fun x ↦ sccomp_young _ _ ht0' ENNReal.coe_ne_top
    _ = (t : ℝ≥0∞)⁻¹ * (∫⁻ x, f a x ^ 2 ∂μ a) + t * ∫⁻ x, g a x ^ 2 ∂μ a := by
        rw [lintegral_add_right _ (((hg a).pow_const 2).const_mul _),
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ht0'),
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ (t : ℝ≥0∞)⁻¹ * (t * (ε / 2)) + t * C :=
        add_le_add (mul_le_mul_right ha _) (mul_le_mul_right (hgC a) _)
    _ ≤ ε / 2 + ε / 2 := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht0' ENNReal.coe_ne_top, one_mul,
          mul_comm (t : ℝ≥0∞)]
        exact add_le_add le_rfl ((mul_comm _ _).trans_le ht.le)
    _ = ε := ENNReal.add_halves ε

variable {d : ℕ}

/-- `3^{-2} D ⊆ K = [-1/4, 1/4]^d`. -/
theorem sccomp_cube_subset : cube (0 : Vec d) (-2) ⊆ closedBall 0 (1 / 4) := fun x hx ↦ by
  rw [cube, zero_vadd, mem_openCubeSet_originCube_iff] at hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have h3 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
  have h1 := (hx i).1
  have h2 := (hx i).2
  rw [h3] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- `K = [-1/4, 1/4]^d ⊆ D`. -/
theorem sccomp_ball_subset : closedBall (0 : Vec d) (1 / 4) ⊆ cube (0 : Vec d) 0 := fun x hx ↦ by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hx
  rw [cube, zero_vadd, mem_openCubeSet_originCube_iff]
  intro i
  have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hx i))
  rw [zpow_zero]
  constructor <;> linarith [h.1, h.2]

/-- **Steps 3 and 4 of the proof of Theorem 3.15(c)** (10:144-150). -/
theorem sccomp_limit {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : ℕ → Measure Ω) [∀ N, IsProbabilityMeasure (P N)] (T : Measure Θ) [IsProbabilityMeasure T]
    {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) {c : ℝ} (hc : 0 ≤ c)
    {w : Vec d → ℝ} (hw : Continuous w) (hw0 : ∀ x ∉ cube (0 : Vec d) (-2), w x = 0) (i : Fin d)
    {V : ℕ → Ω × Θ → Vec d → Vec d} (hVm : ∀ N, Measurable fun r : (Ω × Θ) × Vec d ↦ V N r.1 r.2)
    (hV1 : ∀ N q, ∀ x ∈ cube (0 : Vec d) 0, ‖V N q x‖ ≤ 1)
    {Y : ℕ → Θ → Vec d → Vec d} (hYm : ∀ N, Measurable fun r : Θ × Vec d ↦ Y N r.1 r.2)
    (hYD : ∀ N θ, MapsTo (Y N θ) (cube (0 : Vec d) 0) (cube (0 : Vec d) 0))
    {p : ℝ} (hp : 2 < p) {CY : ℝ} (hYp : ∀ N, ∫⁻ x in closedBall (0 : Vec d) (1 / 4),
      ∫⁻ θ, ‖Y N θ x - x‖ₑ ^ p ∂T ≤ ENNReal.ofReal (CY * γ N ^ (p / 2)))
    {Z : ℕ → Ω → Vec d → Vec d} (hZm : ∀ N, Measurable fun r : Ω × Vec d ↦ Z N r.1 r.2)
    (hZc : ∀ N ω, ContinuousOn (Z N ω) (cube (0 : Vec d) 0))
    {LL : ℕ → Ω → ℝ} (hLLm : ∀ N, Measurable (LL N)) {CL : ℝ≥0∞} (hCL : CL ≠ ⊤)
    (hLL : ∀ N, ∫⁻ ω, ‖LL N ω‖ₑ ^ 2 ∂P N ≤ CL)
    {B : ℕ → Ω → ℝ≥0∞} (hBm : ∀ N, Measurable (B N)) {CB : ℝ≥0∞} (hCB : CB ≠ ⊤)
    (hB : ∀ N, ∫⁻ ω, B N ω ^ 2 ∂P N ≤ CB)
    (hZB : ∀ N ω, ∀ x ∈ closedBall (0 : Vec d) (1 / 4), ‖Z N ω x‖ₑ ≤ B N ω)
    {W : ℝ → ℕ → Ω → ℝ≥0∞} (hWm : ∀ η N, Measurable (W η N))
    (hW : Tendsto (fun a : ℝ × ℕ ↦ ∫⁻ ω, W a.1 a.2 ω ^ 2 ∂P a.2)
      ((𝓝[>] (0 : ℝ)).curry atTop) (𝓝 0))
    (hZW : ∀ η, 0 < η → ∀ N ω, ∀ x ∈ closedBall (0 : Vec d) (1 / 4),
      ∀ y ∈ closedBall (0 : Vec d) (1 / 4), dist y x ≤ η →
        ‖Z N ω y - Z N ω x‖ₑ ≤ W η N ω + ENNReal.ofReal η * B N ω)
    (hS : Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ closedBall (0 : Vec d) (1 / 4),
      ‖(γ N)⁻¹ • V N q x - c • Z N q.1 x‖ₑ) ^ 2 ∂(P N).prod T) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (γ N)⁻¹ * (∫ q, (-∫ x in cube (0 : Vec d) 0, V N q (Y N q.2 x) i * w x) *
        LL N q.1 ∂(P N).prod T) -
      c * ∫ ω, (-∫ x in cube (0 : Vec d) 0, Z N ω x i * w x) * LL N ω ∂P N) atTop (𝓝 0) := by
  set D := cube (0 : Vec d) 0 with hD
  set A := cube (0 : Vec d) (-2) with hA
  set K := closedBall (0 : Vec d) (1 / 4) with hK
  have hAK : A ⊆ K := sccomp_cube_subset
  have hKD : K ⊆ D := sccomp_ball_subset
  have hDm : MeasurableSet D := (Model.cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hAm : MeasurableSet A := (Model.cube_isDomain (0 : Vec d) (-2)).1.measurableSet
  have hDfin : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  have hvD : volume D ≠ ⊤ := (Model.cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  have hvA : volume A ≠ ⊤ := (Model.cube_isDomain (0 : Vec d) (-2)).2.1.measure_lt_top.ne
  obtain ⟨Λ, hΛ⟩ := hw.bounded_above_of_compact_support (HasCompactSupport.intro
    (isCompact_closedBall (0 : Vec d) (1 / 4)) fun x hx ↦ hw0 x fun h ↦ hx (hAK h))
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  have hwe (x : Vec d) : ‖w x‖ₑ ≤ ENNReal.ofReal Λ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hΛ x)
  -- the two pairings
  set F : ℕ → Ω × Θ → ℝ := fun N q ↦ -∫ x in D, V N q (Y N q.2 x) i * w x with hF
  set X : ℕ → Ω → ℝ := fun N ω ↦ -∫ x in D, Z N ω x i * w x with hX
  have hVYm (N : ℕ) : Measurable fun r : (Ω × Θ) × Vec d ↦ V N r.1 (Y N r.1.2 r.2) i * w r.2 :=
    ((measurable_pi_apply i).comp ((hVm N).comp (measurable_fst.prodMk
      ((hYm N).comp (measurable_fst.snd.prodMk measurable_snd))))).mul
      (hw.measurable.comp measurable_snd)
  have hFm (N : ℕ) : Measurable (F N) :=
    ((hVYm N).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict D)).measurable.neg
  have hXm (N : ℕ) : Measurable (X N) :=
    ((((measurable_pi_apply i).comp (hZm N)).mul
      (hw.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict D)).measurable.neg
  have hFi (N : ℕ) (q : Ω × Θ) :
      Integrable (fun x ↦ V N q (Y N q.2 x) i * w x) (volume.restrict D) := by
    refine Integrable.of_bound ((hVYm N).comp measurable_prodMk_left).aestronglyMeasurable Λ ?_
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [norm_mul]
    exact (mul_le_mul ((norm_le_pi_norm _ i).trans (hV1 N q _ (hYD N q.2 hx))) (hΛ x)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul Λ)
  have hXi (N : ℕ) (ω : Ω) : Integrable (fun x ↦ Z N ω x i * w x) (volume.restrict D) := by
    have h : IntegrableOn (fun x ↦ Z N ω x i * w x) K :=
      ((((continuous_apply i).comp_continuousOn ((hZc N ω).mono hKD)).mul
        hw.continuousOn)).integrableOn_compact (isCompact_closedBall _ _)
    exact h.of_forall_sdiff_eq_zero hDm fun x hx ↦ by rw [hw0 x fun h ↦ hx.2 (hAK h), mul_zero]
  -- moments
  have hLLsq (N : ℕ) : ∫⁻ q, ‖LL N q.1‖ₑ ^ 2 ∂(P N).prod T ≤ CL :=
    (measurePreserving_fst.lintegral_comp ((hLLm N).enorm.pow_const 2)).trans_le (hLL N)
  have hL1 (N : ℕ) : ∫⁻ ω, ‖LL N ω‖ₑ ∂P N ≤ 1 + CL := by
    refine (lintegral_mono fun ω ↦ ?_).trans ((lintegral_add_left measurable_const _).trans_le
      (add_le_add (show ∫⁻ _, (1 : ℝ≥0∞) ∂P N ≤ 1 by simp) (hLL N)))
    simpa using sccomp_young 1 ‖LL N ω‖ₑ one_ne_zero ENNReal.one_ne_top
  have hBL (N : ℕ) : ∫⁻ ω, B N ω * ‖LL N ω‖ₑ ∂P N ≤ CB + CL := by
    refine (lintegral_mono fun ω ↦ ?_).trans ((lintegral_add_left ((hBm N).pow_const 2) _).trans_le
      (add_le_add (hB N) (hLL N)))
    simpa using sccomp_young (B N ω) ‖LL N ω‖ₑ one_ne_zero ENNReal.one_ne_top
  have hXB (N : ℕ) (ω : Ω) : ‖X N ω‖ₑ ≤ ENNReal.ofReal Λ * volume D * B N ω := by
    have hle : ∀ x ∈ D, ‖Z N ω x i * w x‖ₑ ≤
        A.indicator (fun _ ↦ B N ω * ENNReal.ofReal Λ) x := fun x _ ↦ by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, enorm_mul]
        refine mul_le_mul' (le_trans ?_ (hZB N ω x (hAK hx))) (hwe x)
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm _ i)
      · rw [hw0 x hx, mul_zero, enorm_zero]
        exact zero_le
    rw [hX, enorm_neg]
    refine (enorm_integral_le_lintegral_enorm _).trans ((setLIntegral_mono'
      hDm hle).trans ?_)
    refine (lintegral_mono fun x ↦ indicator_le_self _ _ x).trans_eq ?_
    rw [setLIntegral_const]
    ring
  have hFL (N : ℕ) : Integrable (fun q ↦ F N q * LL N q.1) ((P N).prod T) := by
    have hL : Integrable (fun q : Ω × Θ ↦ LL N q.1) ((P N).prod T) := by
      refine ⟨((hLLm N).comp measurable_fst).aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt ?_ (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCL⟩).lt_top
      exact (measurePreserving_fst.lintegral_comp (hLLm N).enorm).trans_le (hL1 N)
    refine hL.bdd_mul (c := Λ * volume.real D) (hFm N).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [hF, norm_neg]
    refine norm_setIntegral_le_of_norm_le_const hvD.lt_top fun x hx ↦ ?_
    rw [norm_mul]
    exact (mul_le_mul ((norm_le_pi_norm _ i).trans (hV1 N q _ (hYD N q.2 hx))) (hΛ x)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul Λ)
  have hXL (N : ℕ) : Integrable (fun ω ↦ X N ω * LL N ω) (P N) := by
    refine ⟨((hXm N).mul (hLLm N)).aestronglyMeasurable, ?_⟩
    have hC : ENNReal.ofReal Λ * volume D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvD
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lt_of_le_of_lt
      ((lintegral_const_mul' _ _ hC).trans_le (mul_le_mul_right (hBL N) _))
      (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_ne_top.2 ⟨hCB, hCL⟩).lt_top))
    rw [enorm_mul, ← mul_assoc]
    exact mul_le_mul_left (hXB N ω) _
  have heq (N : ℕ) : (γ N)⁻¹ * (∫ q, F N q * LL N q.1 ∂(P N).prod T) -
      c * ∫ ω, X N ω * LL N ω ∂P N =
      ∫ q, ((γ N)⁻¹ * F N q - c * X N q.1) * LL N q.1 ∂(P N).prod T := by
    have h1 : ∫ q, X N q.1 * LL N q.1 ∂(P N).prod T = ∫ ω, X N ω * LL N ω ∂P N := by
      rw [integral_fun_fst (ν := T) fun ω ↦ X N ω * LL N ω, probReal_univ, one_smul]
    rw [← h1, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hFL N).const_mul _) (((hXL N).comp_fst T).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
  -- the bad event
  set bad : ℝ → ℕ → Θ × Vec d → ℝ≥0∞ := fun η N ↦
    {r : Θ × Vec d | ENNReal.ofReal η ≤ ‖Y N r.1 r.2 - r.2‖ₑ}.indicator 1 with hbad
  have hbadm (η : ℝ) (N : ℕ) : Measurable (bad η N) :=
    measurable_one.indicator (measurableSet_le measurable_const
      ((hYm N).sub measurable_snd).enorm)
  set H : ℝ → ℕ → Θ → ℝ≥0∞ := fun η N θ ↦ ∫⁻ x in A, bad η N (θ, x) with hH
  have hHm (η : ℝ) (N : ℕ) : Measurable (H η N) := (hbadm η N).lintegral_prod_right'
  have hHint (η : ℝ) (hη : 0 < η) (N : ℕ) : ∫⁻ θ, H η N θ ∂T ≤
      (ENNReal.ofReal η ^ p)⁻¹ * (ENNReal.ofReal CY * ENNReal.ofReal (γ N ^ (p / 2))) := by
    have hp0 : 0 < p := two_pos.trans hp
    have hη0 : ENNReal.ofReal η ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hη) ENNReal.ofReal_ne_top).ne'
    have hηt : ENNReal.ofReal η ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have hYx (x : Vec d) : Measurable fun θ ↦ ‖Y N θ x - x‖ₑ ^ p :=
      ((((hYm N).comp measurable_prodMk_right).sub_const x).enorm).pow_const p
    have hcheb (x : Vec d) :
        ∫⁻ θ, bad η N (θ, x) ∂T ≤ (ENNReal.ofReal η ^ p)⁻¹ * ∫⁻ θ, ‖Y N θ x - x‖ₑ ^ p ∂T := by
      have hs : MeasurableSet {θ | ENNReal.ofReal η ≤ ‖Y N θ x - x‖ₑ} :=
        measurableSet_le measurable_const
          (((hYm N).comp measurable_prodMk_right).sub_const x).enorm
      have e : (fun θ ↦ bad η N (θ, x)) =
          {θ | ENNReal.ofReal η ≤ ‖Y N θ x - x‖ₑ}.indicator 1 := rfl
      rw [e, lintegral_indicator_one hs, mul_comm, ← div_eq_mul_inv]
      refine le_trans (measure_mono fun θ hθ ↦ ?_)
        (meas_ge_le_lintegral_div (hYx x).aemeasurable hη0 hηt)
      exact ENNReal.rpow_le_rpow hθ hp0.le
    calc ∫⁻ θ, H η N θ ∂T = ∫⁻ x in A, ∫⁻ θ, bad η N (θ, x) ∂T :=
          lintegral_lintegral_swap (hbadm η N).aemeasurable
      _ ≤ ∫⁻ x in K, (ENNReal.ofReal η ^ p)⁻¹ * ∫⁻ θ, ‖Y N θ x - x‖ₑ ^ p ∂T :=
          (lintegral_mono fun x ↦ hcheb x).trans (lintegral_mono_set hAK)
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hη0),
            ← ENNReal.ofReal_mul' (Real.rpow_nonneg (hγ N).le _)]
          exact mul_le_mul_right (hYp N) _
  -- the pathwise bound
  set S : ℕ → Ω × Θ → ℝ≥0∞ := fun N q ↦
    ⨆ x ∈ K, ‖(γ N)⁻¹ • V N q x - c • Z N q.1 x‖ₑ with hSdef
  set I : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (γ N)⁻¹ with hI
  set cc : ℝ≥0∞ := ENNReal.ofReal c with hcc
  have hpt (η : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (N : ℕ) (q : Ω × Θ) (x : Vec d) (hx : x ∈ A) :
      ‖(γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x‖ₑ ≤
        (S N q + cc * (W η N q.1 + ENNReal.ofReal η * B N q.1)) +
          bad η N (q.2, x) * (I N + cc * B N q.1) := by
    have hxK : x ∈ K := hAK hx
    have hYx : Y N q.2 x ∈ D := hYD N q.2 (hKD hxK)
    have hce : ‖c‖ₑ = cc := Real.enorm_of_nonneg hc
    by_cases hb : ENNReal.ofReal η ≤ ‖Y N q.2 x - x‖ₑ
    · have h1 : bad η N (q.2, x) = 1 := indicator_of_mem
        (show (q.2, x) ∈ {r : Θ × Vec d | _ ≤ ‖Y N r.1 r.2 - r.2‖ₑ} from hb) _
      rw [h1, one_mul]
      refine le_trans ?_ le_add_self
      refine enorm_sub_le.trans (add_le_add ?_ ?_)
      · rw [enorm_smul, Real.enorm_of_nonneg (inv_nonneg.2 (hγ N).le)]
        refine mul_le_of_le_one_right' ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hV1 N q _ hYx)
      · rw [enorm_smul, hce]
        exact mul_le_mul_right (hZB N q.1 x hxK) _
    · refine le_trans ?_ le_self_add
      rw [not_le, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hη] at hb
      have hdist : dist (Y N q.2 x) x ≤ η := (dist_eq_norm _ _).trans_le hb.le
      have hYK : Y N q.2 x ∈ K := by
        have h19 : ‖x‖ ≤ 1 / 8 := by
          have h := hx
          rw [hA, cube, zero_vadd, mem_openCubeSet_originCube_iff] at h
          refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ ?_
          have h3 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
          have h1 := (h j).1
          have h2 := (h j).2
          rw [h3] at h1 h2
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        rw [hK, mem_closedBall_zero_iff]
        have := norm_le_norm_add_norm_sub' (Y N q.2 x) x
        linarith
      have hsplit : (γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x =
          ((γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 (Y N q.2 x)) +
            c • (Z N q.1 (Y N q.2 x) - Z N q.1 x) := by
        rw [smul_sub]
        abel
      rw [hsplit]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact le_iSup₂ (f := fun y (_ : y ∈ K) ↦ ‖(γ N)⁻¹ • V N q y - c • Z N q.1 y‖ₑ) _ hYK
      · rw [enorm_smul, hce]
        exact mul_le_mul_right (hZW η hη N q.1 x hxK _ hYK hdist) _
  -- the four terms
  set t₁ : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, S N q * ‖LL N q.1‖ₑ ∂(P N).prod T with ht₁
  set t₂ : ℝ × ℕ → ℝ≥0∞ := fun a ↦ ∫⁻ ω, W a.1 a.2 ω * ‖LL a.2 ω‖ₑ ∂P a.2 with ht₂
  set t₄ : ℝ × ℕ → ℝ≥0∞ := fun a ↦ (ENNReal.ofReal a.1 ^ p)⁻¹ * (ENNReal.ofReal CY *
    ((1 + CL) * ENNReal.ofReal (γ a.2 ^ (p / 2 - 1)) +
      cc * (CB + CL) * ENNReal.ofReal (γ a.2 ^ (p / 2)))) with ht₄
  set G : ℝ × ℕ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal Λ *
    (volume A * t₁ a.2 + volume A * cc * t₂ a +
      volume A * cc * (ENNReal.ofReal a.1 * (CB + CL)) + t₄ a) with hG
  have hbound (η : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (N : ℕ) :
      ‖∫ q, ((γ N)⁻¹ * F N q - c * X N q.1) * LL N q.1 ∂(P N).prod T‖ₑ ≤ G (η, N) := by
    have hq (q : Ω × Θ) : ‖(γ N)⁻¹ * F N q - c * X N q.1‖ₑ ≤ ENNReal.ofReal Λ *
        ((S N q + cc * (W η N q.1 + ENNReal.ofReal η * B N q.1)) * volume A +
          H η N q.2 * (I N + cc * B N q.1)) := by
      set R := S N q + cc * (W η N q.1 + ENNReal.ofReal η * B N q.1) with hR
      set k := I N + cc * B N q.1 with hk
      have hbx : Measurable fun x ↦ bad η N (q.2, x) := (hbadm η N).comp measurable_prodMk_left
      have e : (γ N)⁻¹ * F N q - c * X N q.1 =
          -∫ x in D, ((γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x) i * w x := by
        have h : (fun x ↦ ((γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x) i * w x) = fun x ↦
            (γ N)⁻¹ * (V N q (Y N q.2 x) i * w x) - c * (Z N q.1 x i * w x) := by
          funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h, integral_sub ((hFi N q).const_mul _) ((hXi N q.1).const_mul _),
          integral_const_mul, integral_const_mul]
        simp only [hF, hX]
        ring
      have hle : ∀ x ∈ D, ‖((γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x) i * w x‖ₑ ≤
          A.indicator (fun x ↦ ENNReal.ofReal Λ * (R + bad η N (q.2, x) * k)) x := fun x _ ↦ by
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, enorm_mul, mul_comm]
          refine mul_le_mul' (hwe x) (le_trans ?_ (hpt η hη hη8 N q x hx))
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm
            ((γ N)⁻¹ • V N q (Y N q.2 x) - c • Z N q.1 x) i)
        · rw [hw0 x hx, mul_zero, enorm_zero]
          exact zero_le
      rw [e, enorm_neg]
      refine (enorm_integral_le_lintegral_enorm _).trans ((setLIntegral_mono' hDm hle).trans ?_)
      refine (lintegral_indicator_le _ _).trans ((lintegral_mono'
        (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl).trans_eq ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        setLIntegral_const, lintegral_mul_const _ hbx]
    have hLq : Measurable fun q : Ω × Θ ↦ ‖LL N q.1‖ₑ := (hLLm N).enorm.comp measurable_fst
    have hsum (q : Ω × Θ) : ‖(γ N)⁻¹ * F N q - c * X N q.1‖ₑ * ‖LL N q.1‖ₑ ≤
        ENNReal.ofReal Λ * (volume A * (S N q * ‖LL N q.1‖ₑ) +
          volume A * cc * (W η N q.1 * ‖LL N q.1‖ₑ) +
          volume A * cc * (ENNReal.ofReal η * (B N q.1 * ‖LL N q.1‖ₑ)) +
          ((I N + cc * B N q.1) * ‖LL N q.1‖ₑ) * H η N q.2) :=
      (mul_le_mul_left (hq q) _).trans_eq (by ring)
    have hWL : Measurable fun q : Ω × Θ ↦ W η N q.1 * ‖LL N q.1‖ₑ :=
      ((hWm η N).comp measurable_fst).mul hLq
    have hBLm : Measurable fun q : Ω × Θ ↦ B N q.1 * ‖LL N q.1‖ₑ :=
      ((hBm N).comp measurable_fst).mul hLq
    have hkm : Measurable fun ω ↦ (I N + cc * B N ω) * ‖LL N ω‖ₑ :=
      (measurable_const.add ((hBm N).const_mul _)).mul (hLLm N).enorm
    have hkH : Measurable fun q : Ω × Θ ↦ ((I N + cc * B N q.1) * ‖LL N q.1‖ₑ) * H η N q.2 :=
      (hkm.comp measurable_fst).mul ((hHm η N).comp measurable_snd)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [enorm_mul _ (LL N _)]
    refine (lintegral_mono hsum).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have hvc : volume A * cc ≠ ⊤ := ENNReal.mul_ne_top hvA ENNReal.ofReal_ne_top
    rw [lintegral_add_right _ hkH,
      lintegral_add_right _ ((hBLm.const_mul _).const_mul _),
      lintegral_add_right _ (hWL.const_mul _), lintegral_const_mul' _ _ hvA,
      lintegral_const_mul' _ _ hvc, lintegral_const_mul' _ _ hvc,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _))
      (mul_le_mul_right (mul_le_mul_right ?_ _) _)) ?_
    · exact (measurePreserving_fst.lintegral_comp ((hWm η N).mul (hLLm N).enorm)).le
    · exact (measurePreserving_fst.lintegral_comp
        ((hBm N).mul (hLLm N).enorm)).trans_le (hBL N)
    · rw [lintegral_prod_mul hkm.aemeasurable (hHm η N).aemeasurable]
      have hk : ∫⁻ ω, (I N + cc * B N ω) * ‖LL N ω‖ₑ ∂P N ≤
          I N * (1 + CL) + cc * (CB + CL) := by
        simp only [add_mul, mul_assoc]
        rw [lintegral_add_left ((hLLm N).enorm.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add (mul_le_mul_right (hL1 N) _) (mul_le_mul_right (hBL N) _)
      refine (mul_le_mul' hk (hHint η hη N)).trans_eq ?_
      have hpow : I N * ENNReal.ofReal (γ N ^ (p / 2)) = ENNReal.ofReal (γ N ^ (p / 2 - 1)) := by
        rw [hI, ← ENNReal.ofReal_mul (inv_nonneg.2 (hγ N).le), Real.rpow_sub_one (hγ N).ne',
          inv_mul_eq_div]
      simp only [ht₄]
      rw [← hpow]
      ring
  -- the limit
  set l : Filter (ℝ × ℕ) := (𝓝[>] (0 : ℝ)).curry atTop with hl
  have hfst : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := tendsto_fst.mono_left curry_le_prod
  have hsnd : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  have h1 : Tendsto t₁ atTop (𝓝 0) := sccomp_tendsto_mul (fun N ↦ (P N).prod T) S
    (fun N q ↦ ‖LL N q.1‖ₑ) (fun N ↦ (hLLm N).enorm.comp measurable_fst) hCL hLLsq hS
  have h2 : Tendsto t₂ l (𝓝 0) := sccomp_tendsto_mul (fun a : ℝ × ℕ ↦ P a.2)
    (fun a : ℝ × ℕ ↦ W a.1 a.2) (fun (a : ℝ × ℕ) ω ↦ ‖LL a.2 ω‖ₑ)
    (fun a : ℝ × ℕ ↦ (hLLm a.2).enorm) hCL (fun a : ℝ × ℕ ↦ hLL a.2) hW
  have h3 : Tendsto (fun a : ℝ × ℕ ↦ ENNReal.ofReal a.1 * (CB + CL)) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hfst.mono_right nhdsWithin_le_nhds)
    rw [ENNReal.ofReal_zero] at h
    have := ENNReal.Tendsto.mul_const (b := CB + CL) h (Or.inr (ENNReal.add_ne_top.2 ⟨hCB, hCL⟩))
    rwa [zero_mul] at this
  have h4 : Tendsto t₄ l (𝓝 0) := by
    have hpow : ∀ q : ℝ, 0 < q → Tendsto (fun N ↦ ENNReal.ofReal (γ N ^ q)) atTop (𝓝 0) :=
      fun q hq ↦ by
        have h := ENNReal.tendsto_ofReal (hγ0.rpow_const (p := q) (Or.inr hq.le))
        rwa [Real.zero_rpow hq.ne', ENNReal.ofReal_zero] at h
    have hη (η : ℝ) (hη : 0 < η) : Tendsto (fun N ↦ t₄ (η, N)) atTop (𝓝 0) := by
      have ha := ENNReal.Tendsto.const_mul (a := 1 + CL) (hpow (p / 2 - 1) (by linarith))
        (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCL⟩))
      have hb := ENNReal.Tendsto.const_mul (a := cc * (CB + CL)) (hpow (p / 2) (by linarith))
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hCB, hCL⟩)))
      have hab := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal CY) (ha.add hb)
        (Or.inr ENNReal.ofReal_ne_top)
      simp only [mul_zero, add_zero] at hab
      have := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal η ^ p)⁻¹) hab
        (Or.inr (ENNReal.inv_ne_top.2
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hη) ENNReal.ofReal_ne_top).ne'))
      rwa [mul_zero] at this
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ eventually_curry_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin] with η hη'
    exact (hη η hη').eventually_le_const hε
  have hGt : Tendsto G l (𝓝 0) := by
    have hvc : volume A * cc ≠ ⊤ := ENNReal.mul_ne_top hvA ENNReal.ofReal_ne_top
    have a1 := ENNReal.Tendsto.const_mul (a := volume A) (h1.comp hsnd) (Or.inr hvA)
    have a2 := ENNReal.Tendsto.const_mul (a := volume A * cc) h2 (Or.inr hvc)
    have a3 := ENNReal.Tendsto.const_mul (a := volume A * cc) h3 (Or.inr hvc)
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Λ) (((a1.add a2).add a3).add h4)
      (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, add_zero] at this
    exact this
  have hlim : Tendsto (fun N ↦
      ‖∫ q, ((γ N)⁻¹ * F N q - c * X N q.1) * LL N q.1 ∂(P N).prod T‖ₑ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    have h := eventually_curry_iff.1 (hGt.eventually_le_const hε)
    obtain ⟨η, hηN, hη0, hη8⟩ :=
      (h.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
    filter_upwards [hηN] with N hN
    exact (hbound η hη0 hη8 N).trans hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simp only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] at this
  refine this.congr fun N ↦ ?_
  exact (congrArg _ (heq N)).symm

end IntermittentField
