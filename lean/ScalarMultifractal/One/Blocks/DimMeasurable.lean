module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Joint measurability of the local dimensions (Section 14.1, Step 0)

Source: `sections/14b-one.tex:14`. For a random finite measure `κ_ω` on a separable metric space the
pair `L(κ_ω, x)` is jointly measurable in `(ω, x)`: the mass of an open ball is, and the lower and
upper limits as `r ↓ 0` may be taken along the rational radii, since `r ↦ κ_ω(B(x, r))` is continuous
from the left. The measurable space on `ω` is arbitrary, so the statement also applies to the
`σ`-algebras of the windows. -/

public section

open MeasureTheory Filter Topology Set ProbabilityTheory MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The mass of measurable sections of a measurable family of finite measures is measurable. -/
theorem measurable_measure_section {κ : Ω → Measure X} (hf : ∀ ω, IsFiniteMeasure (κ ω))
    (hκ : Measurable κ) {s : Set (Ω × X)} (hs : MeasurableSet s) :
    Measurable fun ω ↦ κ ω (Prod.mk ω ⁻¹' s) := by
  let N (ω : Ω) : ℝ≥0∞ := 1 + κ ω univ
  have hN : Measurable N := measurable_const.add ((Measure.measurable_coe MeasurableSet.univ).comp hκ)
  have hN0 (ω : Ω) : N ω ≠ 0 := by simp [N]
  have hNt (ω : Ω) : N ω ≠ ∞ := by simp [N]
  let K : Kernel Ω X := ⟨fun ω ↦ (N ω)⁻¹ • κ ω, Measure.measurable_of_measurable_coe _ fun E hE ↦ by
    exact hN.inv.mul ((Measure.measurable_coe hE).comp hκ)⟩
  have : IsFiniteKernel K := ⟨1, by simp, fun ω ↦ by
    change (N ω)⁻¹ * κ ω univ ≤ 1
    exact (mul_le_mul_right (le_add_self : κ ω univ ≤ N ω) _).trans (ENNReal.inv_mul_le_one _)⟩
  convert hN.mul (Kernel.measurable_kernel_prodMk_left (κ := K) hs) using 1
  funext ω
  change _ = N ω * ((N ω)⁻¹ * κ ω _)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (hN0 ω) (hNt ω), one_mul]

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- The quotient whose limits are the local dimensions. -/
private noncomputable def quot (μ : Measure X) (x : X) (r : ℝ) : EReal :=
  ENNReal.log (μ (Metric.ball x r)) / (Real.log r : EReal)

private theorem continuous_div_coe {c : ℝ} (hc : c ≠ 0) : Continuous fun a : EReal ↦ a / (c : EReal) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have hc' : ((c⁻¹ : ℝ) : EReal) ≠ 0 := by simpa using hc
  have h := (EReal.continuousAt_mul (p := (a, ((c⁻¹ : ℝ) : EReal))) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _)) (.inr hc') (.inr hc')).tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
  simpa only [ContinuousAt, div_eq_mul_inv, EReal.coe_inv, Function.comp_def, id] using h

omit [OpensMeasurableSpace X] in
private theorem tendsto_quot (μ : Measure X) (x : X) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℕ → ℝ}
    (hu : Monotone u) (hur : ∀ n, u n < r) (hlim : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun n ↦ quot μ x (u n)) atTop (𝓝 (quot μ x r)) := by
  have hb : Metric.ball x r = ⋃ n, Metric.ball x (u n) := by
    ext y
    simp only [Metric.mem_ball, mem_iUnion]
    exact ⟨fun h ↦ (hlim.eventually (lt_mem_nhds h)).exists, fun ⟨n, h⟩ ↦ h.trans (hur n)⟩
  have h₁ : Tendsto (fun n ↦ ENNReal.log (μ (Metric.ball x (u n)))) atTop
      (𝓝 (ENNReal.log (μ (Metric.ball x r)))) := by
    rw [hb]
    exact (ENNReal.continuous_log.tendsto _).comp
      (tendsto_measure_iUnion_atTop fun i j h ↦ Metric.ball_subset_ball (hu h))
  have hl : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
  have h₂ : Tendsto (fun n ↦ (((Real.log (u n))⁻¹ : ℝ) : EReal)) atTop
      (𝓝 (((Real.log r)⁻¹ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      (((Real.continuousAt_log hr.1.ne').tendsto.comp hlim).inv₀ hl)
  have h := (EReal.continuousAt_mul (p := (ENNReal.log (μ (Metric.ball x r)), (((Real.log r)⁻¹ : ℝ) : EReal)))
    (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)) (.inr (by simpa using hl))
    (.inr (by simpa using hl))).tendsto.comp (h₁.prodMk_nhds h₂)
  simpa only [quot, div_eq_mul_inv, EReal.coe_inv, Function.comp_def] using h

omit [OpensMeasurableSpace X] in
/-- The infimum over the radii below `(n+1)⁻¹` is the infimum over the rational ones, and likewise
for the supremum. -/
private theorem iInf_quot_eq (μ : Measure X) (x : X) (n : ℕ) :
    (⨅ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹, quot μ x r) =
      (⨅ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹}, quot μ x (q : ℝ)) ∧
    (⨆ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹, quot μ x r) =
      (⨆ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹}, quot μ x (q : ℝ)) := by
  have hn : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have key (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹) :
      ∃ v : ℕ → {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹},
        Tendsto (fun k ↦ quot μ x (v k : ℝ)) atTop (𝓝 (quot μ x r)) := by
    obtain ⟨u, hu, hur, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto r
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hr.1))
    refine ⟨fun k ↦ ⟨u (k + N), hN _ (by lia), (hur _).trans hr.2⟩, ?_⟩
    exact tendsto_quot μ x ⟨hr.1, hr.2.trans_le hn⟩ (u := fun k ↦ (u (k + N) : ℝ))
      (fun i j h ↦ Rat.cast_le.2 (hu.monotone (Nat.add_le_add_right h N))) (fun k ↦ hur _)
      (hlim.comp (tendsto_add_atTop_nat N))
  constructor
  · refine le_antisymm (le_iInf fun q ↦ iInf₂_le _ q.2) (le_iInf₂ fun r hr ↦ ?_)
    obtain ⟨v, hv⟩ := key r hr
    exact ge_of_tendsto' hv fun k ↦ iInf_le _ (v k)
  · refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup_le fun q ↦ le_iSup₂_of_le _ q.2 le_rfl)
    obtain ⟨v, hv⟩ := key r hr
    exact le_of_tendsto' hv fun k ↦ le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹} ↦
      quot μ x (q : ℝ)) (v k)

private theorem hasBasis_nhdsGT_zero :
    (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹ := by
  refine (nhdsGT_basis (0 : ℝ)).to_hasBasis (fun a ha ↦ ?_) fun n _ ↦ ⟨_, by positivity, subset_rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  exact ⟨n, trivial, Ioo_subset_Ioo_right (by rw [← one_div]; exact hn.le)⟩

/-- **The local dimensions `L(κ_ω, x)` are jointly measurable in `(ω, x)`** for a measurable family of
finite measures (Step 0). -/
theorem measurable_localDim [SecondCountableTopology X] {κ : Ω → Measure X}
    (hf : ∀ ω, IsFiniteMeasure (κ ω)) (hκ : Measurable κ) :
    Measurable fun p : Ω × X ↦ (lowerLocalDim (κ p.1) p.2, upperLocalDim (κ p.1) p.2) := by
  have hq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : Measurable fun p : Ω × X ↦ quot (κ p.1) p.2 r := by
    refine (continuous_div_coe (Real.log_neg hr.1 hr.2).ne).measurable.comp
      (ENNReal.measurable_log.comp ?_)
    exact measurable_measure_section (κ := fun p : Ω × X ↦ κ p.1) (fun p ↦ hf p.1)
      (hκ.comp measurable_fst) (s := {z | dist z.2 z.1.2 < r})
      (measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const)
  have hn (n : ℕ) (q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹}) :
      Measurable fun p : Ω × X ↦ quot (κ p.1) p.2 (q : ℝ) :=
    hq _ ⟨q.2.1, q.2.2.trans_le (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))⟩
  refine Measurable.prodMk ?_ ?_
  · convert Measurable.iSup fun n ↦ Measurable.iInf (hn n) using 1
    funext p
    change liminf (quot (κ p.1) p.2) _ = _
    simp only [hasBasis_nhdsGT_zero.liminf_eq_iSup_iInf, iSup_true, (iInf_quot_eq _ _ _).1]
  · convert Measurable.iInf fun n ↦ Measurable.iSup (hn n) using 1
    funext p
    change limsup (quot (κ p.1) p.2) _ = _
    simp only [hasBasis_nhdsGT_zero.limsup_eq_iInf_iSup, iInf_true, (iInf_quot_eq _ _ _).2]

end ScalarMultifractal.One.Blocks
