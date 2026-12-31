module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.Scaling.Viscosity
public import ScalarMultifractal.One.Blocks.FreshEnv
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Inviscid.MeasureProps.Mean.Symm
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.Viscous
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import ScalarMultifractal.One.Blocks.Units

/-! # One sequence of viscosities for all windows (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:101`. The windows are countably many. There are a deterministic sequence
`ν_n ↓ 0` and an event of probability one on which the viscous energy measures of all the environments
`ω^{(W)}` converge weakly: the integrals of a countable dense family of functions converge along a
sequence for which the sum of their mean errors is finite, and the other continuous functions follow. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem abs_entry_le_trace (J : Mat d) (a b : Fin d) :
    |(J.transpose * J) a b| ≤ ∑ c, (J.transpose * J) c c :=
  ivmex_abs_le_trace (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self J) a b

/-- The viscous integrals of two close functions are close. -/
private theorem abs_ivmeasC_sub_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g) {δ : ℝ}
    (h : ∀ x ∈ closure (cube (0 : Vec d) 0), |f x - g x| ≤ δ) (a b : Fin d) :
    |ivmeasC_A M ν ω f a b - ivmeasC_A M ν ω g a b| ≤ δ * ∑ c, ivmeasC_A M ν ω (fun _ ↦ 1) c c := by
  have hσ : 0 ≤ ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 :=
    div_nonneg ν.2.le (Annealed.sigmaBar _ _).2.le
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)).restrict (cube 0 0), x ∈ closure (cube (0 : Vec d) 0) :=
    (ae_restrict_mem (measurableSet_cube 0 0)).mono fun _ hx ↦ subset_closure hx
  have hint {f : Vec d → ℝ} (hf : Continuous f) (a b : Fin d) : Integrable (fun x ↦ f x *
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) (volume.restrict (cube 0 0)) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact (ivpropA_integrable_entry ν ω a b).bdd_mul hf.aestronglyMeasurable (hae.mono hC)
  have hint1 (a b : Fin d) := hint (f := fun _ ↦ 1) continuous_const a b
  simp only [ivmeasC_A_apply]
  rw [← mul_sub, ← Finset.mul_sum, mul_left_comm, abs_mul, abs_of_nonneg hσ,
    ← integral_sub (hint hf a b) (hint hg a b), ← integral_finsetSum _ fun c _ ↦ hint1 c c,
    ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun c _ ↦ hint1 c c).const_mul δ) ?_
  filter_upwards [hae] with x hx
  rw [← sub_mul, norm_mul]
  simp only [one_mul]
  exact mul_le_mul (h x hx) (abs_entry_le_trace _ a b) (norm_nonneg _) ((abs_nonneg _).trans (h x hx))

/-- Convergence of the integrals of a dense family and of `1` gives that of all continuous functions. -/
private theorem tendsto_of_dense (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {m : VectorMeasure (Vec d) (Mat d)}
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ closure (cube (0 : Vec d) 0)))
    {f : ℕ → Vec d → ℝ} (hf : ∀ k, Continuous (f k))
    (hd : ∀ g : Vec d → ℝ, Continuous g → ∀ δ > 0, ∃ k, ∀ x ∈ closure (cube (0 : Vec d) 0), |g x - f k x| ≤ δ)
    (h1 : Tendsto (fun n ↦ ivmeasC_A M (ν n) ω fun _ ↦ 1) atTop (𝓝 (∫ᵛ _, (1 : ℝ) ∂•m)))
    (h : ∀ k, Tendsto (fun n ↦ ivmeasC_A M (ν n) ω (f k)) atTop (𝓝 (∫ᵛ x, f k x ∂•m)))
    {g : Vec d → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ ivmeasC_A M (ν n) ω g) atTop (𝓝 (∫ᵛ x, g x ∂•m)) := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  have hent {F : ℕ → Mat d} {B : Mat d} (h : Tendsto F atTop (𝓝 B)) (a b : Fin d) :
      Tendsto (fun n ↦ F n a b) atTop (𝓝 (B a b)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) b
  set T := ∑ c, (∫ᵛ _, (1 : ℝ) ∂•m : Mat d) c c
  have hT : Tendsto (fun n ↦ ∑ c, ivmeasC_A M (ν n) ω (fun _ ↦ 1) c c) atTop (𝓝 T) :=
    tendsto_finsetSum _ fun c _ ↦ hent h1 c c
  obtain ⟨V, hV, hVb⟩ : ∃ V : ℝ, 0 ≤ V ∧ ∀ (f g : Vec d → ℝ) (δ : ℝ), Continuous f → Continuous g → 0 ≤ δ →
      (∀ x ∈ closure (cube (0 : Vec d) 0), |f x - g x| ≤ δ) →
      ‖(∫ᵛ x, f x ∂•m) - ∫ᵛ x, g x ∂•m‖ ≤ δ * V :=
    ⟨_, measureReal_nonneg, fun f g δ hf hg hδ h ↦ ivuniq_norm_integral_sub_le hK hm hf hg hδ h⟩
  have hD : 0 < |T| + V + 1 := by positivity
  obtain ⟨k, hk⟩ := hd g hg (ε / (4 * (|T| + V + 1))) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hT.eventually_lt_const (lt_add_one T)).and
    (Metric.tendsto_nhds.1 (hent (h k) a b) (ε / 2) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hN n hn.le
  have h4 := abs_ivmeasC_sub_le M (ν n) ω hg (hf k) hk a b
  have h5 : |(∫ᵛ x, g x ∂•m : Mat d) a b - (∫ᵛ x, f k x ∂•m : Mat d) a b| ≤ ε / (4 * (|T| + V + 1)) * V :=
    (Matrix.norm_entry_le_entrywise_sup_norm (∫ᵛ x, g x ∂•m - ∫ᵛ x, f k x ∂•m)).trans
      (hVb _ _ _ hg (hf k) (by positivity) hk)
  have h6 : ε / (4 * (|T| + V + 1)) * (∑ c, ivmeasC_A M (ν n) ω (fun _ ↦ 1) c c) ≤ ε / 4 := by
    calc _ ≤ ε / (4 * (|T| + V + 1)) * (|T| + V + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self T]) (by positivity)
      _ = ε / 4 := by field_simp
  have h7 : ε / (4 * (|T| + V + 1)) * V < ε / 4 := by
    calc _ < ε / (4 * (|T| + V + 1)) * (|T| + V + 1) :=
          mul_lt_mul_of_pos_left (by linarith [abs_nonneg T]) (by positivity)
      _ = ε / 4 := by field_simp
  rw [Real.dist_eq] at h3 ⊢
  have h8 := abs_le.1 (h4.trans h6)
  have h9 := abs_lt.1 h3
  have h10 := abs_lt.1 (h5.trans_lt h7)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **One sequence of viscosities for countably many windows.** -/
theorem exists_seq_tendsto_windows {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    {ι : Type*} [Countable ι] (x : ι → Vec d) (w : ι → ℤ) :
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun n ↦ (ν n).1) atTop (𝓝[>] 0) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ i, ∀ χ : Vec d → ℝ, Continuous χ →
        Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity γ (w i) (ν n)) (freshEnv γ (x i) (w i) ω) χ) atTop
          (𝓝 (∫ᵛ z, χ z ∂•μ (freshEnv γ (x i) (w i) ω))) := by
  have := ivlim_neBot
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨f, hf, hd⟩ := ivuniq_exists_dense hK
  let F (k : Option ℕ) : Vec d → ℝ := k.elim (fun _ ↦ 1) f
  have hF (k : Option ℕ) : Continuous (F k) := by
    cases k with
    | none => exact continuous_const
    | some k => exact hf k
  let X (p : ι × Option ℕ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (ivprop_S (ivmeasC_A M (ivscale_viscosity γ (w p.1) ν) (freshEnv γ (x p.1) (w p.1) ω)
      (F p.2) - ∫ᵛ z, F p.2 z ∂•μ (freshEnv γ (x p.1) (w p.1) ω)))
  have hXm (p : ι × Option ℕ) (ν : {v : ℝ // 0 < v}) : Measurable (X p ν) :=
    (measurable_viscous_error M hμ _ (hF p.2)).comp (measurePreserving_freshEnv M hM hc hrot _ _).measurable
  have hX (p : ι × Option ℕ) : Tendsto (fun ν ↦ ∫⁻ ω, X p ν ω ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    simpa only [ENNReal.rpow_one] using tendsto_window_measure M hM hc hrot hμ (x p.1) (w p.1) (hF p.2) one_pos
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (ι × Option ℕ)
  have hchoose (n : ℕ) : ∃ ν : {v : ℝ // 0 < v}, ν.1 < 1 / ((n : ℝ) + 1) ∧
      ∀ p, enc p ≤ n → ∫⁻ ω, X p ν ω ∂M.P.toMeasure ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    have hfin : {p | enc p ≤ n}.Finite := (Set.finite_Iic n).preimage henc.injOn
    have h1 := (Set.Finite.eventually_all (l := (comap Subtype.val (𝓝[>] (0 : ℝ)) :
      Filter {v : ℝ // 0 < v})) hfin (p := fun p ν ↦ ∫⁻ ω, X p ν ω ∂M.P.toMeasure ≤ (2⁻¹ : ℝ≥0∞) ^ n)).2
      fun p _ ↦ (hX p).eventually_le_const (ENNReal.pow_pos (by simp) n)
    have h2 : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)), ν.1 < 1 / ((n : ℝ) + 1) :=
      tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity)))
    obtain ⟨ν, hν2, hν1⟩ := (h2.and h1).exists
    exact ⟨ν, hν2, hν1⟩
  choose ν hν1 hν2 using hchoose
  refine ⟨ν, tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun n ↦ (ν n).2.le) (fun n ↦ (hν1 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ (ν n).2⟩, ?_⟩
  have hae (p : ι × Option ℕ) : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ X p (ν n) ω) atTop (𝓝 0) := by
    have hsum : ∑' n, ∫⁻ ω, X p (ν (n + enc p)) ω ∂M.P.toMeasure ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ?_ (ENNReal.tsum_le_tsum fun n ↦ ?_)
      · rw [ENNReal.tsum_geometric]; simp
      · exact (hν2 (n + enc p) p (Nat.le_add_left _ _)).trans
          (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right _ _))
    rw [← lintegral_tsum fun n ↦ (hXm p _).aemeasurable] at hsum
    filter_upwards [ae_lt_top (Measurable.tsum fun n ↦ hXm p _) hsum] with ω hω
    exact (tendsto_add_atTop_iff_nat (enc p)).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  filter_upwards [ae_all_iff.2 hae] with ω hω i χ hχ
  have hconv (k : Option ℕ) : Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity γ (w i) (ν n))
      (freshEnv γ (x i) (w i) ω) (F k)) atTop (𝓝 (∫ᵛ z, F k z ∂•μ (freshEnv γ (x i) (w i) ω))) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hω (i, k))
    simp only [Function.comp_def, X, ENNReal.toReal_ofReal (ivprop_S_nonneg _), ENNReal.toReal_zero] at h
    refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (Real.norm_eq_abs _).trans_le
      (ivprop_abs_le_S (ivmeasC_A M (ivscale_viscosity γ (w i) (ν n)) (freshEnv γ (x i) (w i) ω) (F k) -
        ∫ᵛ z, F k z ∂•μ (freshEnv γ (x i) (w i) ω)) a b)) h
  exact tendsto_of_dense M (hμ.1 _) hf hd (hconv none) (fun k ↦ hconv (some k)) hχ

end ScalarMultifractal.One.Pair
