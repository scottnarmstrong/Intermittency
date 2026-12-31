module

public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Grad.FluxAdmission
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Continuity of the stationary gradient in viscosity -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem skewFlux_inner_sub_sub
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : ℝ) (G₁ G₂ : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    let D := G₂ ω - G₁ ω
    ⟪shellSkewFlux ν₂ κ G₂ ω - shellSkewFlux ν₁ κ G₁ ω, D⟫_ℝ =
      (ν₂ - ν₁) * ⟪G₂ ω, D⟫_ℝ + ν₁ * ⟪D, D⟫_ℝ := by
  intro D
  have he : shellSkewFlux ν₂ κ G₂ ω - shellSkewFlux ν₁ κ G₁ ω =
      ((ν₂ - ν₁) • G₂ ω + ν₁ • D) + shellSkewOperator κ ω D := by
    change (ν₂ • G₂ ω + shellSkewOperator κ ω (G₂ ω)) -
      (ν₁ • G₁ ω + shellSkewOperator κ ω (G₁ ω)) = _
    dsimp only [D]
    rw [map_sub, sub_smul, smul_sub]
    abel
  rw [he, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_shellSkewOperator_self_eq_zero hκ, add_zero]

/-- At fixed skew part, the flux difference paired with the correction difference
is integrable and has zero mean. -/
theorem stationary_same_orientation_flux_test (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) (ν₁ ν₂ : {v : ℝ // 0 < v}) :
    let F₁ := stationaryCorrection hP hκ ν₁ e
    let F₂ := stationaryCorrection hP hκ ν₂ e
    let G₁ (ω : ShellSequence d) := HilbertVec.ofVec e + F₁ ω
    let G₂ (ω : ShellSequence d) := HilbertVec.ofVec e + F₂ ω
    let f (ω : ShellSequence d) :=
      ⟪shellSkewFlux ν₂.1 κ G₂ ω - shellSkewFlux ν₁.1 κ G₁ ω, (F₂ - F₁) ω⟫_ℝ
    Integrable f P.toMeasure ∧ (∫ ω, f ω ∂P.toMeasure) = 0 := by
  intro F₁ F₂ G₁ G₂ f
  let V := F₂ - F₁
  have h₁ := stationaryCorrection_spec hP hκ ν₁ e
  have h₂ := stationaryCorrection_spec hP hκ ν₂ e
  have hv : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ :=
    Submodule.sub_mem _ h₂.1 h₁.1
  have he : f =ᵐ[P.toMeasure] fun ω =>
      (ν₂.1 - ν₁.1) * ⟪G₂ ω, V ω⟫_ℝ + ν₁.1 * ⟪V ω, V ω⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub F₂ F₁] with ω hω
    have hD : V ω = G₂ ω - G₁ ω := by
      change V ω = (HilbertVec.ofVec e + F₂ ω) - (HilbertVec.ofVec e + F₁ ω)
      rw [hω, add_sub_add_left_eq_sub, Pi.sub_apply]
    change ⟪shellSkewFlux ν₂.1 κ G₂ ω - shellSkewFlux ν₁.1 κ G₁ ω, V ω⟫_ℝ = _
    rw [hD]
    exact skewFlux_inner_sub_sub hκ ν₁.1 ν₂.1 G₁ G₂ ω
  have hG₂ : MemLp G₂ 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F₂)
  have hi : Integrable (fun ω => ⟪G₂ ω, V ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG₂ (Lp.memLp V))
  have hi' := L2.integrable_inner (𝕜 := ℝ) V V
  have hf := ((hi.const_mul (ν₂.1 - ν₁.1)).add (hi'.const_mul ν₁.1)).congr he.symm
  exact ⟨hf, (shell_stationary_gradient_flux_difference_admitted hP hκ hκ ν₂.1 ν₁.1
    e e F₂ F₁ h₂ h₁ V hv).2 hf⟩

/-- At fixed skew part the sharp two-viscosity estimate holds in sample L². -/
theorem stationaryFullGradient_viscosity_bound (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) (ν₁ ν₂ : {v : ℝ // 0 < v}) :
    let G₁ := stationaryFullGradient P e (stationaryCorrection hP hκ ν₁ e)
    let G₂ := stationaryFullGradient P e (stationaryCorrection hP hκ ν₂ e)
    ν₁.1 * ‖G₂ - G₁‖ ≤ |ν₂.1 - ν₁.1| * ‖G₂‖ := by
  intro G₁ G₂
  let F₁ := stationaryCorrection hP hκ ν₁ e
  let F₂ := stationaryCorrection hP hκ ν₂ e
  let V := G₂ - G₁
  let g₁ (ω : ShellSequence d) := HilbertVec.ofVec e + F₁ ω
  let g₂ (ω : ShellSequence d) := HilbertVec.ofVec e + F₂ ω
  let f (ω : ShellSequence d) :=
    ⟪shellSkewFlux ν₂.1 κ g₂ ω - shellSkewFlux ν₁.1 κ g₁ ω, (F₂ - F₁) ω⟫_ℝ
  have hz : (∫ ω, f ω ∂P.toMeasure) = 0 :=
    (stationary_same_orientation_flux_test hP hκ e ν₁ ν₂).2
  have he : f =ᵐ[P.toMeasure] fun ω =>
      (ν₂.1 - ν₁.1) * ⟪G₂ ω, V ω⟫_ℝ + ν₁.1 * ⟪V ω, V ω⟫_ℝ := by
    filter_upwards [ae_stationaryFullGradient_apply e F₁, ae_stationaryFullGradient_apply e F₂,
      Lp.coeFn_sub G₂ G₁, Lp.coeFn_sub F₂ F₁] with ω h₁ h₂ hv hdiff
    have hD : V ω = g₂ ω - g₁ ω := hv.trans (congrArg₂ Sub.sub h₂ h₁)
    have hV : (F₂ - F₁) ω = V ω := by
      rw [hD, hdiff]
      change _ = (HilbertVec.ofVec e + F₂ ω) - (HilbertVec.ofVec e + F₁ ω)
      rw [add_sub_add_left_eq_sub, Pi.sub_apply]
    change ⟪shellSkewFlux ν₂.1 κ g₂ ω - shellSkewFlux ν₁.1 κ g₁ ω, (F₂ - F₁) ω⟫_ℝ = _
    rw [hV, h₂, hD]
    exact skewFlux_inner_sub_sub hκ ν₁.1 ν₂.1 g₁ g₂ ω
  rw [integral_congr_ae he, integral_add
    ((L2.integrable_inner (𝕜 := ℝ) G₂ V).const_mul (ν₂.1 - ν₁.1))
    ((L2.integrable_inner (𝕜 := ℝ) V V).const_mul ν₁.1), integral_const_mul,
    integral_const_mul, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hz
  change ν₁.1 * ‖V‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg V) with hv | hv
  · rw [← hv, mul_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ hv
    calc
      ν₁.1 * ‖V‖ * ‖V‖ = -((ν₂.1 - ν₁.1) * ⟪G₂, V⟫_ℝ) := by
        rw [mul_assoc, ← pow_two]
        linarith only [hz]
      _ ≤ |ν₂.1 - ν₁.1| * |⟪G₂, V⟫_ℝ| := by
        rw [← abs_mul]
        exact neg_le_abs _
      _ ≤ |ν₂.1 - ν₁.1| * ‖G₂‖ * ‖V‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm G₂ V) (abs_nonneg _)

/-- Continuity uses the estimate with the second viscosity fixed at the point of
continuity, so the L² norm on its right is a fixed finite number. -/
theorem stationaryFullGradient_viscosity_continuous (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) :
    Continuous (fun ν : {v : ℝ // 0 < v} =>
      stationaryFullGradient P e (stationaryCorrection hP hκ ν e)) := by
  let G (ν : {v : ℝ // 0 < v}) := stationaryFullGradient P e (stationaryCorrection hP hκ ν e)
  change Continuous G
  rw [continuous_iff_continuousAt]
  intro ν
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hcoe : Continuous (Subtype.val : {v : ℝ // 0 < v} → ℝ) := continuous_subtype_val
  have hb : Tendsto (fun x : {v : ℝ // 0 < v} => |ν.1 - x.1| * ‖G ν‖ / x.1) (𝓝 ν) (𝓝 0) := by
    have hc : ContinuousAt (fun x : {v : ℝ // 0 < v} => |ν.1 - x.1| * ‖G ν‖ / x.1) ν :=
      (((continuous_const.sub hcoe).abs.mul continuous_const).continuousAt
        (x := ν)).div hcoe.continuousAt ν.2.ne'
    simpa only [sub_self, abs_zero, zero_mul, zero_div] using hc.tendsto
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hb
  have h := stationaryFullGradient_viscosity_bound hP hκ e x ν
  rw [le_div_iff₀ x.2, mul_comm, norm_sub_rev]
  exact h

end SpontaneousStochasticity.Diffstat
