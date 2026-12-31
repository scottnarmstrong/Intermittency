module

public import IntermittentField.Inviscid.MeasureProps.Props.Approx
public import IntermittentField.Inviscid.Balance.Flux.Defs
public import IntermittentField.Inviscid.Measure.Interior.Quad
import IntermittentField.Inviscid.MeasureProps.Pos.Basic
import IntermittentField.Inviscid.Measure.Interior.Limit
import IntermittentField.Inviscid.Measure.Assembly.Limit
import IntermittentField.Inviscid.Measure.Interior.Lp
import IntermittentField.Inviscid.Balance.Lp.Ae
import IntermittentField.Inviscid.Balance.Rigid.Unif

/-!
# The interior identity for an arbitrary energy measure, one test function at a time

For `χ ∈ C_c^∞(D)` and every energy measure `μ` (Theorem 3.1(d), (e.A.measure) with `f = χ`), almost
surely `ξ · (∫ χ dμ) ξ = σ₀⁻¹ 𝓘_ξ(χ)` for all `ξ` (`ivpos_ae_fixed`): both sides are `L¹(ℙ)` limits of the
matrices `(ν/σ̄)∫χ JᵗJ`, once along all `ν`, and once pathwise along `ν_n = 2⁻ⁿσ₀` (`ivbal_limit_ae`),
and `L¹` limits are a.e. unique. No existence theorem for the measure is used.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- Test functions `C_c^∞(□_0)`. -/
@[expose] def IvposTest (χ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ cube (0 : Vec d) 0

variable [NeZero d]

/-- The energies `∫ χ dq^{ν_n}_ξ` converge to `σ₀⁻¹ 𝓘_ξ(χ)` when the local energies `∫_D χ ν_n |∇u|²` do. -/
theorem ivpos_q_tendsto (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v})
    (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1)) {ω : ℤ → ShellField d} {χ : Vec d → ℝ}
    {I : Vec d → ℝ} (hE : ∀ ξ, Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 *
      vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 (I ξ))) (ξ : Vec d) :
    Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ivbalNu σ₀ n) ω ξ) atTop (𝓝 (σ₀.1⁻¹ * I ξ)) :=
  (((hσ.comp (ivbal_nu_tendsto σ₀)).inv₀ σ₀.2.ne').mul (hE ξ)).congr fun _ ↦
    (ivmeasC_integral_q M _ ω ξ χ).symm

/-- **Pathwise, one test function**: if the polarized energies of `χ` converge along `ν_n`, the matrices
`ivmeasC_A` converge entrywise to a matrix `B` with `ξ · Bξ = σ₀⁻¹ 𝓘_ξ(χ)`. -/
theorem ivpos_matrix_limit (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v})
    (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1)) {ω : ℤ → ShellField d} {χ : Vec d → ℝ}
    (hχ : Continuous χ) (I : Vec d → ℝ)
    (hE : ∀ ξ, Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 *
      vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 (I ξ))) :
    ∃ B : Mat d, (∀ a b, Tendsto (fun n ↦ ivmeasC_A M (ivbalNu σ₀ n) ω χ a b) atTop (𝓝 (B a b))) ∧
      ∀ ξ, vecDot ξ (matVecMul B ξ) = σ₀.1⁻¹ * I ξ := by
  have hQ := ivpos_q_tendsto M σ₀ hσ hE
  have hA a b : Tendsto (fun n ↦ ivmeasC_A M (ivbalNu σ₀ n) ω χ a b) atTop
      (𝓝 ((σ₀.1⁻¹ * I (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1) -
        σ₀.1⁻¹ * I (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1)) / 4)) :=
    (((hQ _).sub (hQ _)).div_const 4).congr fun n ↦ by
      rw [ivmeasC_A_apply, ivmeasB_polar_sort M _ ω a b hχ]
  exact ⟨_, hA, (ivmeasC_limit (i := id) hχ tendsto_id hQ hA).2⟩

/-- **The interior identity for a fixed `χ ∈ C_c^∞(D)`**: for `γ ≤ γ_A`, every energy measure `μ`, almost
surely, `ξ · (∫ χ dμ) ξ = σ₀⁻¹ 𝓘_ξ(χ)` for every `ξ`. -/
theorem ivpos_ae_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ χ : Vec d → ℝ, IvposTest χ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•μ ω) ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hlim⟩ := ivbal_limit_ae d hd cstar hcstar
  refine ⟨γ₁, h₁, fun γ hγ hle M hM hrot μ hμ s₀ hs σ₀ hσ χ hχ ↦ ?_⟩
  have hσt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) := by rw [hσ]; exact hs 0
  have hc := hχ.1.continuous
  have hL (a b : Fin d) : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal
      |ivmeasC_A M (ivbalNu σ₀ n) ω χ a b - (∫ᵛ x, χ x ∂•μ ω) a b| ∂M.P.toMeasure) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ivprop_conv M hμ hc one_pos).comp (ivbal_nu_tendsto σ₀)) (fun _ ↦ bot_le) fun n ↦ ?_
    refine lintegral_mono fun ω ↦ ?_
    rw [ENNReal.rpow_one]
    exact ENNReal.ofReal_le_ofReal
      (ivprop_abs_le_S (ivmeasC_A M (ivbalNu σ₀ n) ω χ - ∫ᵛ x, χ x ∂•μ ω) a b)
  have hP : ∀ᵐ ω ∂M.P.toMeasure, ∃ B : Mat d, (∀ a b, Tendsto
      (fun n ↦ ivmeasC_A M (ivbalNu σ₀ n) ω χ a b) atTop (𝓝 (B a b))) ∧
      ∀ ξ, vecDot ξ (matVecMul B ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ := by
    filter_upwards [hlim γ hγ hle M hM hrot s₀ hs σ₀ hσ] with ω hω
    exact ivpos_matrix_limit M σ₀ hσt hc _ fun ξ ↦ hω ξ χ hχ.1 hχ.2.1 hχ.2.2
  have hEq (a b : Fin d) : ∀ᵐ ω ∂M.P.toMeasure,
      limUnder atTop (fun n ↦ ivmeasC_A M (ivbalNu σ₀ n) ω χ a b) = (∫ᵛ x, χ x ∂•μ ω) a b := by
    refine ivpos_ae_eq_of_lp (fun n ↦ ?_) ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (ivprop_measurable_Z M hμ hc))) (hP.mono fun ω ⟨B, hB, _⟩ ↦ ?_) (hL a b)
    · exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (ivmex_measurable_A M _ hc))
    · exact (hB a b).limUnder_eq ▸ hB a b
  filter_upwards [hP, ae_all_iff.2 fun a ↦ ae_all_iff.2 (hEq a)] with ω ⟨B, hB, hBξ⟩ hE ξ
  have : ∫ᵛ x, χ x ∂•μ ω = B := by
    ext a b
    exact (hE a b).symm.trans (hB a b).limUnder_eq
  rw [this]
  exact hBξ ξ

end IntermittentField
