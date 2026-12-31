module

public import ScalarMultifractal.One.Blocks.Restrict
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Inviscid.MeasureExists.Static
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.Average
import ScalarMultifractal.One.Blocks.Mean
import ScalarMultifractal.One.Blocks.Moment

/-! # Fresh copies of the restricted measure (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:48-52`. If `S` carries half of the mean trace mass on `A_*`, then the
average of `J` independent copies of `M^S(D)` is at least `β Id` outside an event of probability
`δ`. The numbers `β` and `J` depend on `d`, `c_*` and `δ` only. Since `M^S` lives on `A_*`, the mass
`M^S(D)` is written as the mass of the whole space. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- `|M^S(D)_{ab}| ≤ τ(D)`. -/
private theorem abs_dimRestrict_le {S : Set (EReal × EReal)} {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hS : MeasurableSet S) (a b : Fin d) :
    ENNReal.ofReal |dimRestrict S A hA Set.univ a b| ≤ ENNReal.ofReal |Matrix.trace (A Set.univ)| := by
  have h := posSemidef_dimRestrict hA hS Set.univ .univ
  refine (ENNReal.ofReal_le_ofReal (ivmex_abs_le_trace h a b)).trans ?_
  rw [← traceMeasure_apply (posSemidef_dimRestrict hA hS) .univ, traceMeasure_dimRestrict hA hS]
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [traceMeasure_apply hA .univ]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **The average of fresh copies** (Step 2a): `ℙ[J⁻¹ ∑_i M_i(D) ⋡ β Id] ≤ δ`. -/
theorem exists_average_dimRestrict (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ β γ₀ : ℝ, 0 < β ∧ 0 < γ₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, 0 < J ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∀ T : Fin J → (ℤ → ShellField d) → (ℤ → ShellField d),
      (∀ i, MeasurePreserving (T i) M.P.toMeasure M.P.toMeasure) →
      iIndepFun (fun i ω ↦ dimRestrict S (μ (T i ω)) (hμ _) Set.univ) M.P.toMeasure →
      M.P.toMeasure {ω | ¬ ∀ ξ : Vec d, β * vecNormSq ξ ≤ vecDot ξ (matVecMul
        ((J : ℝ)⁻¹ • ∑ i, dimRestrict S (μ (T i ω)) (hμ _) Set.univ) ξ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨β, γ₁, hβ, hγ₁, H₁⟩ := exists_mean_dimRestrict d hd cstar hcstar
  obtain ⟨C, γ₂, hC, hγ₂, H₂⟩ := exists_lintegral_trace_sq_le d hd cstar hcstar
  refine ⟨β, min γ₁ γ₂, hβ, lt_min hγ₁ hγ₂, fun δ hδ ↦ ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (d * (d * C.toReal) / (δ * β ^ 2))
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  refine ⟨J, by exact_mod_cast hJ0, fun γ hγ hle M hM hrot μ hE hμ S hS half T hT hind ↦ ?_⟩
  let Y (ω : ℤ → ShellField d) : Mat d := dimRestrict S (μ ω) (hμ ω) Set.univ
  have hYm (a b : Fin d) : Measurable fun ω ↦ Y ω a b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_dimRestrict hμ hE.2.1 hS .univ))
  have hY2 (a b : Fin d) : ∫⁻ ω, ‖Y ω a b‖ₑ ^ 2 ∂M.P.toMeasure ≤ C :=
    (lintegral_mono fun ω ↦ by
      rw [Real.enorm_eq_ofReal_abs]
      exact pow_le_pow_left₀ zero_le (abs_dimRestrict_le (hμ ω) hS a b) 2).trans
    (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hE)
  have hYL (a b : Fin d) : MemLp (fun ω ↦ Y ω a b) 2 M.P.toMeasure := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) ?_).2 ?_
    · exact (hYm a b).aestronglyMeasurable
    simpa using (hY2 a b).trans_lt hC.lt_top
  have hYs (a b : Fin d) : ∫ ω, Y ω a b ^ 2 ∂M.P.toMeasure ≤ C.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((hYm a b).pow_const 2).aestronglyMeasurable]
    refine ENNReal.toReal_mono hC ((lintegral_congr fun ω ↦ ?_).trans_le (hY2 a b))
    rw [← Real.enorm_of_nonneg (sq_nonneg (Y ω a b)), enorm_pow]
  obtain ⟨c, hc, hmean⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hE hμ S hS half
    fun a b ↦ (hYL a b).integrable one_le_two
  refine (average_not_ge_le (X := fun i ω ↦ Y (T i ω)) (C₂ := d * (d * C.toReal))
    (by exact_mod_cast hJ0) hβ hc (fun i a b ↦ (hYL a b).comp_measurePreserving (hT i)) hind
    (fun i a b ↦ ?_) fun i ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · refine Eq.trans ?_ (hmean a b)
    rw [← (hT i).map_eq, integral_map (hT i).measurable.aemeasurable
      (hYm a b).aestronglyMeasurable, (hT i).map_eq]
  · have h (a b : Fin d) : ∫ ω, Y (T i ω) a b ^ 2 ∂M.P.toMeasure ≤ C.toReal := by
      refine Eq.trans_le ?_ (hYs a b)
      rw [← (hT i).map_eq, integral_map (hT i).measurable.aemeasurable
        ((hYm a b).pow_const 2).aestronglyMeasurable, (hT i).map_eq]
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h a b).trans_eq ?_
    simp
  · rw [div_lt_iff₀ (by positivity)] at hJ
    rw [div_le_iff₀ (by positivity)]
    linarith only [hJ]

end ScalarMultifractal.One.Blocks
