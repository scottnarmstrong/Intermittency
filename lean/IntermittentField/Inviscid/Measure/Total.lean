module

public import IntermittentField.Inviscid.Balance.Flux.Defs
public import IntermittentField.Inviscid.Measure.Slab
public import IntermittentField.Inviscid.PreA.Parameters
import IntermittentField.Inviscid.PreA.Affine

/-!
# The energy measures `Mg^ν` at positive viscosity and their trace (§7.5, 07:248-250)

`Mg^ν = (ν/σ̄_0(ν)) (J^ν_0)ᵗ J^ν_0 dx` on `D̄`, `τ^ν = tr Mg^ν`: `τ^ν(E) = ∫⁻_{E ∩ D} (ν/σ̄_0(ν)) Σ_a |∇u^ν_0[e_a]|² dx`
(`ivmeasA_tau`), with total mass `τ^ν(D̄) ≤ d R_ν²` (Lemma 7.1(i), `ivmeasA_tau_le`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

section

variable {d : ℕ} [NeZero d]

/-- The density `(ν/σ̄_0(ν)) tr (JᵗJ)` of the trace `τ^ν` with respect to Lebesgue measure on `D`. -/
@[expose] noncomputable def ivmeasA_dens (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y : Vec d) : ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
    vecNormSq (ivbalGrad ν ω (Pi.single a 1) y))

/-- The trace `τ^ν = tr Mg^ν` as a measure of Borel sets (carried by `D`). -/
@[expose] noncomputable def ivmeasA_tau (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (E : Set (Vec d)) : ℝ≥0∞ :=
  ∫⁻ y in E ∩ cube (0 : Vec d) 0, ivmeasA_dens M ν ω y

omit [NeZero d] in
/-- `D = □_0` is the open sup-ball of radius `1/2`. -/
theorem ivmeasA_cube_zero : cube (0 : Vec d) 0 = Metric.ball (0 : Vec d) (1 / 2) := by
  ext y
  simp [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_zero_right]

/-- The gradient representative is a.e. strongly measurable on `D`. -/
theorem ivmeasA_aestronglyMeasurable_grad (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    AEStronglyMeasurable (ivbalGrad ν ω ξ) (volume.restrict (cube (0 : Vec d) 0)) := by
  unfold ivbalGrad solutionGrad
  exact (Lp.aestronglyMeasurable _).const_add ξ

/-- The density of `τ^ν` is a.e. measurable on `D`. -/
theorem ivmeasA_aemeasurable_dens (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    AEMeasurable (ivmeasA_dens M ν ω) (volume.restrict (Metric.ball (0 : Vec d) (1 / 2))) := by
  rw [← ivmeasA_cube_zero]
  unfold ivmeasA_dens
  refine Finset.aemeasurable_fun_sum _ fun a _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable ?_
  refine AEMeasurable.const_mul ?_ _
  unfold vecNormSq vecDot
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦
    (((continuous_apply i).comp_aestronglyMeasurable (ivmeasA_aestronglyMeasurable_grad ν ω _)).mul
      ((continuous_apply i).comp_aestronglyMeasurable (ivmeasA_aestronglyMeasurable_grad ν ω _))).aemeasurable

end

section

variable {d : ℕ} [NeZero d]

/-- `τ^ν(E) ≤ τ^ν(D̄) ≤ d R_ν²` (07:249, Lemma 7.1(i)). -/
theorem ivmeasA_tau_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (E : Set (Vec d)) :
    ivmeasA_tau M ν ω E ≤ ENNReal.ofReal (d * ivpre_R M ν ω ^ 2) := by
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ _).2
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσdef
  have hA (a : Fin d) : IntegrableOn (fun y ↦ ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y))
      (cube (0 : Vec d) 0) ∧ ∫ y in cube (0 : Vec d) 0, ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)
        ≤ ivpre_R M ν ω ^ 2 := by
    obtain ⟨hi, hle⟩ := ivpre_energy M ν ω (Pi.single a 1)
    have h1 : vecNormSq (Pi.single a (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    rw [h1, mul_one] at hle
    refine ⟨hi.const_mul (ν.1 / σ), ?_⟩
    rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hσ]
    exact hle.trans_eq (by ring)
  unfold ivmeasA_tau ivmeasA_dens
  calc ∫⁻ y in E ∩ cube (0 : Vec d) 0, ∑ a, ENNReal.ofReal (ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y))
      ≤ ∫⁻ y in cube (0 : Vec d) 0, ∑ a, ENNReal.ofReal (ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) :=
        lintegral_mono_set Set.inter_subset_right
    _ = ∑ a, ∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (ν.1 / σ * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y)) :=
        lintegral_finsetSum' _ fun a _ ↦ (hA a).1.aemeasurable.ennreal_ofReal
    _ ≤ ∑ _a : Fin d, ENNReal.ofReal (ivpre_R M ν ω ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hA a).1 (ae_of_all _ fun y ↦
          mul_nonneg (div_nonneg ν.2.le hσ.le) (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hA a).2
    _ = ENNReal.ofReal (d * ivpre_R M ν ω ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end

end IntermittentField
