module

public import IntermittentField.Frozen.Defs.gradMatrix
import IntermittentField.Inviscid.Uniqueness.Pairing
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Measurability of the weighted energy integrals of the viscous problem

`ω ↦ ∫_{□_m} f (J_mᵗ J_m)_{ab} dx` is measurable for continuous `f`: the gradient is a continuous
image of the solution, which is strongly measurable in `ω`, and the integral is a Hölder pairing of
two `L²` classes against the bounded weight `f`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem ivuniq_measurable_energyIntegral [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ)
    {f : Vec d → ℝ} (hf : Continuous f) (a b : Fin d) :
    Measurable fun ω : ℤ → ShellField d ↦
      ∫ x in cube 0 m, f x * ((gradMatrix hν m ω x).transpose * gradMatrix hν m ω x) a b := by
  let U := cube (0 : Vec d) m
  have hU := cube_isDomain (0 : Vec d) m
  let μ : Measure (Vec d) := volumeMeasureOn U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic hν m ω hU.2.1
  let w (k : Fin d) (ω : ℤ → ShellField d) := solutionZeroTrace U hU (coeffField ν m ω) (ha ω)
    (Pi.single k 1) 0
  have hw (k) : StronglyMeasurable (w k) := stronglyMeasurable_solutionZeroTrace hν hU
    (fun ω i j ↦ (continuous_coeffField ν m ω).matrix_elem i j) (coeffField_add_swap ν m)
    (fun z _ i j ↦ (measurable_apply_entry z i j).comp (measurable_coeffField ν m)) ha _ 0
  let T (i : Fin d) : ZeroTraceSobolev U →L[ℝ] Lp ℝ 2 μ :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2 μ).comp
      (hilbertVectorL2ToVectorL2 (U := U))).comp ZeroTraceSobolev.gradient
  let ℓ (k i : Fin d) (ω : ℤ → ShellField d) : Lp ℝ 2 μ :=
    (memLp_const ((Pi.single k 1 : Vec d) i)).toLp _ + T i (w k ω)
  have hℓ (k i) : StronglyMeasurable (ℓ k i) :=
    stronglyMeasurable_const.add ((T i).continuous.comp_stronglyMeasurable (hw k))
  have hae (k i ω) : ℓ k i ω =ᵐ[μ] fun x ↦ gradMatrix hν m ω x i k := by
    filter_upwards [Lp.coeFn_add ((memLp_const ((Pi.single k 1 : Vec d) i)).toLp _) (T i (w k ω)),
      MemLp.coeFn_toLp (memLp_const ((Pi.single k 1 : Vec d) i)),
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) i) (hilbertVectorL2ToVectorL2 (U := U)
          (ZeroTraceSobolev.gradient (w k ω)))] with x h1 h2 h3
    have h3' : (T i (w k ω) : Vec d → ℝ) x = _ := h3
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h3']
    rfl
  obtain ⟨C, hC⟩ := hU.2.1.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have hfm : MemLp f ∞ μ := memLp_top_of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hU.1.measurableSet fun x hx ↦ hC x (subset_closure hx))
  have key (ω : ℤ → ShellField d) : ∫ x in cube 0 m,
      f x * ((gradMatrix hν m ω x).transpose * gradMatrix hν m ω x) a b =
      ∑ i, ∫ x, f x * (ℓ a i ω x * ℓ b i ω x) ∂μ := by
    have hbd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C :=
      ae_restrict_of_forall_mem hU.1.measurableSet fun x hx ↦ hC x (subset_closure hx)
    have hi (i : Fin d) : Integrable (fun x ↦ f x * (ℓ a i ω x * ℓ b i ω x)) μ :=
      (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left C hf.aestronglyMeasurable hbd
        ((Lp.memLp (ℓ a i ω)).integrable_mul (Lp.memLp (ℓ b i ω)))
    rw [← integral_finsetSum _ fun i _ ↦ hi i]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (hae a · ω), ae_all_iff.2 (hae b · ω)] with x ha hb
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, ha, hb]
  simp only [key]
  exact Finset.measurable_fun_sum _ fun i _ ↦ ivuniq_measurable_pairing hfm (hℓ a i) (hℓ b i)

end IntermittentField
