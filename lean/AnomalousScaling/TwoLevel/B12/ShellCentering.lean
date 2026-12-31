module

public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
public import Algsuperdiff.Section3.Model
import Algsuperdiff.Section3.Provider.Corrector.ShellSumLayerFlip
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional centering of a shell pairing

The dipole pairings at AZ 09:496–504 have mean zero when the forcing vector
is fixed. If the forcing vector depends measurably on independent shells,
the pairing is centred conditionally on that information. The shell
negation symmetry in Assumption 1.1(iv) gives this by oddness of the pairing.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem measurable_shell_pairing_integral
    {α : Type*} [MeasurableSpace α] {U : Set (Vec d)}
    {g : Vec d → Vec d} (hg : Measurable g) {F : α × Vec d → Vec d} (hF : Measurable F) :
    Measurable fun p : α × ShellField d ↦ ∫ x in U, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x))) := by
  have he (i j : Fin d) : Measurable fun p : (α × ShellField d) × Vec d ↦ p.1.2 p.2 i j := by
    have heval : Measurable fun p : Vec d × ShellField d ↦ p.2 p.1 i j :=
      measurable_uncurry_of_continuous_of_measurable
        (fun J : ShellField d ↦
          (continuous_apply j).comp ((continuous_apply i).comp J.contDiff_two.continuous))
        (fun x ↦ ShellField.measurable_eval_entry x i j)
    exact heval.comp (measurable_snd.prodMk measurable_fst.snd)
  have hf : Measurable fun p : (α × ShellField d) × Vec d ↦ F (p.1.1, p.2) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have hh : Measurable fun p : (α × ShellField d) × Vec d ↦
      vecDot (g p.2) (matVecMul (p.1.2 p.2) (F (p.1.1, p.2))) := by
    refine Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).comp
      (hg.comp measurable_snd)).mul ?_
    exact Finset.measurable_fun_sum _ fun j _ ↦
      (he i j).mul
        ((measurable_pi_apply j).comp hf)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable

/-- Pairing with a fixed almost-everywhere measurable test field preserves joint measurability. -/
theorem measurable_twoLevel_shell_pairing
    {α : Type*} [MeasurableSpace α] {U : Set (Vec d)}
    {g : Vec d → Vec d} (hg : AEStronglyMeasurable g (volume.restrict U))
    {F : α × Vec d → Vec d} (hF : Measurable F) :
    Measurable fun p : α × ShellField d ↦ ∫ x in U, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x))) := by
  let g' := hg.mk g
  have he (p : α × ShellField d) :
      ∫ x in U, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x))) =
        ∫ x in U, vecDot (g' x) (matVecMul (p.2 x) (F (p.1, x))) :=
    integral_congr_ae (hg.ae_eq_mk.mono fun _ hx ↦ congrArg (vecDot · _) hx)
  simp_rw [he]
  exact measurable_shell_pairing_integral hg.stronglyMeasurable_mk.measurable hF

/-- Shell sign symmetry cancels the expectation of an odd observable. -/
theorem integral_of_odd_shell_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ABKModel d) (k : ℤ) {f : ShellField d → E} (hf : StronglyMeasurable f) (hodd : ∀ j, f (ShellField.negate j) = -f j) :
    ∫ ω : ℤ → ShellField d, f (ω k) ∂M.P.toMeasure = 0 := by
  let μ := (ShellField.shellMarginalLaw M.P k).toMeasure
  have hmap : ∫ ω : ℤ → ShellField d, f (ω k) ∂M.P.toMeasure = ∫ j, f j ∂μ :=
    (integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable).symm
  have hneg : ∫ j, f j ∂μ = ∫ j, f (ShellField.negate j) ∂μ := by
    rw [← integral_map ShellField.measurable_negate.aemeasurable hf.aestronglyMeasurable,
      Algsuperdiff.Section3.Provider.Corrector.map_negate_shellMarginalLaw]
  simp only [hodd, integral_neg] at hneg
  rw [hmap]
  have hzero : (2 : ℝ) • (∫ j, f j ∂μ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.1 hzero).resolve_left two_ne_zero

/-- A spatial pairing against a shell has zero mean given independent data in its forcing vector. -/
theorem condCentred_twoLevel_shell_pairing (M : ABKModel d) (k : ℤ)
    (G : MeasurableSpace (ℤ → ShellField d)) (hG : G ≤ MeasurableSpace.pi)
    (hind : Indep (_mΩ := MeasurableSpace.pi) G
      (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance) (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P))
    {U : Set (Vec d)} {g : Vec d → Vec d} (hg : Measurable g)
    {F : (ℤ → ShellField d) × Vec d → Vec d} (hF : Measurable[G.prod inferInstance] F) :
    CondCentred (mΩ := MeasurableSpace.pi)
      (fun ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) G
        (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  let Φ (p : (ℤ → ShellField d) × ShellField d) :=
    ∫ x in U, vecDot (g x) (matVecMul (p.2 x) (F (p.1, x)))
  have hΦ : Measurable[G.prod inferInstance] Φ := measurable_shell_pairing_integral hg hF
  refine condCentred_comp_of_indep hG (measurable_pi_apply k) hind hΦ.stronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω₀ ↦ integral_of_odd_shell_eq_zero M k
    (hΦ.comp measurable_prodMk_left).stronglyMeasurable ?_
  intro j
  change (∫ x in U, vecDot (g x) (matVecMul ((ShellField.negate j) x) (F (ω₀, x)))) =
    -(∫ x in U, vecDot (g x) (matVecMul (j x) (F (ω₀, x))))
  simp only [ShellField.negate_apply, neg_matVecMul, ← neg_one_smul ℝ (matVecMul _ _),
    vecDot_smul_right, neg_one_mul, integral_neg]

end AnomalousScaling.TwoLevel
