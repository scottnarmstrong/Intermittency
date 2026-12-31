module

public import SpontaneousStochasticity.Composite.NeutralGradients
import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Section3.Provider.Stream.ShellSecondMoment
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.Holder

/-! # Cancellation of the lower shells against the neutral pair -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory ProbabilityTheory Grad Blocks CoarseObservables
open Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal

private theorem reinsertion_lower_entry_mean {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ) (x : Vec d) (i j : Fin d) :
    let k := fun ω => finiteShellIncrement ω m (m + h₀) x i j
    Integrable k P.toMeasure ∧ (∫ ω, k ω ∂P.toMeasure) = 0 := by
  intro k
  let M := cutoffABKModel P hP ν
  let f (n : ℤ) (ω : ShellSequence d) := (ω n) x i j
  have hf (n : ℤ) : Integrable (f n) P.toMeasure :=
    (memLp_two_shell_entry M n x i j).integrable (by norm_num)
  have he : k = fun ω => ∑ n ∈ Finset.Ioc m (m + h₀), f n ω := by
    funext ω
    exact finiteShellIncrement_apply_entry ω m (m + h₀) x i j
  rw [he]
  refine ⟨integrable_finsetSum _ (fun n _ => hf n), ?_⟩
  rw [integral_finsetSum _ (fun n _ => hf n)]
  exact Finset.sum_eq_zero fun n _ => integral_shell_entry_at_point_eq_zero M n x i j

private theorem reinsertion_neutral_coordinate_memLp {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F : ShellGradientL2 P) (i : Fin d) :
    MemLp (fun ω => (HilbertVec.ofVec e + F ω).toVec i) 2 P.toMeasure := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  exact L.comp_memLp' ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F))

/-- The neutral stationary pair can be chosen jointly independent of
the lower increment. Pairing that increment with both neutral gradients
gives an integrable mean-zero term, as in sections/05-contraction.tex:358. -/
theorem reinsertion_neutral_cancellation {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    let κ := fun (ω : ShellSequence d) (x : Vec d) =>
      retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
    let a := fun ω => ν.1 • (1 : Mat d) + κ ω 0
    ∃ F Ft : ShellGradientL2 P,
      IsShellStationaryGradient P a e F ∧
      IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft ∧
      let g (ω : ShellSequence d) := (HilbertVec.ofVec e + F ω).toVec
      let v (ω : ShellSequence d) := (HilbertVec.ofVec e + Ft ω).toVec
      let f (ω : ShellSequence d) := vecDot (matVecMul (finiteShellIncrement ω m (m + h₀) 0)
        (g ω)) (v ω)
      Integrable f P.toMeasure ∧ (∫ ω, f ω ∂P.toMeasure) = 0 := by
  intro κ a
  obtain ⟨_, _, F, Ft, hF, hFt, _, _, hind⟩ :=
    Composite.composite_neutralBlock_stationary_gradients hP m h h₀ hh₀ hh ν e
  refine ⟨F, Ft, hF, hFt, ?_⟩
  intro g v f
  let k (i j : Fin d) (ω : ShellSequence d) := finiteShellIncrement ω m (m + h₀) 0 i j
  let b (i j : Fin d) (ω : ShellSequence d) := g ω j * v ω i
  have hb (i j : Fin d) : Integrable (b i j) P.toMeasure :=
    memLp_one_iff_integrable.mp ((reinsertion_neutral_coordinate_memLp e F j).fun_mul
      (r := 1) (reinsertion_neutral_coordinate_memLp e Ft i))
  have hind' (i j : Fin d) : IndepFun (b i j) (k i j) P.toMeasure := by
    let L := HilbertVec.continuousLinearEquivVec d
    let B (z : (Vec d → Mat d) × HilbertVec d × HilbertVec d) := L z.2.1 j * L z.2.2 i
    have hB : @Measurable _ _ (@Prod.instMeasurableSpace _ _ MeasurableSpace.pi _) _ B :=
      (((continuous_apply j).comp L.continuous).measurable.comp measurable_snd.fst).mul
        (((continuous_apply i).comp L.continuous).measurable.comp measurable_snd.snd)
    let K (f : Vec d → Mat d) := f 0 i j
    have hK : @Measurable _ _ MeasurableSpace.pi _ K :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply 0))
    exact hind.comp hB hK
  have hki (i j : Fin d) := reinsertion_lower_entry_mean hP ν m h₀ 0 i j
  have hprod (i j : Fin d) : Integrable (fun ω => b i j ω * k i j ω) P.toMeasure :=
    (hind' i j).integrable_mul (hb i j) (hki i j).1
  have he : f = fun ω => ∑ i : Fin d, ∑ j : Fin d, b i j ω * k i j ω := by
    funext ω
    simp only [f, vecDot, matVecMul, k, b, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j)), ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hprod i j)]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [(hind' i j).integral_fun_mul_eq_mul_integral (hb i j).aestronglyMeasurable
    (hki i j).1.aestronglyMeasurable, (hki i j).2, mul_zero]

end SpontaneousStochasticity.Reinsert
