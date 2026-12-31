module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Model.Meas.Pullback
import all AZCondensed.Model.Meas.Pullback -- for the localShellSigma equation
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Obs.Measurable

/-! Local measurability of the cell and increment observations. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology Matrix.Norms.Elementwise

namespace AZCondensed.Model

private theorem localShellSigma_observation_eq {d : ℕ} (M : ABKModel d) (z : Vec d) (m : ℤ) :
    localShellSigma M m (cube z m) =
      (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0} := rfl

private theorem stronglyMeasurable_local_observationCorrection {d : ℕ} (M : ABKModel d)
    (z : Vec d) (m : ℤ) (ξ : Vec d) :
    haveI := neZero_of_model M
    @StronglyMeasurable _ _ _ (localShellSigma M m (cube z m)) (fun ω : ℤ → ShellField d ↦
      solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0) := by
  let := neZero_of_model M
  let : MeasurableSpace (ℤ → ShellField d) := localShellSigma M m (cube z m)
  have hc (ω : ℤ → ShellField d) := ((shell_series_ae M).2 ω m).1
  refine stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos _ _ hc
    (fun ω ↦ ((shell_series_ae M).2 ω m).2) ?_ _ _ measurable_const
  intro x hx
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hcont (ω : ℤ → ShellField d) : Continuous (fun t ↦ coeffField M.nu m ω t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hc ω))
  refine measurable_of_tendsto_metrizable
    (f := fun k ω ↦ coeffField M.nu m ω (s k) i j) (fun k ↦ ?_)
    (tendsto_pi_nhds.2 fun ω ↦ (hcont ω).continuousAt.tendsto.comp hlim)
  have hm := measurable_localCoefficient_eval_restrict M z m m false (s k) (hs k)
  have he := (hm.eval (a := i)).eval (a := j)
  simpa only [localCoefficient, Bool.false_eq_true, ite_false, sub_zero] using he

/-- Lemma 3.5 (measurable vectors). The cell observation vector is measurable in the local shells
through scale `m`. The increment observation vector is jointly measurable in those shells and the
offset. The local sigma algebra includes ambient null sets as in Lemma 3.4. -/
theorem observationVectors_measurable {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) :
    let s := localShellSigma M m (cube z m)
    Measurable[s] (observationVector M n e' none z m y) ∧
    ∀ (_he : Book.Ch02.vecNorm e' = 1) (r : ℝ)
      (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)),
      Measurable[s.prod inferInstance]
        (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
          observationVector M n e' (some ⟨(r, t.2.val), hr, hr', t.2.property⟩) z m y t.1) := by
  rw [localShellSigma_observation_eq]
  refine observationVectors_measurable_of_inputs M ?_ n m z y e' hm hz hy hyz
  intro z' m'
  dsimp only
  intro ξ
  have hc := stronglyMeasurable_local_observationCorrection M z' m' ξ
  rwa [localShellSigma_observation_eq] at hc

end AZCondensed.Model
