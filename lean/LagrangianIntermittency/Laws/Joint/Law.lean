module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagExpect
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.PathMoments.LowerCell.Theta
import LagrangianIntermittency.Paths.Measurable.Kernel

/-!
# The joint law of the shells, the starting point and the path (§3.7, `01-statements.tex:360`)

`lljoint_law` is the law of `(ω, X)`: the shells with the law of the model, the starting point
uniform in `□_{m−2}` and independent of them, and, given both, the path with the law `𝖯^{X_0}_ω`.
It is a probability measure, and `lagExpect` is the lower integral against it.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal

namespace LagrangianIntermittency.Laws

variable {d : ℕ}

/-- The joint law `ℙ` of `01-statements.tex:360` on pairs (shells, path): the shells with the law of
`M`, the starting point uniform in `□_{m−2}`, and the path with the law `𝖯^{X_0}_ω`. -/
@[expose] noncomputable def lljoint_law (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    Measure ((ℤ → ShellField d) × ContinuousPath (Vec d)) :=
  M.P.toMeasure.bind fun ω ↦
    ((((volume (cube (0 : Vec d) (m - 2)))⁻¹ • volume.restrict (cube (0 : Vec d) (m - 2))).bind
      fun x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure).map (Prod.mk ω))

/-- Measurability in `a` of the law of `(a, w)`, `x ∼ ν`, `w ∼ η a x`. -/
private theorem lljoint_measurable_map_bind {A V W : Type*} [MeasurableSpace A]
    [MeasurableSpace V] [MeasurableSpace W] (ν : Measure V) [IsProbabilityMeasure ν]
    {η : A → V → Measure W} (hη : Measurable fun p : A × V ↦ η p.1 p.2)
    (hP : ∀ a x, IsProbabilityMeasure (η a x)) :
    Measurable fun a ↦ (ν.bind (η a)).map (Prod.mk a) := by
  let κ : Kernel (A × V) W := ⟨fun p ↦ η p.1 p.2, hη⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ hP p.1 p.2⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : ∀ a, (ν.bind (η a)).map (Prod.mk a) s =
      ∫⁻ x, κ (a, x) (Prod.mk a ⁻¹' s) ∂ν := fun a ↦ by
    rw [Measure.map_apply measurable_prodMk_left hs]
    exact Measure.bind_apply (measurable_prodMk_left hs)
      (hη.comp measurable_prodMk_left).aemeasurable
  simp_rw [heq]
  refine Measurable.lintegral_prod_right' (f := fun p : A × V ↦ κ p (Prod.mk p.1 ⁻¹' s)) ?_
  exact Kernel.measurable_kernel_prodMk_left (κ := κ)
    (t := {q : (A × V) × W | (q.1.1, q.2) ∈ s}) ((measurable_fst.fst.prodMk measurable_snd) hs)

/-- The law of `X` given the shells and the start depends measurably on the start, and the
conditional law of `(ω, X)` given the shells depends measurably on the shells. -/
private theorem lljoint_measurable_aux (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    (∀ ω, Measurable fun x : Vec d ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) ∧
    Measurable fun ω ↦
      ((((volume (cube (0 : Vec d) (m - 2)))⁻¹ • volume.restrict (cube (0 : Vec d) (m - 2))).bind
        fun x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure).map (Prod.mk ω)) := by
  have hpair := Paths.measurable_cutoffDiffusion M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
  have : IsProbabilityMeasure ((volume (cube (0 : Vec d) (m - 2)))⁻¹ •
      volume.restrict (cube (0 : Vec d) (m - 2))) :=
    PathMoments.ljlowA_isProbabilityMeasure_cube 0 (m - 2)
  exact ⟨fun ω ↦ Measurable.of_uncurry_left
      (f := fun ω x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) hpair,
    lljoint_measurable_map_bind _
      (η := fun ω x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) hpair
      fun ω x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2⟩

/-- The joint law is a probability measure. -/
theorem lljoint_isProbabilityMeasure (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    IsProbabilityMeasure (lljoint_law M hd hγ m) := by
  obtain ⟨hx, hω⟩ := lljoint_measurable_aux M hM hc hd hγ m
  have : IsProbabilityMeasure _ := PathMoments.ljlowA_isProbabilityMeasure_cube (d := d) 0 (m - 2)
  refine isProbabilityMeasure_bind hω.aemeasurable (ae_of_all _ fun ω ↦ ?_)
  have := isProbabilityMeasure_bind (m := (volume (cube (0 : Vec d) (m - 2)))⁻¹ •
    volume.restrict (cube (0 : Vec d) (m - 2))) (hx ω).aemeasurable
    (ae_of_all _ fun x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2)
  infer_instance

/-- `lagExpect` is the lower integral against the joint law. -/
theorem lljoint_lagExpect_eq (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {G : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    lagExpect M hd hγ m G = ∫⁻ p, G p.1 p.2 ∂(lljoint_law M hd hγ m) := by
  obtain ⟨hx, hω⟩ := lljoint_measurable_aux M hM hc hd hγ m
  have hG' : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦ G p.1 p.2 := hG
  rw [lljoint_law, Measure.lintegral_bind hω.aemeasurable hG'.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hGω : Measurable fun w ↦ G ω w := hG'.comp measurable_prodMk_left
  rw [lintegral_map hG' measurable_prodMk_left,
    Measure.lintegral_bind (hx ω).aemeasurable hGω.aemeasurable, lintegral_smul_measure]
  rfl

/-- `lagExpect` is monotone under inequalities holding almost surely for the joint law (no
measurability of the functionals is needed). -/
theorem lljoint_lagExpect_le_of_ae (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : ∀ᵐ p ∂(lljoint_law M hd hγ m), G p.1 p.2 ≤ H p.1 p.2) :
    lagExpect M hd hγ m G ≤ lagExpect M hd hγ m H := by
  obtain ⟨hx, hω⟩ := lljoint_measurable_aux M hM hc hd hγ m
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_bind hω.aemeasurable h] with ω hω'
  have h1 := Measure.ae_ae_of_ae_bind (hx ω).aemeasurable
    (ae_of_ae_map measurable_prodMk_left.aemeasurable hω')
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (volume_cube_lt_top _ _).ne)] at h1
  exact mul_le_mul' le_rfl (lintegral_mono_ae (h1.mono fun x hx' ↦ lintegral_mono_ae hx'))

/-- `lagExpect` does not see changes of the functional on null sets of the joint law. -/
theorem lljoint_lagExpect_congr_ae (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : ∀ᵐ p ∂(lljoint_law M hd hγ m), G p.1 p.2 = H p.1 p.2) :
    lagExpect M hd hγ m G = lagExpect M hd hγ m H :=
  le_antisymm (lljoint_lagExpect_le_of_ae M hM hc hd hγ m (h.mono fun _ e ↦ e.le))
    (lljoint_lagExpect_le_of_ae M hM hc hd hγ m (h.mono fun _ e ↦ e.ge))

end LagrangianIntermittency.Laws
