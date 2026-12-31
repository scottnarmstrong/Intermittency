module

public import QuenchedIntermittency.Frozen.Defs.IsModelZeroShellLaw
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Metrizable.Basic

/-! # Rescaling a model law at fixed zero shell

The intensity changes only the deterministic amplitude of each coordinate.
The zero shell keeps its law, so its stationary potential energy is unchanged.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

noncomputable section

open ShellField

variable {d : ℕ}

private theorem rescaleShell_corrector_energy
    {P Q : ProbabilityMeasure (ℤ → ShellField d)}
    (hzero : zeroShellLaw Q = zeroShellLaw P)
    (hP1 : ShellLawJ1 d P) (hP2 : ShellLawJ2 d P)
    (hQ1 : ShellLawJ1 d Q) (hQ2 : ShellLawJ2 d Q)
    (e : {e : Vec d // Book.Ch02.vecNorm e = 1}) :
    ‖zeroShellPotentialCorrector Q
        (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary Q hQ1.stationary)
        e.1 (memLp_originForcing_of_j2_tail Q hQ2.gaussian_tail e.1 e.2)‖ ^ 2 =
      ‖zeroShellPotentialCorrector P
        (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P hP1.stationary)
        e.1 (memLp_originForcing_of_j2_tail P hP2.gaussian_tail e.1 e.2)‖ ^ 2 := by
  have hreg : (zeroShellRegLaw Q).toMeasure = (zeroShellRegLaw P).toMeasure := by
    rw [zeroShellRegLaw_toMeasure_eq_map_forgetShell, hzero,
      zeroShellRegLaw_toMeasure_eq_map_forgetShell]
  have congrEnergy (μ ν : Measure (RegCoeffField d)) (h : μ = ν)
      (hs : VAddInvariantMeasure (Vec d) (RegCoeffField d) μ)
      (ht : VAddInvariantMeasure (Vec d) (RegCoeffField d) ν)
      (hm : MemLp (originForcing e.1) 2 μ) (hn : MemLp (originForcing e.1) 2 ν) :
      ‖-@Algsuperdiff.Probability.Stationary.stationaryPotentialProjection
        d (RegCoeffField d) _ μ _ _ hs (hm.toLp (originForcing e.1))‖ ^ 2 =
      ‖-@Algsuperdiff.Probability.Stationary.stationaryPotentialProjection
        d (RegCoeffField d) _ ν _ _ ht (hn.toLp (originForcing e.1))‖ ^ 2 := by
    subst ν
    rfl
  exact congrEnergy _ _ hreg _ _ _ _

private theorem rescaleShell_pointRange {P Q : ProbabilityMeasure (ℤ → ShellField d)}
    {T : (ℤ → ShellField d) → (ℤ → ShellField d)}
    (hT : Measurable T) (hQ : Q = P.map T) (h0 : ∀ F, T F 0 = F 0)
    (U V : Set (Vec d))
    (hind : Indep (⨆ x ∈ U, MeasurableSpace.comap
        (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance)
      (⨆ x ∈ V, MeasurableSpace.comap
        (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance) P.toMeasure) :
    Indep (⨆ x ∈ U, MeasurableSpace.comap
        (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance)
      (⨆ x ∈ V, MeasurableSpace.comap
        (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance) Q.toMeasure := by
  let m (W : Set (Vec d)) : MeasurableSpace (ℤ → ShellField d) :=
    ⨆ x ∈ W, MeasurableSpace.comap (fun F : ℤ → ShellField d ↦ F 0 x) inferInstance
  have hm (W : Set (Vec d)) : m W ≤ (inferInstance : MeasurableSpace (ℤ → ShellField d)) :=
    iSup_le fun x ↦ iSup_le fun _ ↦
      ((measurable_eval x).comp measurable_zeroShellMap).comap_le
  have hcomap (W : Set (Vec d)) : (m W).comap T = m W := by
    simp only [m, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, h0]
  change Indep (m U) (m V) Q.toMeasure
  rw [Indep_iff]
  intro s t hs ht
  rw [hQ, ProbabilityMeasure.toMeasure_map, Measure.map_apply hT ((hm U s hs).inter (hm V t ht)),
    Measure.map_apply hT (hm U s hs), Measure.map_apply hT (hm V t ht), Set.preimage_inter]
  have hp (W : Set (Vec d)) (A : Set (ℤ → ShellField d)) (hA : MeasurableSet[m W] A) :
      MeasurableSet[m W] (T ⁻¹' A) := by
    rw [← hcomap W]
    exact ⟨A, hA, rfl⟩
  exact (Indep_iff _ _ _).mp hind _ _ (hp U s hs) (hp V t ht)

/-- The shell rescaling of `12-order.tex:591`: the zero-shell marginal of a model is a law of the
shell. For a target intensity `γ′`, push the model's sequence law forward under multiplication of
the `k`-th shell by `3^{(γ′−γ)k}` with the model's positive viscosity; independence, marginal
scaling, the zero shell, (J1)–(J4), the finite-range conditions and rotation invariance transfer.
Corollary 3.20(b) applies Step 8(b) to Gaussian model laws through it. -/
theorem isShellLaw_of_isModelZeroShellLaw {d : ℕ} {cstar : ℝ}
    {ρ : ProbabilityMeasure (ShellField d)}
    (hρ : IsModelZeroShellLaw cstar ρ) : IsShellLaw cstar ρ := by
  obtain ⟨hc, M, hM, hR, hρ⟩ := hρ
  intro γ hγ hγmax
  let a (k : ℤ) := Real.rpow 3 ((γ - M.gamma) * (k : ℝ))
  let T (F : ℤ → ShellField d) (k : ℤ) := ShellField.scale (a k) (F k)
  have ha (k : ℤ) : Measurable (ShellField.scale (d := d) (a k)) :=
    (continuous_scale _).measurable
  have hT : Measurable T := Measurable.of_eval fun k ↦ (ha k).comp (measurable_pi_apply k)
  let Q := M.P.map T
  have h0 (F : ℤ → ShellField d) : T F 0 = F 0 := by
    apply ShellField.ext
    intro x
    have hpow : Real.rpow 3 0 = 1 := Real.rpow_zero 3
    simp only [T, a, Int.cast_zero, mul_zero, hpow, scale_apply, one_smul]
  have hzero : zeroShellLaw Q = zeroShellLaw M.P := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [zeroShellLaw, ProbabilityMeasure.toMeasure_map, Q,
      Measure.map_map measurable_zeroShellMap hT, Function.comp_def, h0]
  have hind :
      iIndepFun (fun k (F : ℤ → ShellField d) ↦ F k) Q.toMeasure := by
    have hcomp := M.shellPrefix.independent.comp (fun k ↦ ShellField.scale (a k)) ha
    have hprod := (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun k ↦ (ha k).comp (measurable_pi_apply k))).mp hcomp
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun k ↦ measurable_pi_apply k)).mpr
    rw [show (fun (F : ℤ → ShellField d) (k : ℤ) ↦ F k) = id from rfl, Measure.map_id]
    simp only [Q, ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply _) hT]
    exact hprod
  have hscale (k : ℤ) :
      ShellField.scale (a k) ∘ triadicScale M.gamma k = triadicScale (d := d) γ k := by
    funext j
    apply ShellField.ext
    intro x
    have hexponent : (γ - M.gamma) * (k : ℝ) + M.gamma * (k : ℝ) = γ * (k : ℝ) := by ring
    simp only [Function.comp_apply, scale_apply, triadicScale_apply, smul_smul, a]
    have hamp : Real.rpow 3 ((γ - M.gamma) * (k : ℝ)) * Real.rpow 3 (M.gamma * (k : ℝ)) =
        Real.rpow 3 (γ * (k : ℝ)) :=
      (Real.rpow_add (by norm_num : (0 : ℝ) < 3) _ _).symm.trans
        (congrArg (Real.rpow 3) hexponent)
    exact congrArg (fun c : ℝ ↦ c • j (((3 : ℝ) ^ k)⁻¹ • x)) hamp
  have hprefix : ShellLawPrefix d γ Q := by
    refine ⟨M.shellPrefix.dimension, hγ, hγmax, hind, fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have hk := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
    rw [hzero, shellMarginalLaw]
    simp only [Q, ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply k) hT]
    change M.P.toMeasure.map (ShellField.scale (a k) ∘ fun F ↦ F k) = _
    rw [← Measure.map_map (ha k) (measurable_pi_apply k)]
    change ((shellMarginalLaw M.P k).toMeasure).map (ShellField.scale (a k)) = _
    rw [hk, ProbabilityMeasure.toMeasure_map, Measure.map_map (ha k) (measurable_triadicScale _ _),
      hscale]
  have hJ1 : ShellLawJ1 d Q := by
    have hstrong (x : Vec d) : StronglyMeasurable (fun F : ℤ → ShellField d ↦ F 0 x) := by
      have hm : Measurable (fun (F : ℤ → ShellField d) ↦ (F 0 x : Fin d → Fin d → ℝ)) :=
        (measurable_eval x).comp measurable_zeroShellMap
      exact Measurable.stronglyMeasurable (β := Fin d → Fin d → ℝ) hm
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
    · apply (integrable_map_measure (hstrong x).aestronglyMeasurable hT.aemeasurable).mpr
      simpa only [Function.comp_def, h0] using M.J1.integrable x
    · rw [show Q = M.P.map T from rfl, ProbabilityMeasure.toMeasure_map,
        integral_map hT.aemeasurable (hstrong x).aestronglyMeasurable]
      simpa only [Function.comp_def, h0] using M.J1.mean_zero x
    · rw [hzero]
      exact M.J1.stationary
    · rw [hzero]
      exact M.J1.range_dependence
  have hJ2 : ShellLawJ2 d Q := by
    constructor
    intro t ht
    have hs : MeasurableSet {F : ℤ → ShellField d | t < j2Observable d (F 0)} :=
      measurableSet_lt measurable_const ((j2Observable_measurable d).comp measurable_zeroShellMap)
    rw [show Q = M.P.map T from rfl, ProbabilityMeasure.toMeasure_map, Measure.map_apply hT hs]
    simpa only [Set.preimage_ofPred_eq, h0] using M.J2.gaussian_tail t ht
  have hmap (S : (ℤ → ShellField d) → (ℤ → ShellField d))
      (hS : Measurable S) (hST : Function.Commute S T) (hMS : M.P.map S = M.P) :
      Q.map S = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    have hMS' := congrArg ProbabilityMeasure.toMeasure hMS
    simp only [ProbabilityMeasure.toMeasure_map] at hMS'
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hS hT, hST.comp_eq, ← Measure.map_map hT hS, hMS']
  have hJ3 : ShellLawJ3 d Q := by
    refine ⟨fun R hR ↦ hmap _ (measurable_rotateSequence R hR) ?_ (M.J3.hyperoctahedral R hR),
      hmap _ measurable_negateSequence ?_ M.J3.negation⟩
    · intro F
      funext k
      apply ShellField.ext
      intro x
      simp only [T, rotateSequence_apply, rotate_apply, scale_apply, Matrix.mul_smul, Matrix.smul_mul]
    · intro F
      funext k
      apply ShellField.ext
      intro x
      simp only [T, negateSequence_apply, negate_apply, scale_apply, smul_neg]
  have henergy (e : {e : Vec d // Book.Ch02.vecNorm e = 1}) :
      ‖zeroShellPotentialCorrector Q
          (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary Q hJ1.stationary)
          e.1 (memLp_originForcing_of_j2_tail Q hJ2.gaussian_tail e.1 e.2)‖ ^ 2 =
        cstar * Real.log 3 := by
    rw [rescaleShell_corrector_energy hzero M.J1 M.J2 hJ1 hJ2 e,
      (Disorder.cstar_characterization M).2.1 e, hM.2.1]
  let M' : ABKModel d :=
    ⟨M.nu, M.nu_pos, γ, Q, hprefix, hJ1, hJ2, hJ3, ⟨cstar, hc.1, henergy⟩⟩
  have hzero' : zeroShellLaw M'.P = zeroShellLaw M.P := hzero
  refine ⟨M', ⟨rfl, ((Disorder.cstar_characterization M').2.2 cstar hc.1 henergy).symm, ?_⟩,
    ?_, hzero'.trans hρ⟩
  · intro U V hU hV hUV
    exact rescaleShell_pointRange hT rfl h0 U V (hM.2.2 U V hU hV hUV)
  · unfold AnomalousScaling.IsRotationInvariant
    rw [hzero']
    exact hR

end

end QuenchedIntermittency
