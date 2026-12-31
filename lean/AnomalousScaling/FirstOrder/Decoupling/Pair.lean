module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.FirstOrder.Decoupling.Cell
import AnomalousScaling.FirstOrder.Decoupling.Changes
import AnomalousScaling.FirstOrder.Decoupling.Condition
import AnomalousScaling.FirstOrder.Decoupling.Version
import AnomalousScaling.LocalStability.Defs.Weight
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.SecondOrder.Slopes.Data
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# The decoupling for one pair

AZ proof of Theorem `t.decoupling` (`sections/13-first-order.tex:527-547`), for one pair `i`,
with the conclusions of Propositions `p.block` and `p.oneshell`(b) and Theorem `t.stability` for
this pair as hypotheses. The proof uses of the weight only its mean and its locality, so it is given
for general weights first.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg vecNorm
  abs_entry_le_matrixOperatorNorm)
open AnomalousScaling.Root (completedSigma completedLaw)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- **AZ Theorem `t.decoupling` for one pair, with a general weight.** The weight `s + ζ` of the
test map `Φ` of the pair consists of a number `s > 0` and a variable `ζ ≥ 0` of mean `s`, observed
at scale `L'` in the grandchild window. `A₁`, `C₃` are the constants of Proposition `p.block`(b),
and `K₁`, `K₂` those of Proposition `p.oneshell`(b) and Theorem `t.stability` with this weight. The
bound `K'` of the `L¹` norm does not depend on `Φ`. -/
theorem dec_pair_of_weight [NeZero d] {cstar γ : ℝ} (hγ : 0 < γ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hL'm : L' < m) (i : pairIndex d n L' L m) {s : ℝ} (hs0 : 0 < s)
    {ζ : (ℤ → ShellField d) → ℝ} (havg : ∀ ω, 0 ≤ ζ ω)
    (hζm : Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] ζ)
    (hζ : ∫⁻ ω, ENNReal.ofReal (ζ ω) ∂M.P.toMeasure = ENNReal.ofReal s)
    {A₁ C₃ K₁ K₂ : ℝ} (hA₁ : 1 ≤ A₁) (hC₃ : 0 ≤ C₃) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i))
    (hΔm : ∀ k ∈ Finset.Ioc L' m, AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure)
    (hΔ4 : ∀ k ∈ Finset.Ioc L' m,
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C₃ * Real.sqrt γ))
    (hexp : ∀ k ∈ Finset.Ioc L' m, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤ ENNReal.ofReal A₁)
    (hSig : Integrable (coarseSlope M hs i) M.P.toMeasure.completion)
    (hone : ∫⁻ ω, ENNReal.ofReal (s + ζ ω) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (K₁ * γ * s))
    {Xt : (ℤ → ShellField d) → Mat d} (hXtm : Measurable[farSigma M i] Xt)
    (hXti : Integrable Xt M.P.toMeasure.completion)
    (hstab : ∫⁻ ω, ENNReal.ofReal (s + ζ ω) *
        ENNReal.ofReal (matrixOperatorNorm (condSlope M hs i ω - Xt ω))
          ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (K₂ * p * γ * s)) :
    ∃ K' : ℝ, ∀ {Φ : (ℤ → ShellField d) → Mat d → Mat d},
      (∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) *
          (s + ζ ω) ∧
        matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') * (s + ζ ω)) →
      Integrable (fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤
        (d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂) * p * γ * s ∧
      ∫ ω, |matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)| ∂M.P.toMeasure ≤
        K' := by
  classical
  set μ := M.P.toMeasure
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hA0 : 0 ≤ A₁ := zero_le_one.trans hA₁
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  -- the weight
  set w : (ℤ → ShellField d) → ℝ := fun ω ↦ s + ζ ω with hw
  have hsw : ∀ ω, s ≤ w ω := fun ω ↦ le_add_of_nonneg_right (havg ω)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω ↦ hs0.le.trans (hsw ω)
  have hζae : AEMeasurable ζ μ := NullMeasurable.aemeasurable
    (hζm.mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _) le_rfl)
  have hwm : AEMeasurable w μ := hζae.const_add s
  have hWs : ∀ ω, ENNReal.ofReal (w ω) = ENNReal.ofReal s + ENNReal.ofReal (ζ ω) := fun ω ↦
    ENNReal.ofReal_add hs0.le (havg ω)
  have hwint : Integrable w μ ∧ ∫ ω, w ω ∂μ = 2 * s := by
    have h : ∫⁻ ω, ENNReal.ofReal (w ω) ∂μ = ENNReal.ofReal (2 * s) := by
      simp only [hWs]
      rw [lintegral_add_left measurable_const, hζ, lintegral_const, measure_univ, mul_one,
        ← ENNReal.ofReal_add hs0.le hs0.le, two_mul]
    have hwi : Integrable w μ := (lintegral_ofReal_ne_top_iff_integrable
      hwm.aestronglyMeasurable (ae_of_all _ hw0)).1 (h ▸ ENNReal.ofReal_ne_top)
    refine ⟨hwi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw0) hwm.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal (by positivity)]
  -- the coarse slope and its version
  obtain ⟨St, hStm, hSte⟩ := dec_slope_version M hs i
  have hStpi : ∀ a b, Measurable fun ω ↦ St ω a b := fun a b ↦
    ((hStm a b).mono (shellsSigma_le_pi _)).measurable
  have hSigc : ∀ a b, Integrable (fun ω ↦ coarseSlope M hs i ω a b) M.P.toMeasure.completion :=
    fun a b ↦ Integrable.eval (f := fun ω ↦ (coarseSlope M hs i ω a : Fin d → ℝ))
      (Integrable.eval (f := fun ω ↦ (coarseSlope M hs i ω : Fin d → Fin d → ℝ)) hSig a) b
  have hcl : ∀ u : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable u μ →
      ∫⁻ ω, u ω ∂M.P.toMeasure.completion = ∫⁻ ω, u ω ∂μ := fun u hu ↦
    AnomalousScaling.SecondOrder.so_lintegral_completedLaw M hu
  have htrim : (completedLaw M).trim (AnomalousScaling.Root.pi_le_completedSigma M) = μ :=
    Measure.ext fun t ht ↦ by
      rw [trim_measurableSet_eq _ ht]
      rfl
  have htr : ∀ g : (ℤ → ShellField d) → ℝ, StronglyMeasurable g →
      Integrable g (completedLaw M) → Integrable g μ := fun g hg h ↦ by
    rw [← htrim]
    exact h.trim (AnomalousScaling.Root.pi_le_completedSigma M) hg
  have hStc : ∀ a b, (fun ω ↦ coarseSlope M hs i ω a b) =ᵐ[μ] fun ω ↦ St ω a b := fun a b ↦
    hSte.mono fun ω h ↦ congrFun (congrFun h a) b
  have hSti : ∀ a b, Integrable (fun ω ↦ St ω a b) μ := by
    intro a b
    have h : Integrable (fun ω ↦ St ω a b) (completedLaw M) :=
      (hSigc a b).congr (AnomalousScaling.SecondOrder.so_ae_completedLaw M (hStc a b))
    exact htr _ (hStpi a b).stronglyMeasurable h
  set X : (ℤ → ShellField d) → Mat d := decLower M L' St
  have hXi : ∀ a b, Integrable (fun ω ↦ X ω a b) μ := fun a b ↦
    (dec_lower_spec M L' hStpi hSti a b).1
  have hcond : condSlope M hs i =ᵐ[μ] X := by
    have h : ∀ a b : Fin d, (fun ω ↦ condSlope M hs i ω a b) =ᵐ[μ] fun ω ↦ X ω a b := by
      intro a b
      have h1 := dec_condExp M L' (hStpi a b).stronglyMeasurable (hSti a b) (hStc a b)
      let T : Mat d →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.proj a :
          (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      have h2 := T.comp_condExp_comm (m := sigmaLE M L' Set.univ) hSig
      have h3 : (fun ω ↦ condSlope M hs i ω a b) =ᵐ[completedLaw M]
          (completedLaw M)[fun ω ↦ coarseSlope M hs i ω a b | sigmaLE M L' Set.univ] := h2
      exact (show _ =ᵐ[μ] _ from ae_iff.2 (ae_iff.1 h3)).trans h1
    filter_upwards [ae_all_iff.2 fun a ↦ ae_all_iff.2 (h a)] with ω hω
    exact Matrix.ext hω
  -- the version of `X̃_i`
  have hXtab : ∀ a b, Measurable[farSigma M i] fun ω ↦ Xt ω a b := fun a b ↦ by
    let : MeasurableSpace (ℤ → ShellField d) := farSigma M i
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hXtm)
  have hXtae : ∀ a b, AEMeasurable (fun ω ↦ Xt ω a b) μ := fun a b ↦
    NullMeasurable.aemeasurable ((hXtab a b).mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _) le_rfl)
  have hXtμ : ∀ a b, Integrable (fun ω ↦ Xt ω a b) μ := by
    intro a b
    have h : Integrable (fun ω ↦ Xt ω a b) M.P.toMeasure.completion :=
      Integrable.eval (f := fun ω ↦ (Xt ω a : Fin d → ℝ))
        (Integrable.eval (f := fun ω ↦ (Xt ω : Fin d → Fin d → ℝ)) hXti a) b
    have h' : Integrable ((hXtae a b).mk _) (completedLaw M) :=
      h.congr (AnomalousScaling.SecondOrder.so_ae_completedLaw M (hXtae a b).ae_eq_mk)
    refine Integrable.congr ?_ (hXtae a b).ae_eq_mk.symm
    exact htr _ (hXtae a b).measurable_mk.stronglyMeasurable h'
  set D : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (X ω - Xt ω)
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω ↦ matrixOperatorNorm_nonneg _
  have hXD : ∀ a b, Integrable (fun ω ↦ (X ω - Xt ω) a b) μ := fun a b ↦ (hXi a b).sub (hXtμ a b)
  have hDi : Integrable D μ := dec_opNorm_integrable hXD
  have hXn : Integrable (fun ω ↦ matrixOperatorNorm (X ω)) μ := dec_opNorm_integrable hXi
  have hXtn : Integrable (fun ω ↦ matrixOperatorNorm (Xt ω)) μ := dec_opNorm_integrable hXtμ
  -- the weighted bound of the stability
  have hwD : Integrable (fun ω ↦ w ω * D ω) μ ∧ ∫ ω, w ω * D ω ∂μ ≤ K₂ * p * γ * s := by
    have hm : AEStronglyMeasurable (fun ω ↦ w ω * D ω) μ :=
      hwm.aestronglyMeasurable.mul hDi.aestronglyMeasurable
    have h0 : ∀ ω, 0 ≤ w ω * D ω := fun ω ↦ mul_nonneg (hw0 ω) (hD0 ω)
    have h : ∫⁻ ω, ENNReal.ofReal (w ω * D ω) ∂μ ≤ ENNReal.ofReal (K₂ * p * γ * s) := by
      have e : (fun ω ↦ ENNReal.ofReal (s + ζ ω) *
            ENNReal.ofReal (matrixOperatorNorm (condSlope M hs i ω - Xt ω)))
          =ᵐ[completedLaw M] fun ω ↦ ENNReal.ofReal (w ω * D ω) := by
        refine (AnomalousScaling.SecondOrder.so_ae_completedLaw M hcond).mono fun ω hω ↦ ?_
        dsimp only
        rw [hω, ENNReal.ofReal_mul (hw0 ω)]
      rw [← hcl _ hm.aemeasurable.ennreal_ofReal]
      exact (lintegral_congr_ae e).symm.le.trans hstab
    have hi : Integrable (fun ω ↦ w ω * D ω) μ := (lintegral_ofReal_ne_top_iff_integrable
      hm (ae_of_all _ h0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hK₂ hp0) hγ.le)
      hs0.le) h
  have hED : ∫ ω, D ω ∂μ ≤ K₂ * p * γ := by
    have h : s * ∫ ω, D ω ∂μ ≤ K₂ * p * γ * s := by
      rw [← integral_const_mul]
      exact (integral_mono (hDi.const_mul s) hwD.1 fun ω ↦
        mul_le_mul_of_nonneg_right (hsw ω) (hD0 ω)).trans hwD.2
    rw [mul_comm] at h
    exact le_of_mul_le_mul_right h hs0
  -- `v X` is integrable, by the independence of the far field
  set Ξ : Set (Vec d) := {x | ∀ y ∈ cube (latticePt n i.1.2) L',
    2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - y)} with hΞ
  have hΞm : MeasurableSet Ξ := by
    have e : Ξ = ⋂ y ∈ cube (latticePt n i.1.2) L',
        {x | 2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - y)} := by
      ext x
      simp [hΞ]
    rw [e]
    refine (isClosed_biInter fun y _ ↦ isClosed_le continuous_const ?_).measurableSet
    unfold Homogenization.Book.Ch02.vecNorm
    fun_prop
  have hdist : ∀ x ∈ Ξ, ∀ x' ∈ closure (cube (latticePt n i.1.2) L'),
      Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - x') := by
    intro x hx x' hx'
    have hx2 := closure_minimal hx (isClosed_le (f := fun _ ↦ 2 * Real.sqrt d * (3 : ℝ) ^ L')
      continuous_const (by unfold Homogenization.Book.Ch02.vecNorm; fun_prop)) hx'
    refine le_trans ?_ hx2
    have h : 0 ≤ Real.sqrt d * (3 : ℝ) ^ L' := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    linarith only [h]
  have hwXt : Integrable (fun ω ↦ w ω * matrixOperatorNorm (Xt ω)) μ := by
    have hY : Measurable[sigmaLE M L' Ξ ⊔ completion μ (shellsSigma d (Set.Ioi L'))]
        fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (Xt ω)) := by
      have h : Measurable[sigmaLE M L' Ξ] fun ω ↦ (Xt ω : Fin d → Fin d → ℝ) := by
        let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' Ξ
        exact Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hXtab a b
      have h' : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixOperatorNorm (Matrix.of A) :=
        hc.comp continuous_id
      exact ((h'.measurable.comp h).ennreal_ofReal).mono le_sup_left le_rfl
    have hind := AnomalousScaling.LocalStability.indep_sup_upper M L' Ξ _
      (indep_sigmaLE M hM.2.2 L' hΞm isClosed_closure.measurableSet hdist)
    have hfun : IndepFun (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (Xt ω)))
        (fun ω ↦ ENNReal.ofReal (ζ ω)) μ :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
        (indep_of_indep_of_le_right hind (hζm.ennreal_ofReal.comap_le)) hY.comap_le)
    have hfin : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Xt ω)) ∂μ ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hXtn.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ matrixOperatorNorm_nonneg _)).2 hXtn
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hwm.aestronglyMeasurable.mul hXtn.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ mul_nonneg (hw0 ω) (matrixOperatorNorm_nonneg _))).1 ?_
    have e : ∀ ω, ENNReal.ofReal (w ω * matrixOperatorNorm (Xt ω)) =
        ENNReal.ofReal s * ENNReal.ofReal (matrixOperatorNorm (Xt ω)) +
          ENNReal.ofReal (matrixOperatorNorm (Xt ω)) * ENNReal.ofReal (ζ ω) := fun ω ↦ by
      rw [ENNReal.ofReal_mul (hw0 ω), hWs, add_mul, mul_comm (ENNReal.ofReal (ζ ω))]
    have hXe : AEMeasurable (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (Xt ω))) μ :=
      hXtn.aemeasurable.ennreal_ofReal
    simp only [Pi.mul_apply]
    rw [lintegral_congr e, lintegral_add_left' (hXe.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hXe hζae.ennreal_ofReal hfun, hζ]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
      ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top⟩
  have htri : ∀ A B : Mat d, matrixOperatorNorm A ≤
      matrixOperatorNorm (A - B) + matrixOperatorNorm B := fun A B ↦ by
    simp only [Homogenization.Book.Ch02.matrixOperatorNorm, map_sub]
    exact norm_le_norm_sub_add _ _
  have hvXn : Integrable (fun ω ↦ w ω * matrixOperatorNorm (X ω)) μ := by
    refine (hwD.1.add hwXt).mono' (hwm.aestronglyMeasurable.mul hXn.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 ω) (matrixOperatorNorm_nonneg _)), Pi.add_apply,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (htri _ _) (hw0 ω)
  -- the upper shells: the changes of `Σ_i`
  obtain ⟨R, hRm, hσR, hce⟩ := dec_changes M hs i hStpi hSte
  set Z : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) * R k ω ^ (1 / 4 : ℝ) with hZ
  have hZm : Measurable Z := Finset.measurable_fun_sum _ fun k _ ↦
    ((hRm k).pow_const _).const_mul _
  have hWZ : ∫⁻ ω, ENNReal.ofReal (w ω) * Z ω ∂μ ≤ ENNReal.ofReal (K₁ * γ * s) := by
    have e : (fun ω ↦ ENNReal.ofReal (s + ζ ω) *
          ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
            M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
              (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
                ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
              sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ))
        =ᵐ[completedLaw M] fun ω ↦ ENNReal.ofReal (w ω) * Z ω := by
      refine AnomalousScaling.SecondOrder.so_ae_completedLaw M ?_
      filter_upwards [(Finset.eventually_all (Finset.Ioc L' m)).2 fun k _ ↦ hce k] with ω hω
      rw [hZ]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk])
    rw [← hcl (fun ω ↦ ENNReal.ofReal (w ω) * Z ω) (hwm.ennreal_ofReal.mul hZm.aemeasurable)]
    exact (lintegral_congr_ae e).symm.le.trans hone
  have hZfin : ∀ᵐ ω ∂μ, Z ω ≠ ⊤ := by
    have h := ae_lt_top' (hwm.ennreal_ofReal.mul hZm.aemeasurable)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWZ)
    filter_upwards [h] with ω hω htop
    rw [Pi.mul_apply, htop, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (hs0.trans_le (hsw ω))).ne'] at hω
    exact lt_irrefl _ hω
  have hwZ : Integrable (fun ω ↦ w ω * (Z ω).toReal) μ ∧
      ∫ ω, w ω * (Z ω).toReal ∂μ ≤ K₁ * γ * s := by
    have hm : AEStronglyMeasurable (fun ω ↦ w ω * (Z ω).toReal) μ :=
      (hwm.mul hZm.ennreal_toReal.aemeasurable).aestronglyMeasurable
    have h0 : ∀ ω, 0 ≤ w ω * (Z ω).toReal := fun ω ↦ mul_nonneg (hw0 ω) ENNReal.toReal_nonneg
    have h : ∫⁻ ω, ENNReal.ofReal (w ω * (Z ω).toReal) ∂μ ≤ ENNReal.ofReal (K₁ * γ * s) := by
      refine le_trans (lintegral_mono fun ω ↦ ?_) hWZ
      rw [ENNReal.ofReal_mul (hw0 ω)]
      exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
    have hi : Integrable (fun ω ↦ w ω * (Z ω).toReal) μ := (lintegral_ofReal_ne_top_iff_integrable
      hm (ae_of_all _ h0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hK₁ hγ.le) hs0.le) h
  set T : (ℤ → ShellField d) → ℝ := fun ω ↦
    ∑ k ∈ Finset.Ioc L' m, (R k ω ^ (1 / 4 : ℝ)).toReal with hT
  have hRfin : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Ioc L' m, R k ω ≠ ⊤ := by
    filter_upwards [hZfin] with ω hω k hk htop
    refine hω (ENNReal.sum_eq_top.2 ⟨k, hk, ?_⟩)
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hsq).ne']
  have hZT : ∀ᵐ ω ∂μ, (Z ω).toReal = Real.sqrt γ * T ω := by
    filter_upwards [hRfin] with ω hω
    simp only [hZ, hT]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsq.le,
      ENNReal.toReal_sum fun k hk ↦ ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hω k hk)]
  have hwT : Integrable (fun ω ↦ w ω * T ω) μ ∧
      Real.sqrt γ * ∫ ω, w ω * T ω ∂μ ≤ K₁ * γ * s := by
    have e : (fun ω ↦ w ω * (Z ω).toReal) =ᵐ[μ] fun ω ↦ Real.sqrt γ * (w ω * T ω) :=
      hZT.mono fun ω h ↦ by
        dsimp only
        rw [h, mul_left_comm]
    refine ⟨(integrable_const_mul_iff (IsUnit.mk0 _ hsq.ne') _).1 (hwZ.1.congr e), ?_⟩
    rw [← integral_const_mul, ← integral_congr_ae e]
    exact hwZ.2
  have hTm : Measurable T := Finset.measurable_fun_sum _ fun k _ ↦
    ((hRm k).pow_const _).ennreal_toReal
  -- the one test map of the pair
  refine ⟨A₁ * ((d : ℝ) ^ 2 * ∫ ω, w ω * T ω ∂μ + ∑ a, ∑ b, ∫ ω, w ω *
    |X ω a b - (∫ ω', coarseSlope M hs i ω' ∂μ) a b| ∂μ), fun {Φ} hΦm hΦb ↦ ?_⟩
  have hcell := dec_cell M hM hp hs hL'm i hw0 hwint.1 hΦm hΦb hA₁ hC₃ hPm hΔm hΔ4 hexp hStm
    hSte hSti hXtm hXtμ hσR hRfin hwT.1 hvXn hwD.1
  refine ⟨hcell.1, hcell.2.1.trans ?_, hcell.2.2⟩
  rw [hwint.2]
  have h1 := mul_le_mul_of_nonneg_left hwT.2 (mul_nonneg hp0 (mul_nonneg hA0 hC₃))
  have h3 : 2 * s * ∫ ω, D ω ∂μ ≤ 2 * s * (K₂ * p * γ) :=
    mul_le_mul_of_nonneg_left hED (by positivity)
  refine le_trans (le_of_eq ?_) ((add_le_add
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hwD.2 h3) hA0)
      (sq_nonneg (d : ℝ)))).trans_eq ?_)
  · ring
  · ring

/-- **AZ Theorem `t.decoupling` for one pair.** `A₁`, `C₃` are the constants of Proposition
`p.block`(b), `K₁` that of Proposition `p.oneshell`(b) and `K₂` that of Theorem `t.stability`. The
test map `Φ` of the pair has the averaged weight `𝒮_p(L') + ⨍_y |η'_y|^p`. The bound `K'` of the
`L¹` norm does not depend on `Φ`. -/
theorem dec_pair [NeZero d] {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hL'm : L' < m)
    (i : pairIndex d n L' L m) (hS0 : 0 < structureFunction M n e e' p L')
    (hStop : structureFunction M n e e' p L' < ⊤)
    {A₁ C₃ K₁ K₂ : ℝ} (hA₁ : 1 ≤ A₁) (hC₃ : 0 ≤ C₃) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i))
    (hΔm : ∀ k ∈ Finset.Ioc L' m, AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure)
    (hΔ4 : ∀ k ∈ Finset.Ioc L' m,
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C₃ * Real.sqrt γ))
    (hexp : ∀ k ∈ Finset.Ioc L' m, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤ ENNReal.ofReal A₁)
    (hSig : Integrable (coarseSlope M hs i) M.P.toMeasure.completion)
    (hone : ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (K₁ * γ) * structureFunction M n e e' p L')
    {Xt : (ℤ → ShellField d) → Mat d} (hXtm : Measurable[farSigma M i] Xt)
    (hXti : Integrable Xt M.P.toMeasure.completion)
    (hstab : ∫⁻ ω, (structureFunction M n e e' p L' +
          ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
            fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (matrixOperatorNorm (condSlope M hs i ω - Xt ω))
          ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (K₂ * p * γ) * structureFunction M n e e' p L') :
    ∃ K' : ℝ, ∀ {Φ : (ℤ → ShellField d) → Mat d → Mat d},
      (∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) *
          ((structureFunction M n e e' p L').toReal +
            cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) ∧
        matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') *
              ((structureFunction M n e e' p L').toReal +
                cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) →
      Integrable (fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤
        (d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂) * p * γ *
          (structureFunction M n e e' p L').toReal ∧
      ∫ ω, |matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)| ∂M.P.toMeasure ≤
        K' := by
  set S := structureFunction M n e e' p L'
  have hs0 : 0 < S.toReal := ENNReal.toReal_pos hS0.ne' hStop.ne
  have hSs : S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hStop.ne).symm
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have : Finite (pairCells d n L' i.1) := AnomalousScaling.Proof.finite_pairCells i.1
  have := Fintype.ofFinite (pairCells d n L' i.1)
  have havg : ∀ ω, 0 ≤ cellAvg (pairCells d n L' i.1)
      fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p := fun ω ↦
    div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg
      (Homogenization.Book.Ch02.vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hW : ∀ ω, S + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
      fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) = ENNReal.ofReal (S.toReal +
        cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) := fun ω ↦ by
    rw [ENNReal.ofReal_add hs0.le (havg ω), ← hSs]
  refine dec_pair_of_weight hγ.1 M hM hp hs hL'm i hs0 havg ?_ ?_ hA₁ hC₃ hK₁ hK₂ hPm hΔm hΔ4 hexp
    hSig ?_ hXtm hXti ?_
  · have h := AnomalousScaling.LocalStability.measurable_locWeight M n e e' p hp0 hs.1 i.1.2
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))
    refine (congrArg _ (funext fun ω ↦ ?_)).mp (h.const_mul S).ennreal_toReal
    unfold AnomalousScaling.LocalStability.locWeight
    rw [← mul_assoc, ENNReal.mul_inv_cancel hS0.ne' hStop.ne, one_mul]
    exact ENNReal.toReal_ofReal (havg ω)
  · have h := AnomalousScaling.LocalStability.lintegral_locWeight hcstar hγ M hM hRot n he he' hp
      hs.1 i.1.2 hS0 hStop
    unfold AnomalousScaling.LocalStability.locWeight at h
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hS0.ne')] at h
    rw [← hSs]
    have h' := congrArg (S * ·) h
    simp only [← mul_assoc, ENNReal.mul_inv_cancel hS0.ne' hStop.ne, one_mul, mul_one] at h'
    exact h'
  · rw [ENNReal.ofReal_mul (mul_nonneg hK₁ hγ.1.le), ← hSs]
    exact (lintegral_congr fun ω ↦ congrArg₂ (· * ·) (hW ω).symm rfl).trans_le hone
  · rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK₂ hp0) hγ.1.le), ← hSs]
    exact (lintegral_congr fun ω ↦ congrArg₂ (· * ·) (hW ω).symm rfl).trans_le hstab

end AnomalousScaling.FirstOrder
