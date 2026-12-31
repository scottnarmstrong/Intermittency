module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.FirstOrder.Decoupling.Lower
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.FirstOrder.Decoupling.Version
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.SecondOrder.Slopes.Data
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# The decoupling for one cell

AZ proof of Theorem `t.decoupling` (`sections/13-first-order.tex:527-547`) for one pair `i` and one
cell: the shells up to `L'` are frozen, the upper shells give Step 1 (`dec_upper`), and the mean
over the upper shells is compared with a function of the far field (Step 2).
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

/-- A function which is measurable for the completion of the law in the first variable is
measurable for the completion of the joint law. -/
private theorem dec_aemeasurable_pair {Ω : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E]
    (hm₀ : ∀ s, MeasurableSet[m₀] s → NullMeasurableSet s μ) {f : Ω × E → ℝ}
    (hf : @Measurable _ _ (@Prod.instMeasurableSpace _ _ m₀ _) _ f) {P : Ω → E}
    (hP : Measurable P) : AEMeasurable (fun x : Ω × Ω ↦ f (x.1, P x.2)) (μ.prod μ) := by
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  have h1 : @Measurable _ _
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × Ω) (μ.prod μ))) m₀
      fun x : Ω × Ω ↦ x.1 :=
    fun t ht ↦ (hm₀ t ht).preimage Measure.quasiMeasurePreserving_fst
  have h2 : @Measurable _ _
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × Ω) (μ.prod μ))) _
      fun x : Ω × Ω ↦ P x.2 :=
    fun t ht ↦ ((hP.comp measurable_snd) ht).nullMeasurableSet
  have h := h1.prodMk h2
  exact h (hf hs)

/-- `Φ` is the test function of one cell, `v` its weight, `St` a version of `Σ_i` which sees the
shells up to `m`, `Xt` the far-field function of Theorem `t.stability` and `R k` the bound for the
conditional fourth moment of the change of the shell `k`. -/
theorem dec_cell [NeZero d] (M : ABKModel d) {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    {p : ℝ} (hp : 2 ≤ p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hL'm : L' < m)
    (i : pairIndex d n L' L m) {v : (ℤ → ShellField d) → ℝ} (hv0 : ∀ ω, 0 ≤ v ω)
    (hvi : Integrable v M.P.toMeasure) {Φ : (ℤ → ShellField d) → Mat d → Mat d}
    (hΦm : ∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A)
    (hΦb : ∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
      matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v ω ∧
      matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * v ω)
    {A₁ C₃ : ℝ} (hA₁ : 1 ≤ A₁) (hC₃ : 0 ≤ C₃)
    (hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i))
    (hΔm : ∀ k ∈ Finset.Ioc L' m, AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure)
    (hΔ4 : ∀ k ∈ Finset.Ioc L' m,
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C₃ * Real.sqrt γ))
    (hexp : ∀ k ∈ Finset.Ioc L' m, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤ ENNReal.ofReal A₁)
    {St : (ℤ → ShellField d) → Mat d}
    (hStm : ∀ a b, StronglyMeasurable[shellsSigma d (Set.Iic m)] fun ω ↦ St ω a b)
    (hSte : coarseSlope M hs i =ᵐ[M.P.toMeasure] St)
    (hSti : ∀ a b, Integrable (fun ω ↦ St ω a b) M.P.toMeasure)
    {Xt : (ℤ → ShellField d) → Mat d} (hXtm : Measurable[farSigma M i] Xt)
    (hXtμ : ∀ a b, Integrable (fun ω ↦ Xt ω a b) M.P.toMeasure)
    {R : ℤ → (ℤ → ShellField d) → ℝ≥0∞}
    (hσR : ∀ k, L' < k → ∀ ω₀, ∫⁻ x : (ℤ → ShellField d) × (ℤ → ShellField d),
      ENNReal.ofReal (matrixOperatorNorm (St (decMerge (Set.Iic L')ᶜ (ω₀, x.1)) -
        St (decMerge (Set.Iic L')ᶜ (ω₀, Function.update x.1 k (x.2 k)))) ^ 4)
          ∂M.P.toMeasure.prod M.P.toMeasure ≤ R k ω₀)
    (hRfin : ∀ᵐ ω ∂M.P.toMeasure, ∀ k ∈ Finset.Ioc L' m, R k ω ≠ ⊤)
    (hvT : Integrable (fun ω ↦ v ω * ∑ k ∈ Finset.Ioc L' m, (R k ω ^ (1 / 4 : ℝ)).toReal)
      M.P.toMeasure)
    (hvX : Integrable (fun ω ↦ v ω * matrixOperatorNorm (decLower M L' St ω)) M.P.toMeasure)
    (hvD : Integrable (fun ω ↦ v ω * matrixOperatorNorm (decLower M L' St ω - Xt ω))
      M.P.toMeasure) :
    Integrable (fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
    |∫ ω, matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤
      (d : ℝ) ^ 2 * (p * (A₁ * C₃ * Real.sqrt γ) * ∫ ω, v ω *
          ∑ k ∈ Finset.Ioc L' m, (R k ω ^ (1 / 4 : ℝ)).toReal ∂M.P.toMeasure) +
        (d : ℝ) ^ 2 * (A₁ * (∫ ω, v ω * matrixOperatorNorm (decLower M L' St ω - Xt ω)
            ∂M.P.toMeasure + (∫ ω, v ω ∂M.P.toMeasure) *
              ∫ ω, matrixOperatorNorm (decLower M L' St ω - Xt ω) ∂M.P.toMeasure)) ∧
    ∫ ω, |matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)| ∂M.P.toMeasure ≤
      A₁ * ((d : ℝ) ^ 2 * ∫ ω, v ω * ∑ k ∈ Finset.Ioc L' m, (R k ω ^ (1 / 4 : ℝ)).toReal
          ∂M.P.toMeasure + ∑ a, ∑ b, ∫ ω, v ω * |decLower M L' St ω a b -
            (∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) a b| ∂M.P.toMeasure) := by
  classical
  set μ := M.P.toMeasure
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hA0 : 0 ≤ A₁ := zero_le_one.trans hA₁
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  have hq : MeasurePreserving (decMerge (Set.Iic L')ᶜ) (μ.prod μ) μ :=
    measurePreserving_decMerge M _
  have hStpi : ∀ a b, Measurable fun ω ↦ St ω a b := fun a b ↦
    ((hStm a b).mono (shellsSigma_le_pi _)).measurable
  have hStc : ∀ a b, (fun ω ↦ coarseSlope M hs i ω a b) =ᵐ[μ] fun ω ↦ St ω a b := fun a b ↦
    hSte.mono fun ω h ↦ congrFun (congrFun h a) b
  have hSigμ : ∀ a b, Integrable (fun ω ↦ coarseSlope M hs i ω a b) μ := fun a b ↦
    (hSti a b).congr (hStc a b).symm
  set ES : Mat d := ∫ ω, coarseSlope M hs i ω ∂μ
  have hESab : ∀ a b, ES a b = ∫ ω, St ω a b ∂μ := by
    intro a b
    have hi : Integrable (fun ω ↦ (coarseSlope M hs i ω : Fin d → Fin d → ℝ)) μ :=
      Integrable.of_eval fun a ↦ Integrable.of_eval fun b ↦ hSigμ a b
    rw [← integral_congr_ae (hStc a b)]
    exact (congrFun (eval_integral (fun a ↦ hi.eval a) a) b).trans
      (eval_integral (fun b ↦ (hi.eval a).eval b) b)
  set σ : (ℤ → ShellField d) → (ℤ → ShellField d) → Mat d :=
    fun ω₀ ω ↦ St (decMerge (Set.Iic L')ᶜ (ω₀, ω))
  set X : (ℤ → ShellField d) → Mat d := decLower M L' St
  have hσpair : ∀ a b, Integrable (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
      σ x.1 x.2 a b) (μ.prod μ) := fun a b ↦ hq.integrable_comp_of_integrable (hSti a b)
  have hXi : ∀ a b, Integrable (fun ω ↦ X ω a b) μ := fun a b ↦
    (dec_lower_spec M L' hStpi hSti a b).1
  have hXm : ∀ a b, Measurable fun ω ↦ X ω a b := fun a b ↦
    (dec_lower_spec M L' hStpi hSti a b).2.1
  have hXint : ∀ a b, ∫ ω, X ω a b ∂μ = ES a b := fun a b ↦
    (dec_lower_spec M L' hStpi hSti a b).2.2.trans (hESab a b).symm
  -- the version of `X̃_i`
  have hXtab : ∀ a b, Measurable[farSigma M i] fun ω ↦ Xt ω a b := fun a b ↦ by
    let : MeasurableSpace (ℤ → ShellField d) := farSigma M i
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hXtm)
  have hXtae : ∀ a b, AEMeasurable (fun ω ↦ Xt ω a b) μ := fun a b ↦ (hXtμ a b).aemeasurable
  set D : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (X ω - Xt ω)
  have hXD : ∀ a b, Integrable (fun ω ↦ (X ω - Xt ω) a b) μ := fun a b ↦ (hXi a b).sub (hXtμ a b)
  have hDi : Integrable D μ := dec_opNorm_integrable hXD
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
  have hdist : ∀ x ∈ Ξ, ∀ x' ∈ cube (latticePt n i.1.2) L',
      Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - x') := by
    intro x hx x' hx'
    refine le_trans ?_ (hx x' hx')
    have h : 0 ≤ Real.sqrt d * (3 : ℝ) ^ L' := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    linarith only [h]
  set T : (ℤ → ShellField d) → ℝ := fun ω ↦
    ∑ k ∈ Finset.Ioc L' m, (R k ω ^ (1 / 4 : ℝ)).toReal with hT
  -- the lagged factor
  have hPae : AEMeasurable (fun ω a b ↦ laggedFactor M hs i ω a b) μ :=
    NullMeasurable.aemeasurable (hPm.mono (AnomalousScaling.Root.completion_le_completedSigma M
      (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl)
  set P₀ : (ℤ → ShellField d) → Fin d → Fin d → ℝ := hPae.mk _
  have hP₀m : Measurable P₀ := hPae.measurable_mk
  have hP₀e : ∀ᵐ ω ∂μ, (fun a b ↦ laggedFactor M hs i ω a b) = P₀ ω := hPae.ae_eq_mk
  have hPs : AEStronglyMeasurable (laggedFactor M hs i) μ :=
    AEMeasurable.aestronglyMeasurable (β := Fin d → Fin d → ℝ) hPae
  have hexp1 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((p - 1) *
      matrixOperatorNorm (laggedFactor M hs i ω - 1))) ∂μ ≤ ENNReal.ofReal A₁ := by
    obtain ⟨k, hk⟩ : (Finset.Ioc L' m).Nonempty := Finset.nonempty_Ioc.2 hL'm
    refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (hexp k hk)
    nlinarith only [hp, matrixOperatorNorm_nonneg (laggedFactor M hs i ω - 1),
      matrixOperatorNorm_nonneg (laggedDelta M hs i k ω)]
  have hem : AEStronglyMeasurable (fun ω ↦ Real.exp ((p - 1) *
      matrixOperatorNorm (laggedFactor M hs i ω - 1))) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((hc.comp_aestronglyMeasurable (hPs.sub aestronglyMeasurable_const)).const_mul _)
  have hei : Integrable (fun ω ↦ Real.exp ((p - 1) *
      matrixOperatorNorm (laggedFactor M hs i ω - 1))) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hem (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hexp1)
  have heA : ∫ ω, Real.exp ((p - 1) * matrixOperatorNorm (laggedFactor M hs i ω - 1)) ∂μ ≤
      A₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hem]
    exact ENNReal.toReal_le_of_le_ofReal hA0 hexp1
  obtain ⟨Ψ, hΨe, hΨm, hΨb, hΨl, hΨc⟩ := dec_phi_version (μ := μ)
    (m₀ := ⨆ k ≤ L', ⨆ x ∈ cube (latticePt n i.1.2) L',
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) hp0 hv0 hΦm hΦb
  have hΨA : ∀ a b, ∀ᵐ x ∂μ.prod μ, ∀ A, Ψ (decMerge (Set.Iic L')ᶜ x) A a b = Ψ x.1 A a b := by
    intro a b
    have hq' : ∀ A : Mat d, ∀ᵐ x ∂μ.prod μ, Ψ (decMerge (Set.Iic L')ᶜ x) A = Ψ x.1 A := by
      intro A
      have h : ∀ a b : Fin d, ∀ᵐ x ∂μ.prod μ,
          Ψ (decMerge (Set.Iic L')ᶜ x) A a b = Ψ x.1 A a b := by
        intro a b
        have hm : Measurable[completion μ (shellsSigma d (Set.Iic L'))]
            fun ω ↦ Ψ ω A a b := by
          have h0 : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
              fun ω ↦ Ψ ω A a b :=
            (hΨm a b).comp (@measurable_prodMk_right _ _ (sigmaLE M L'
              (cube (latticePt n i.1.2) L')) _ (A : Fin d → Fin d → ℝ))
          exact h0.mono (Block.blk_sigmaLE_le_shellSigma M L' _) le_rfl
        exact ae_comp_decMerge_eq M (Set.Iic L') hm
      filter_upwards [ae_all_iff.2 fun a ↦ ae_all_iff.2 (h a)] with x hx
      exact Matrix.ext hx
    obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense (Fin d → Fin d → ℝ)
    have := htc.to_subtype
    filter_upwards [ae_all_iff.2 fun A : t ↦ hq' (Matrix.of A.1)] with x hx
    have hof : Continuous fun A : Fin d → Fin d → ℝ ↦ (Matrix.of A : Mat d) := continuous_id
    have h := Continuous.ext_on htd ((hΨc (decMerge (Set.Iic L')ᶜ x)).comp hof)
      ((hΨc x.1).comp hof) fun A hA ↦ hx ⟨A, hA⟩
    exact fun A ↦ congrFun (congrFun (congrFun h (fun a b ↦ A a b)) a) b
  set Q : (ℤ → ShellField d) → ℝ := fun ω ↦
    matInner (Φ ω (laggedFactor M hs i ω)) (coarseSlope M hs i ω - ES) with hQ
  set M1 : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ := fun x ↦
    matInner (Ψ x.1 (laggedFactor M hs i x.2)) (σ x.1 x.2 - X x.1) with hM1
  set M2 : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ := fun x ↦
    matInner (Ψ x.1 (laggedFactor M hs i x.2)) (X x.1 - ES) with hM2
  -- measurability
  have hΨP : ∀ a b, AEMeasurable (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
      Ψ x.1 (laggedFactor M hs i x.2) a b) (μ.prod μ) := by
    intro a b
    have h := dec_aemeasurable_pair (μ := μ)
      (m₀ := sigmaLE M L' (cube (latticePt n i.1.2) L'))
      (fun t ht ↦ AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _ t ht) (hΨm a b) hP₀m
    refine h.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hP₀e] with x hx
    exact congrArg (fun A : Fin d → Fin d → ℝ ↦ Ψ x.1 (Matrix.of A) a b) hx.symm
  have hM1m : AEStronglyMeasurable M1 (μ.prod μ) := by
    have e : M1 = fun x ↦ ∑ a, ∑ b, Ψ x.1 (laggedFactor M hs i x.2) a b *
        (σ x.1 x.2 a b - X x.1 a b) := funext fun x ↦ dec_matInner_eq _ _
    rw [e]
    exact (Finset.aemeasurable_fun_sum _ fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦
      (hΨP a b).mul (((hStpi a b).comp hq.measurable).aemeasurable.sub
        ((hXm a b).comp measurable_fst).aemeasurable)).aestronglyMeasurable
  have hM2e : M2 = fun x ↦ ∑ a, ∑ b, Ψ x.1 (laggedFactor M hs i x.2) a b *
      (X x.1 a b - ES a b) := funext fun x ↦ dec_matInner_eq _ _
  have hM2m : AEStronglyMeasurable M2 (μ.prod μ) := by
    rw [hM2e]
    exact (Finset.aemeasurable_fun_sum _ fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦
      (hΨP a b).mul (((hXm a b).comp measurable_fst).aemeasurable.sub_const
        _)).aestronglyMeasurable
  -- `Q` after the merging of two samples
  have hQm : ∀ᵐ x ∂μ.prod μ, Q (decMerge (Set.Iic L')ᶜ x) = M1 x + M2 x := by
    filter_upwards [hq.quasiMeasurePreserving.ae hΨe, hq.quasiMeasurePreserving.ae hSte,
      dec_laggedFactor_merge M hs i,
      ae_all_iff.2 fun a ↦ ae_all_iff.2 (hΨA a)] with x h1 h2 h3 h4
    have hΨx : Ψ (decMerge (Set.Iic L')ᶜ x) = Ψ x.1 :=
      funext fun A ↦ Matrix.ext fun a b ↦ h4 a b A
    have e : Q (decMerge (Set.Iic L')ᶜ x) =
        matInner (Ψ x.1 (laggedFactor M hs i x.2)) (σ x.1 x.2 - ES) := by
      rw [hQ]
      dsimp only
      rw [← h1, h2, h3, hΨx]
    rw [e]
    simp only [hM1, hM2, dec_matInner_eq, Matrix.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  -- the upper shells, for fixed lower shells
  have hupper : ∀ᵐ ω₀ ∂μ, Integrable (fun ω ↦ M1 (ω₀, ω)) μ ∧
      |∫ ω, M1 (ω₀, ω) ∂μ| ≤ (d : ℝ) ^ 2 * (p * (A₁ * C₃ * Real.sqrt γ) * (v ω₀ * T ω₀)) ∧
      ∫ ω, |M1 (ω₀, ω)| ∂μ ≤ (d : ℝ) ^ 2 * (A₁ * (v ω₀ * T ω₀)) := by
    have hσi : ∀ᵐ ω₀ ∂μ, ∀ a b, Integrable (fun ω ↦ σ ω₀ ω a b) μ :=
      ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ (hσpair a b).prod_right_ae
    filter_upwards [hRfin, hσi] with ω₀ hR₀ hσ₀
    have hσm : ∀ a b, StronglyMeasurable[shellsSigma d (Set.Ioc L' m)]
        fun ω ↦ σ ω₀ ω a b := by
      intro a b
      have h : Measurable[shellsSigma d (Set.Ioc L' m), shellsSigma d (Set.Iic m)]
          fun ω : ℤ → ShellField d ↦ decMerge (Set.Iic L')ᶜ (ω₀, ω) := by
        refine Measurable.of_comap_le ?_
        simp only [shellsSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        refine iSup₂_le fun k hk ↦ ?_
        by_cases hkL : k ∈ (Set.Iic L')ᶜ
        · have e : (fun ω'' : ℤ → ShellField d ↦ ω'' k) ∘
              (fun ω : ℤ → ShellField d ↦ decMerge (Set.Iic L')ᶜ (ω₀, ω)) =
                fun ω ↦ ω k := funext fun ω ↦ by
            simp only [Function.comp_apply, decMerge, ite_eq_left hkL]
          rw [e]
          exact comap_le_shellsSigma ⟨not_le.1 hkL, hk⟩
        · have e : (fun ω'' : ℤ → ShellField d ↦ ω'' k) ∘
              (fun ω : ℤ → ShellField d ↦ decMerge (Set.Iic L')ᶜ (ω₀, ω)) =
                fun _ ↦ ω₀ k := funext fun ω ↦ by
            simp only [Function.comp_apply, decMerge, ite_eq_right hkL]
          rw [e, MeasurableSpace.comap_const]
          exact bot_le
      exact (hStm a b).comp_measurable h
    have h := dec_upper M hs hL'm i (σ := σ ω₀) (X := X ω₀) hp hA₁ hC₃ (hv0 ω₀)
      (hΨc ω₀) (hΨb ω₀) (hΨl ω₀) hPs hΔm hΔ4 hexp hσm hσ₀ hR₀
      (fun k hk ↦ hσR k (Finset.mem_Ioc.1 hk).1 ω₀) fun _ _ ↦ rfl
    refine ⟨h.1, h.2.1.trans_eq ?_, h.2.2.trans_eq ?_⟩
    · simp only [hT]
      ring
    · simp only [hT]
      ring
  -- the mean of `Φ(ω₀, P)`
  set Φbar : Fin d → Fin d → (ℤ → ShellField d) → ℝ := fun a b ω₀ ↦
    ∫ ω, Ψ ω₀ (laggedFactor M hs i ω) a b ∂μ
  have hΨent : ∀ ω₀ ω a b, |Ψ ω₀ (laggedFactor M hs i ω) a b| ≤
      v ω₀ * Real.exp ((p - 1) * matrixOperatorNorm (laggedFactor M hs i ω - 1)) :=
    fun ω₀ ω a b ↦ (abs_entry_le_matrixOperatorNorm _ a b).trans
      ((hΨb ω₀ _).trans_eq (mul_comm _ _))
  have hΨint : ∀ ω₀ a b, Integrable (fun ω ↦ Ψ ω₀ (laggedFactor M hs i ω) a b) μ :=
    fun ω₀ a b ↦ (hei.const_mul (v ω₀)).mono'
      (((hΨc ω₀).matrix_elem a b).comp_aestronglyMeasurable hPs)
      (ae_of_all _ fun ω ↦ hΨent ω₀ ω a b)
  have hΨabs : ∀ ω₀ a b, ∫ ω, |Ψ ω₀ (laggedFactor M hs i ω) a b| ∂μ ≤ v ω₀ * A₁ := by
    intro ω₀ a b
    refine (integral_mono (hΨint ω₀ a b).abs (hei.const_mul _)
      fun ω ↦ hΨent ω₀ ω a b).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left heA (hv0 ω₀)
  have hΦbarb : ∀ a b ω₀, |Φbar a b ω₀| ≤ v ω₀ * A₁ := fun a b ω₀ ↦
    abs_integral_le_integral_abs.trans (hΨabs ω₀ a b)
  have hΦbarm : ∀ a b, StronglyMeasurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
      (Φbar a b) := by
    intro a b
    have e : Φbar a b = fun ω₀ ↦ ∫ ω, Ψ ω₀ (Matrix.of (P₀ ω)) a b ∂μ := funext fun ω₀ ↦
      integral_congr_ae (hP₀e.mono fun ω hω ↦
        congrArg (fun A : Fin d → Fin d → ℝ ↦ Ψ ω₀ (Matrix.of A) a b) hω)
    rw [e]
    have h1 : @Measurable _ _ (@Prod.instMeasurableSpace _ _
        (sigmaLE M L' (cube (latticePt n i.1.2) L')) MeasurableSpace.pi)
        (sigmaLE M L' (cube (latticePt n i.1.2) L'))
        fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ x.1 :=
      @measurable_fst _ _ (sigmaLE M L' (cube (latticePt n i.1.2) L')) MeasurableSpace.pi
    have h2 : @Measurable _ _ (@Prod.instMeasurableSpace _ _
        (sigmaLE M L' (cube (latticePt n i.1.2) L')) MeasurableSpace.pi) _
        fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ P₀ x.2 :=
      hP₀m.comp (@measurable_snd _ _ (sigmaLE M L' (cube (latticePt n i.1.2) L'))
        MeasurableSpace.pi)
    have h := (hΨm a b).comp (h1.prodMk h2)
    exact @StronglyMeasurable.integral_prod_right' _ _ _
      (sigmaLE M L' (cube (latticePt n i.1.2) L')) MeasurableSpace.pi μ _ _ _ _
      h.stronglyMeasurable
  have hΦbarae : ∀ a b, AEStronglyMeasurable (Φbar a b) μ := fun a b ↦
    (NullMeasurable.aemeasurable ((hΦbarm a b).measurable.mono
      (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _) le_rfl)).aestronglyMeasurable
  -- the integrability on the product
  have hM1i : Integrable M1 (μ.prod μ) := by
    refine (integrable_prod_iff hM1m).2 ⟨hupper.mono fun _ h ↦ h.1, ?_⟩
    refine ((hvT.const_mul A₁).const_mul ((d : ℝ) ^ 2)).mono'
      hM1m.norm.integral_prod_right' (hupper.mono fun ω₀ h ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h.2.2
  have hM2s : ∀ ω₀, Integrable (fun ω ↦ M2 (ω₀, ω)) μ ∧
      ∫ ω, M2 (ω₀, ω) ∂μ = ∑ a, ∑ b, Φbar a b ω₀ * (X ω₀ a b - ES a b) := by
    intro ω₀
    have hi : ∀ a b, Integrable (fun ω ↦
        Ψ ω₀ (laggedFactor M hs i ω) a b * (X ω₀ a b - ES a b)) μ :=
      fun a b ↦ (hΨint ω₀ a b).mul_const _
    have e : (fun ω ↦ M2 (ω₀, ω)) = fun ω ↦ ∑ a, ∑ b,
        Ψ ω₀ (laggedFactor M hs i ω) a b * (X ω₀ a b - ES a b) :=
      funext fun ω ↦ congrFun hM2e (ω₀, ω)
    have hi' : ∀ a, Integrable (fun ω ↦ ∑ b,
        Ψ ω₀ (laggedFactor M hs i ω) a b * (X ω₀ a b - ES a b)) μ :=
      fun a ↦ integrable_finsetSum _ fun b _ ↦ hi a b
    rw [e]
    refine ⟨integrable_finsetSum _ fun a _ ↦ hi' a, ?_⟩
    rw [integral_finsetSum _ fun a _ ↦ hi' a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hi a b]
    exact Finset.sum_congr rfl fun b _ ↦ integral_mul_const _ _
  have hvXab : ∀ a b (c : ℝ), Integrable (fun ω₀ ↦ v ω₀ * |X ω₀ a b - c|) μ := by
    intro a b c
    refine (hvX.add (hvi.mul_const |c|)).mono'
      (hvi.aestronglyMeasurable.mul
        (((hXm a b).sub_const c).norm.aestronglyMeasurable)) (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hv0 ω₀) (abs_nonneg _)), Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_entry_le_matrixOperatorNorm (X ω₀) a b) le_rfl)) (hv0 ω₀)
  have hM2b : ∀ ω₀, ∫ ω, ‖M2 (ω₀, ω)‖ ∂μ ≤ ∑ a, ∑ b, A₁ * (v ω₀ * |X ω₀ a b - ES a b|) := by
    intro ω₀
    have hi : ∀ a b, Integrable (fun ω ↦
        |Ψ ω₀ (laggedFactor M hs i ω) a b| * |X ω₀ a b - ES a b|) μ :=
      fun a b ↦ (hΨint ω₀ a b).abs.mul_const _
    have hi' : ∀ a, Integrable (fun ω ↦ ∑ b,
        |Ψ ω₀ (laggedFactor M hs i ω) a b| * |X ω₀ a b - ES a b|) μ :=
      fun a ↦ integrable_finsetSum _ fun b _ ↦ hi a b
    have hall : Integrable (fun ω ↦ ∑ a, ∑ b,
        |Ψ ω₀ (laggedFactor M hs i ω) a b| * |X ω₀ a b - ES a b|) μ :=
      integrable_finsetSum _ fun a _ ↦ hi' a
    refine (integral_mono (hM2s ω₀).1.norm hall fun ω ↦ ?_).trans ?_
    · rw [congrFun hM2e (ω₀, ω), Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ (abs_mul _ _).le))
    · rw [integral_finsetSum _ fun a _ ↦ hi' a]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hi a b]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [integral_mul_const, show A₁ * (v ω₀ * |X ω₀ a b - ES a b|) =
        v ω₀ * A₁ * |X ω₀ a b - ES a b| by ring]
      exact mul_le_mul_of_nonneg_right (hΨabs ω₀ a b) (abs_nonneg _)
  have hbd2 : Integrable (fun ω₀ ↦ ∑ a, ∑ b, A₁ * (v ω₀ * |X ω₀ a b - ES a b|)) μ :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hvXab a b _).const_mul _
  have hM2i : Integrable M2 (μ.prod μ) := by
    refine (integrable_prod_iff hM2m).2 ⟨ae_of_all _ fun ω₀ ↦ (hM2s ω₀).1, ?_⟩
    refine hbd2.mono' hM2m.norm.integral_prod_right' (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hM2b ω₀
  -- the lower shells
  have hind : Indep (sigmaLE M L' (cube (latticePt n i.1.2) L')) (farSigma M i) μ :=
    indep_sigmaLE M hM.2.2 L' (cube_isDomain _ _).1.measurableSet hΞm
      fun x hx x' hx' ↦ by
        have h := hdist x' hx' x hx
        have hneg : vecNorm (x - x') = vecNorm (x' - x) := by
          rw [← neg_sub]
          unfold Homogenization.Book.Ch02.vecNorm
          rw [WithLp.toLp_neg, norm_neg]
        rwa [hneg]
  have hlower : ∀ a b, Integrable (fun ω₀ ↦ Φbar a b ω₀ * (X ω₀ a b - ES a b)) μ ∧
      |∫ ω₀, Φbar a b ω₀ * (X ω₀ a b - ES a b) ∂μ| ≤
        A₁ * (∫ ω, v ω * D ω ∂μ + (∫ ω, v ω ∂μ) * ∫ ω, D ω ∂μ) := by
    intro a b
    set c : ℝ := ∫ ω, Xt ω a b ∂μ with hcdef
    set c' : ℝ := ES a b - c with hc'def
    have hc' : c' = ∫ ω, (X ω - Xt ω) a b ∂μ := by
      rw [hc'def, ← hXint, hcdef, ← integral_sub (hXi a b) (hXtμ a b)]
      rfl
    have hc'le : |c'| ≤ ∫ ω, D ω ∂μ := by
      rw [hc']
      exact abs_integral_le_integral_abs.trans (integral_mono (hXD a b).abs hDi
        fun ω ↦ abs_entry_le_matrixOperatorNorm (X ω - Xt ω) a b)
    have hΦX : Integrable (fun ω₀ ↦ Φbar a b ω₀ * (X ω₀ a b - ES a b)) μ := by
      refine ((hvXab a b (ES a b)).const_mul A₁).mono'
        ((hΦbarae a b).mul ((hXm a b).sub_const _).aestronglyMeasurable)
        (ae_of_all _ fun ω₀ ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        show A₁ * (v ω₀ * |X ω₀ a b - ES a b|) =
          v ω₀ * A₁ * |X ω₀ a b - ES a b| by ring]
      exact mul_le_mul_of_nonneg_right (hΦbarb a b ω₀) (abs_nonneg _)
    refine ⟨hΦX, ?_⟩
    have hsm : ∀ ω₀, |Φbar a b ω₀ * ((X ω₀ - Xt ω₀) a b - c')| ≤
        A₁ * (v ω₀ * D ω₀) + A₁ * (v ω₀ * ∫ ω, D ω ∂μ) := by
      intro ω₀
      rw [abs_mul, ← mul_add, ← mul_add, show A₁ * (v ω₀ * (D ω₀ + ∫ ω, D ω ∂μ)) =
        v ω₀ * A₁ * (D ω₀ + ∫ ω, D ω ∂μ) by ring]
      exact mul_le_mul (hΦbarb a b ω₀) ((abs_sub _ _).trans (add_le_add
        (abs_entry_le_matrixOperatorNorm (X ω₀ - Xt ω₀) a b) hc'le)) (abs_nonneg _)
        (mul_nonneg (hv0 ω₀) hA0)
    have hbi : Integrable (fun ω₀ ↦ A₁ * (v ω₀ * D ω₀) +
        A₁ * (v ω₀ * ∫ ω, D ω ∂μ)) μ :=
      (hvD.const_mul _).add ((hvi.mul_const _).const_mul _)
    have h1 : Integrable (fun ω₀ ↦ Φbar a b ω₀ * ((X ω₀ - Xt ω₀) a b - c')) μ :=
      hbi.mono' ((hΦbarae a b).mul
        ((hXD a b).aestronglyMeasurable.sub aestronglyMeasurable_const))
        (ae_of_all _ hsm)
    have h2 : Integrable (fun ω₀ ↦ Φbar a b ω₀ * (Xt ω₀ a b - c)) μ := by
      refine (hΦX.sub h1).congr (ae_of_all _ fun ω₀ ↦ ?_)
      simp only [Pi.sub_apply, Matrix.sub_apply, hc'def]
      ring
    have h0 : ∫ ω₀, Φbar a b ω₀ * (Xt ω₀ a b - c) ∂μ = 0 := by
      have hfun : IndepFun (Φbar a b) (fun ω ↦ Xt ω a b - c) μ := by
        rw [IndepFun_iff_Indep]
        have hXtc : Measurable[farSigma M i] fun ω ↦ Xt ω a b - c := (hXtab a b).sub_const _
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hXtc.comap_le)
          (hΦbarm a b).measurable.comap_le
      rw [hfun.integral_fun_mul_eq_mul_integral (hΦbarae a b)
        ((hXtae a b).sub_const c).aestronglyMeasurable,
        integral_sub (hXtμ a b) (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self, mul_zero]
    have hsplit : ∫ ω₀, Φbar a b ω₀ * (X ω₀ a b - ES a b) ∂μ =
        ∫ ω₀, Φbar a b ω₀ * ((X ω₀ - Xt ω₀) a b - c') ∂μ := by
      rw [← add_zero (∫ ω₀, Φbar a b ω₀ * ((X ω₀ - Xt ω₀) a b - c') ∂μ), ← h0,
        ← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
      simp only [Matrix.sub_apply, hc'def]
      ring
    rw [hsplit]
    refine abs_integral_le_integral_abs.trans ((integral_mono h1.abs hbi hsm).trans_eq ?_)
    rw [integral_add (hvD.const_mul _) ((hvi.mul_const _).const_mul _),
      integral_const_mul, integral_const_mul, integral_mul_const, ← mul_add]
  -- conclusion
  have hQpair : Integrable (fun x ↦ Q (decMerge (Set.Iic L')ᶜ x)) (μ.prod μ) :=
    (hM1i.add hM2i).congr (hQm.mono fun x hx ↦ hx.symm)
  have hQae : AEStronglyMeasurable Q μ := by
    have hΨP1 : ∀ a b, AEMeasurable (fun ω ↦ Φ ω (laggedFactor M hs i ω) a b) μ := by
      intro a b
      have h : Measurable[completedSigma M] fun ω ↦ Ψ ω (Matrix.of (P₀ ω)) a b := by
        have h1 : @Measurable _ _ (completedSigma M)
            (sigmaLE M L' (cube (latticePt n i.1.2) L')) fun ω ↦ ω :=
          fun t ht ↦ AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _ t ht
        have h2 : Measurable[completedSigma M] P₀ :=
          hP₀m.mono (AnomalousScaling.Root.pi_le_completedSigma M) le_rfl
        exact (hΨm a b).comp (h1.prodMk h2)
      refine (NullMeasurable.aemeasurable (μ := μ) h).congr ?_
      filter_upwards [hΨe, hP₀e] with ω h1 h2
      rw [← h1]
      exact congrArg (fun A : Fin d → Fin d → ℝ ↦ Ψ ω (Matrix.of A) a b) h2.symm
    have e : Q = fun ω ↦ ∑ a, ∑ b, Φ ω (laggedFactor M hs i ω) a b *
        (coarseSlope M hs i ω a b - ES a b) := funext fun ω ↦ dec_matInner_eq _ _
    rw [e]
    exact (Finset.aemeasurable_fun_sum _ fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦
      (hΨP1 a b).mul ((hSigμ a b).aemeasurable.sub_const _)).aestronglyMeasurable
  have hQi : Integrable Q μ := by
    rw [← hq.map_eq]
    exact (integrable_map_measure (by rwa [hq.map_eq]) hq.measurable.aemeasurable).2 hQpair
  refine ⟨hQi, ?_, ?_⟩
  swap
  · -- the `L¹` bound, which does not see `Φ`
    have hq' := integral_map (f := fun ω ↦ |Q ω|) hq.measurable.aemeasurable
      (by rw [hq.map_eq]; exact hQae.norm)
    rw [hq.map_eq] at hq'
    have h1 : ∫ x, ‖M1 x‖ ∂μ.prod μ ≤ ∫ ω₀, (d : ℝ) ^ 2 * (A₁ * (v ω₀ * T ω₀)) ∂μ := by
      rw [integral_prod _ hM1i.norm]
      exact integral_mono_ae hM1i.norm.integral_prod_left
        ((hvT.const_mul A₁).const_mul ((d : ℝ) ^ 2)) (hupper.mono fun _ h ↦ h.2.2)
    have h2 : ∫ x, ‖M2 x‖ ∂μ.prod μ ≤ ∫ ω₀, ∑ a, ∑ b, A₁ * (v ω₀ * |X ω₀ a b - ES a b|) ∂μ := by
      rw [integral_prod _ hM2i.norm]
      exact integral_mono hM2i.norm.integral_prod_left hbd2 hM2b
    calc ∫ ω, |Q ω| ∂μ = ∫ x, |Q (decMerge (Set.Iic L')ᶜ x)| ∂μ.prod μ := hq'
      _ ≤ ∫ x, (‖M1 x‖ + ‖M2 x‖) ∂μ.prod μ :=
        integral_mono_ae hQpair.abs (hM1i.norm.add hM2i.norm) (hQm.mono fun x hx ↦
          (congrArg abs hx).le.trans (abs_add_le (M1 x) (M2 x)))
      _ = ∫ x, ‖M1 x‖ ∂μ.prod μ + ∫ x, ‖M2 x‖ ∂μ.prod μ := integral_add hM1i.norm hM2i.norm
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by
        have e1 : ∫ ω₀, (d : ℝ) ^ 2 * (A₁ * (v ω₀ * T ω₀)) ∂μ =
            A₁ * ((d : ℝ) ^ 2 * ∫ ω, v ω * T ω ∂μ) := by
          rw [integral_const_mul, integral_const_mul]
          ring
        have e2 : ∫ ω₀, ∑ a, ∑ b, A₁ * (v ω₀ * |X ω₀ a b - ES a b|) ∂μ =
            A₁ * ∑ a, ∑ b, ∫ ω, v ω * |X ω a b - ES a b| ∂μ := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            (hvXab a b (ES a b)).const_mul A₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ (hvXab a b (ES a b)).const_mul A₁, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
        rw [e1, e2, mul_add]
  have hT1 : Integrable (fun ω₀ ↦ ∫ ω, M1 (ω₀, ω) ∂μ) μ := hM1i.integral_prod_left
  have hQint : ∫ ω, Q ω ∂μ =
      (∫ ω₀, ∫ ω, M1 (ω₀, ω) ∂μ ∂μ) + ∫ ω₀, ∫ ω, M2 (ω₀, ω) ∂μ ∂μ := by
    conv_lhs => rw [← hq.map_eq]
    rw [integral_map hq.measurable.aemeasurable (by rwa [hq.map_eq]), integral_congr_ae hQm,
      integral_add hM1i hM2i, integral_prod _ hM1i, integral_prod _ hM2i]
  rw [hQint]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_le_integral_abs.trans ((integral_mono_ae hT1.abs
      ((hvT.const_mul (p * (A₁ * C₃ * Real.sqrt γ))).const_mul ((d : ℝ) ^ 2))
      (hupper.mono fun _ h ↦ h.2.1)).trans_eq ?_)
    rw [integral_const_mul, integral_const_mul]
  · have e : (fun ω₀ ↦ ∫ ω, M2 (ω₀, ω) ∂μ) =
        fun ω₀ ↦ ∑ a, ∑ b, Φbar a b ω₀ * (X ω₀ a b - ES a b) :=
      funext fun ω₀ ↦ (hM2s ω₀).2
    have hi' : ∀ a, Integrable (fun ω₀ ↦ ∑ b, Φbar a b ω₀ * (X ω₀ a b - ES a b)) μ :=
      fun a ↦ integrable_finsetSum _ fun b _ ↦ (hlower a b).1
    have hcard : ∀ c : ℝ, ∑ _a : Fin d, ∑ _b : Fin d, c = (d : ℝ) ^ 2 * c := fun c ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e, integral_finsetSum _ fun a _ ↦ hi' a, ← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [integral_finsetSum _ fun b _ ↦ (hlower a b).1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ ↦ (hlower a b).2)

end AnomalousScaling.FirstOrder
