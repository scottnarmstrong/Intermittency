module

public import QuenchedIntermittency.Separation.CameronMartin.Shift
public import QuenchedIntermittency.Separation.CameronMartin.Field
import Mathlib.Probability.Independence.Integration
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellCoord
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellShift

/-! # The Cameron–Martin field and the shifted shells (`08-separation.tex:46, 126`)

`X` is an element of the Gaussian space of the shell `g_0`, whose law is `μ_0`.  Its covariance
field
`f(x) = E[g_0(x) X]` is a shell field (`qicm_exists_field`).  The sum of the shifts
`F_k = c 3^{γk} f(3^{-k}·)` over a finite set `J` of shells is the covariance sequence of an element
of the Gaussian space of all shells with second moment `c² |J| E[X²]`
(`qicm_exists_shellShift`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The shifts have the support of `f`, dilated by `3^k`. -/
theorem qicm_shellShift_apply (γ : ℝ) (f : ShellField d) (c : ℝ) (J : Finset ℤ) (k : ℤ)
    (x : Vec d) :
    qicm_shellShift γ f c J k x
      = if k ∈ J then c • (3 : ℝ) ^ (γ * k) • f (((3 : ℝ) ^ k)⁻¹ • x) else 0 := by
  unfold qicm_shellShift
  split_ifs <;> rfl

/-- **The Cameron–Martin field.** For `X ∈ L²` of the law of `j_0` there is a shell field
`f(x) = E[j_0(x) X]` with `|f| + |∇f| + |∇²f| ≤ C ‖X‖_{L²}` everywhere, `C` universal. -/
theorem qicm_exists_field :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (X : ShellField d → ℝ),
      MemLp X 2 (ShellField.zeroShellLaw M.P).toMeasure →
      ∃ f : ShellField d,
        (∀ x i j, f x i j = ∫ g, g x i j * X g ∂(ShellField.zeroShellLaw M.P).toMeasure) ∧
        ∀ x, shellWeight 0 f x
          ≤ C * Real.sqrt (∫ g, X g ^ 2 ∂(ShellField.zeroShellLaw M.P).toMeasure) := by
  obtain ⟨C, hC, h⟩ := qicm_exists_covField
  refine ⟨C, hC, fun d M X hX ↦ ?_⟩
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure
      (ShellField.zeroShellLaw M.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
  have hint : ∀ φ : ShellField d → ℝ, AEStronglyMeasurable φ
      (ShellField.zeroShellLaw M.P).toMeasure →
      ∫ g, φ g ∂(ShellField.zeroShellLaw M.P).toMeasure = ∫ ω, φ (ω 0) ∂M.P.toMeasure :=
    fun φ hφ ↦ by
      rw [← hmp.map_eq] at hφ ⊢
      exact integral_map hmp.aemeasurable hφ
  obtain ⟨f, hf, -, -, hw⟩ := h d M 0 (fun ω ↦ X (ω 0)) (hX.comp_measurePreserving hmp)
  refine ⟨f, fun x i j ↦ ?_, fun x ↦ ?_⟩
  · rw [hf]
    exact (hint _ ((ShellField.measurable_eval_entry x i j).aestronglyMeasurable.mul
      hX.aestronglyMeasurable)).symm
  · have h2 := hint _ (hX.aestronglyMeasurable.pow 2)
    simp only [Pi.pow_apply] at h2
    rw [h2]
    simpa using hw x

/-- The Cameron–Martin field of `X` vanishes at distance `√d` from `U` if `X` depends only on the
values of the shell on `U`. -/
theorem qicm_field_eq_zero (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {U : Set (Vec d)} (hU : MeasurableSet U) {X : ShellField d → ℝ}
    (hX : Measurable[⨆ y ∈ U, MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance] X)
    {f : ShellField d}
    (hf : ∀ x i j, f x i j = ∫ g, g x i j * X g ∂(ShellField.zeroShellLaw M.P).toMeasure)
    {x : Vec d} (hx : ∀ y ∈ U, Real.sqrt d ≤ vecNorm (x - y)) : f x = 0 := by
  have h0 : Measurable[⨆ y ∈ U, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance, ⨆ y ∈ U,
      MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance]
      fun ω : ℤ → ShellField d ↦ ω 0 := by
    refine Measurable.of_comap_le ?_
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  have hXm : Measurable X := hX.mono (iSup₂_le fun y _ ↦
    (ShellField.measurable_eval y).comap_le) le_rfl
  ext i j
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure
      (ShellField.zeroShellLaw M.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
  have hint : AEStronglyMeasurable (fun g : ShellField d ↦ g x i j * X g)
      (Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure) :=
    (ShellField.measurable_eval_entry x i j).aestronglyMeasurable.mul hXm.aestronglyMeasurable
  rw [hf, ← hmp.map_eq, integral_map hmp.aemeasurable hint]
  exact qicm_integral_shell_mul_eq_zero M hM hU (hX.comp h0) hx i j

/-- **The shifts of several shells.** For `X` in the Gaussian space of the shell `0`, with
covariance field `f`, the sequence `F_k = c 3^{γk} f(3^{-k}·) 1_{k ∈ J}` is the covariance
sequence of an
element `Y` of the Gaussian space of all shells, with `E[Y²] = c² |J| E[X²]`. -/
theorem qicm_exists_shellShift (Mg : ABKModel d)
    (hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure) {X : ShellField d → ℝ}
    (hX : MemLp X 2 (ShellField.zeroShellLaw Mg.P).toMeasure)
    (hXg : hX.toLp X
      ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure)
    {f : ShellField d}
    (hf : ∀ x i j, f x i j = ∫ g, g x i j * X g ∂(ShellField.zeroShellLaw Mg.P).toMeasure)
    (c : ℝ) (J : Finset ℤ) :
    ∃ (Y : (ℤ → ShellField d) → ℝ) (hY : MemLp Y 2 Mg.P.toMeasure),
      hY.toLp Y ∈ qicm_gaussianSpace qicm_coord Mg.P.toMeasure ∧
      (∫ ω, Y ω ^ 2 ∂Mg.P.toMeasure)
        = c ^ 2 * J.card * ∫ g, X g ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure ∧
      ∀ k x i j, qicm_shellShift Mg.gamma f c J k x i j
        = ∫ ω, ω k x i j * Y ω ∂Mg.P.toMeasure := by
  set P := Mg.P.toMeasure with hP
  set μ₀ := (ShellField.zeroShellLaw Mg.P).toMeasure with hμ₀
  have : IsProbabilityMeasure μ₀ := by rw [hμ₀]; infer_instance
  set a : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (Mg.gamma * k) with ha
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (Real.rpow_pos_of_pos three_pos _).ne'
  set S : ℤ → ShellField d → ShellField d := ShellField.triadicScale Mg.gamma with hS
  set T : ℤ → ShellField d → ShellField d :=
    fun k ↦ ShellField.rescale (a k)⁻¹ ((3 : ℝ) ^ k) with hT
  have hSa : ∀ k (g : ShellField d) x, S k g x = a k • g (((3 : ℝ) ^ k)⁻¹ • x) :=
    fun _ _ _ ↦ rfl
  have hTa : ∀ k (g : ShellField d) x, T k g x = (a k)⁻¹ • g ((3 : ℝ) ^ k • x) :=
    fun _ _ _ ↦ rfl
  have h3 : ∀ k : ℤ, (3 : ℝ) ^ k ≠ 0 := fun k ↦ zpow_ne_zero k three_ne_zero
  have hTS : ∀ k g, T k (S k g) = g := fun k g ↦ ShellField.ext fun x ↦ by
    rw [hTa, hSa, inv_smul_smul₀ (ha0 k), inv_smul_smul₀ (h3 k)]
  have hST : ∀ k g, S k (T k g) = g := fun k g ↦ ShellField.ext fun x ↦ by
    rw [hSa, hTa, smul_inv_smul₀ (ha0 k), smul_inv_smul₀ (h3 k)]
  have hSm : ∀ k, Measurable (S k) := fun k ↦ ShellField.measurable_triadicScale _ _
  have hTm : ∀ k, Measurable (T k) := fun k ↦ (ShellField.continuous_rescale _ _).measurable
  -- the rescaled shell `k` has the law of the shell `0`
  have hmp : ∀ k, MeasurePreserving (fun ω : ℤ → ShellField d ↦ T k (ω k)) P μ₀ := by
    intro k
    have hm : Measurable fun ω : ℤ → ShellField d ↦ T k (ω k) :=
      (hTm k).comp (measurable_pi_apply k)
    have hk : P.map (fun ω ↦ ω k) = μ₀.map (S k) :=
      congrArg ProbabilityMeasure.toMeasure (Mg.shellPrefix.marginal_scaling k)
    refine ⟨hm, ?_⟩
    change P.map (T k ∘ fun ω ↦ ω k) = μ₀
    rw [← Measure.map_map (hTm k) (measurable_pi_apply k), hk, Measure.map_map (hTm k) (hSm k),
      show T k ∘ S k = id from funext (hTS k), Measure.map_id]
  set Z : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦ X (T k (ω k)) with hZ
  have hZm : ∀ k, MemLp (Z k) 2 P := fun k ↦ hX.comp_measurePreserving (hmp k)
  -- `Z k` lies in the Gaussian space of all shells
  have hZg : ∀ k, (hZm k).toLp (Z k) ∈ qicm_gaussianSpace qicm_coord P := by
    intro k
    let Φ : Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 P :=
      (Lp.compMeasurePreservingₗᵢ ℝ _ (hmp k)).toContinuousLinearMap
    have hΦ : Φ (hX.toLp X) = (hZm k).toLp (Z k) := Lp.toLp_compMeasurePreserving hX (hmp k)
    have hmaps : Set.MapsTo Φ (qicm_gaussianSpace qicm_shellCoord μ₀)
        (qicm_gaussianSpace qicm_coord P) := by
      refine Set.MapsTo.closure_left (fun W hW ↦ ?_) Φ.continuous
        (Submodule.isClosed_topologicalClosure _)
      refine (Submodule.span_le (p := (qicm_gaussianSpace qicm_coord P).comap Φ.toLinearMap)).2
        (fun V hV ↦ ?_) hW
      obtain ⟨t, ht⟩ := hV
      have hmem : MemLp (qicm_coord (k, (3 : ℝ) ^ k • t.1, t.2)) 2 P :=
        (hg.1.hasGaussianLaw_eval _).memLp_two
      have e : Φ V = (a k)⁻¹ • hmem.toLp _ := by
        refine Lp.ext ?_
        have e1 : (Φ V : (ℤ → ShellField d) → ℝ) =ᵐ[P]
            fun ω ↦ V (T k (ω k)) := Lp.coeFn_compMeasurePreserving V (hmp k)
        filter_upwards [e1, (hmp k).quasiMeasurePreserving.ae_eq_comp ht,
          Lp.coeFn_smul (a k)⁻¹ (hmem.toLp _), hmem.coeFn_toLp] with ω h1 h2 h4 h5
        rw [h1, h4, Pi.smul_apply, h5]
        refine h2.trans ?_
        change (T k (ω k)) t.1 t.2.1 t.2.2 = _
        rw [hTa]
        rfl
      change Φ V ∈ qicm_gaussianSpace qicm_coord P
      rw [e]
      exact Submodule.smul_mem _ _ (qicm_toLp_mem_gaussianSpace hmem)
    exact hΦ ▸ hmaps hXg
  set Y : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ k ∈ J, c * Z k ω with hYdef
  have hY : MemLp Y 2 P := memLp_finsetSum J fun k _ ↦ (hZm k).const_mul c
  have hindT : iIndepFun (fun k (ω : ℤ → ShellField d) ↦ T k (ω k)) P :=
    Mg.shellPrefix.independent.comp T hTm
  have hZint : ∀ k, ∫ ω, Z k ω ∂P = ∫ g, X g ∂μ₀ := fun k ↦ by
    have h := hX.aestronglyMeasurable
    rw [← (hmp k).map_eq] at h ⊢
    exact (integral_map (hmp k).aemeasurable h).symm
  have hX0 : ∫ g, X g ∂μ₀ = 0 := by
    have hco : IsGaussianProcess qicm_shellCoord μ₀ := by
      have hmp0 : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) P μ₀ :=
        ⟨measurable_pi_apply 0, rfl⟩
      refine ⟨fun I ↦ ?_⟩
      have hm : Measurable fun g : ShellField d ↦ I.restrict (qicm_shellCoord · g) :=
        (Finset.measurable_restrict I).comp
          (Measurable.of_eval fun t ↦ ShellField.measurable_eval_entry _ _ _)
      refine { aemeasurable := hm.aemeasurable, isGaussian_map := ?_ }
      have h := ((hg.1.comp_right fun t : Vec d × Fin d × Fin d ↦ ((0 : ℤ), t)).hasGaussianLaw
        I).isGaussian_map
      rw [← hmp0.map_eq, Measure.map_map hm hmp0.measurable]
      exact h
    have hco0 : ∀ t : Vec d × Fin d × Fin d, ∫ g, qicm_shellCoord t g ∂μ₀ = 0 := fun t ↦ by
      have hm : Measurable (qicm_shellCoord t) := ShellField.measurable_eval_entry _ _ _
      rw [hμ₀]
      exact (integral_map (measurable_pi_apply 0).aemeasurable
        hm.aestronglyMeasurable).trans (hg.2 (0, t))
    have h := (qicm_hasLaw_of_mem_gaussianSpace hco hco0 hXg).integral_eq
    rw [integral_id_gaussianReal] at h
    exact (integral_congr_ae hX.coeFn_toLp).symm.trans h
  refine ⟨Y, hY, ?_, ?_, fun k x i j ↦ ?_⟩
  · exact qicm_toLp_sum_mem_gaussianSpace J (fun _ ↦ c) hZm (fun k _ ↦ hZg k) hY fun _ ↦ rfl
  · have hZZ : ∀ k ∈ J, ∀ l ∈ J,
        ∫ ω, (c * Z k ω) * (c * Z l ω) ∂P = if k = l then c ^ 2 * ∫ g, X g ^ 2 ∂μ₀ else 0 := by
      intro k _ l _
      simp_rw [mul_mul_mul_comm c, integral_const_mul, ← pow_two]
      split_ifs with hkl
      · subst hkl
        have h := hX.aestronglyMeasurable.pow 2
        rw [← (hmp k).map_eq] at h
        simp_rw [← pow_two]
        congr 1
        conv_rhs => rw [← (hmp k).map_eq]
        exact (integral_map (hmp k).aemeasurable h).symm
      · have hXa : AEMeasurable X (P.map fun ω ↦ T k (ω k)) := by
          rw [(hmp k).map_eq]; exact hX.aemeasurable
        have hXb : AEMeasurable X (P.map fun ω ↦ T l (ω l)) := by
          rw [(hmp l).map_eq]; exact hX.aemeasurable
        have hi : IndepFun (Z k) (Z l) P :=
          (hindT.indepFun hkl).comp₀ (hmp k).aemeasurable (hmp l).aemeasurable hXa hXb
        rw [hi.integral_fun_mul_eq_mul_integral (hZm k).aestronglyMeasurable
          (hZm l).aestronglyMeasurable, hZint, hX0, zero_mul, mul_zero]
    have hint : ∀ k l, Integrable (fun ω ↦ (c * Z k ω) * (c * Z l ω)) P := fun k l ↦
      ((hZm k).const_mul c).integrable_mul ((hZm l).const_mul c)
    simp_rw [hYdef, pow_two (Finset.sum _ _), Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [integral_finsetSum _ fun l _ ↦ hint k l, Finset.sum_congr rfl fun l hl ↦ hZZ k hk l hl,
        Finset.sum_ite_eq J k, ite_eq_left hk]]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  · have hcoord : MemLp (qicm_coord (k, x, i, j)) 2 P := (hg.1.hasGaussianLaw_eval _).memLp_two
    have hterm : ∀ l, ∫ ω, qicm_coord (k, x, i, j) ω * Z l ω ∂P
        = if k = l then a k * f (((3 : ℝ) ^ k)⁻¹ • x) i j else 0 := by
      intro l
      split_ifs with hkl
      · subst hkl
        have hm : AEStronglyMeasurable (fun g ↦ (S k g) x i j * X g) μ₀ :=
          ((ShellField.measurable_eval_entry x i j).comp (hSm k)).aestronglyMeasurable.mul
            hX.aestronglyMeasurable
        have h1 : ∫ ω, qicm_coord (k, x, i, j) ω * Z k ω ∂P = ∫ g, (S k g) x i j * X g ∂μ₀ := by
          have h := hm
          rw [← (hmp k).map_eq] at h
          conv_rhs => rw [← (hmp k).map_eq]
          refine Eq.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
            (integral_map (hmp k).aemeasurable h).symm
          rw [hST]
          rfl
        have h2 : ∀ g : ShellField d, (S k g) x i j * X g
            = a k * (g (((3 : ℝ) ^ k)⁻¹ • x) i j * X g) := fun g ↦ by
          change a k * g (((3 : ℝ) ^ k)⁻¹ • x) i j * X g = _
          ring
        rw [h1, hf]
        simp_rw [h2]
        rw [integral_const_mul]
      · have hi : IndepFun (qicm_coord (k, x, i, j)) (Z l) P := by
          have hXb : AEMeasurable X (P.map fun ω ↦ T l (ω l)) := by
            rw [(hmp l).map_eq]; exact hX.aemeasurable
          have h := (Mg.shellPrefix.independent.indepFun hkl).comp
            (ShellField.measurable_eval_entry x i j) (hTm l)
          exact h.comp₀ ((ShellField.measurable_eval_entry x i j).comp
            (measurable_pi_apply k)).aemeasurable (hmp l).aemeasurable aemeasurable_id hXb
        rw [hi.integral_fun_mul_eq_mul_integral hcoord.aestronglyMeasurable
          (hZm l).aestronglyMeasurable, hg.2, zero_mul]
    change qicm_shellShift Mg.gamma f c J k x i j = ∫ ω, qicm_coord (k, x, i, j) ω * Y ω ∂P
    have hint : ∀ l, Integrable (fun ω ↦ qicm_coord (k, x, i, j) ω * (c * Z l ω)) P :=
      fun l ↦ hcoord.integrable_mul ((hZm l).const_mul c)
    simp_rw [hYdef, Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hint l]
    simp_rw [mul_left_comm _ c, integral_const_mul, hterm, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq J k, qicm_shellShift_apply]
    split_ifs <;> rfl

end QuenchedIntermittency.Separation
