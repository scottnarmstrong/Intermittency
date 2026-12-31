module
public import QuenchedIntermittencyChallenges.Bridge.Defs
import AnomalousScaling.Exports.LagrangianP2Exit
import AnomalousScaling.Model.Core.Facts
public import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

/-! ### B1. The carriers: `Shell d ≃ᵐ ShellField d`, `Env d ≃ᵐ (ℤ → ShellField d)` -/

open Algsuperdiff.Frozen.Assumptions (ShellAmbient)
open Topology

/-- The carriers are the same measurable space. -/
def shellEquiv : Shell d ≃ᵐ ShellField d where
  toFun := toShellField
  invFun j := ⟨fun x ↦ j x, ShellField.contDiff_two j, ShellField.skew j⟩
  left_inv _ := rfl
  right_inv _ := ShellField.ext fun _ ↦ rfl
  measurable_toFun := SpontaneousStochasticity.Shell.measurable_shellField_iff_eval.2 fun x ↦ measurable_shell_eval x
  measurable_invFun := measurable_to_shell fun x ↦ ShellField.measurable_eval x

theorem shellEquiv_apply (j : Shell d) (x : Vec d) : shellEquiv j x = j.1 x := rfl

/-- The sample spaces are the same measurable space. -/
def envEquiv : Env d ≃ᵐ (ℤ → ShellField d) := MeasurableEquiv.piCongrRight fun _ ↦ shellEquiv

theorem envEquiv_apply (ω : Env d) (k : ℤ) (x : Vec d) : envEquiv ω k x = (ω k).1 x := rfl

/-! ### B2. The model: a compact law is a library law -/

variable {P : Measure (Env d)} {γ cstar ν : ℝ}

/-- The law of the library model. -/
def libLaw (hP : IsShellModel P γ cstar) : ProbabilityMeasure (ℤ → ShellField d) :=
  ⟨P.map envEquiv, by
    have := hP.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff envEquiv.measurable.aemeasurable).2 inferInstance⟩

theorem law_eq {P : Measure (Env d)} {F G : Env d → ShellField d} (hF : Measurable F) (hG : Measurable G)
    (h : SameLaw P (fun ω ↦ (shellEquiv.symm (F ω)).1) fun ω ↦ (shellEquiv.symm (G ω)).1) :
    P.map F = P.map G := by
  have h' := congrArg (Measure.map shellEquiv)
    (map_eq_of_sameLaw (shellEquiv.symm.measurable.comp hF) (shellEquiv.symm.measurable.comp hG) h)
  have key {H : Env d → ShellField d} (hH : Measurable H) :
      (P.map (shellEquiv.symm ∘ H)).map shellEquiv = P.map H := by
    rw [Measure.map_map shellEquiv.measurable (shellEquiv.symm.measurable.comp hH)]
    exact congrArg (Measure.map · P) (funext fun _ ↦ shellEquiv.apply_symm_apply _)
  exact (key hF).symm.trans (h'.trans (key hG))

theorem law_eq_seq {P : Measure (Env d)} {F G : Env d → ℤ → ShellField d} (hF : Measurable F)
    (hG : Measurable G) (h : SameLawSeq P (fun ω k ↦ (shellEquiv.symm (F ω k)).1)
      fun ω k ↦ (shellEquiv.symm (G ω k)).1) : P.map F = P.map G := by
  have h' := congrArg (Measure.map envEquiv) (map_eq_of_sameLawSeq
    (envEquiv.symm.measurable.comp hF) (envEquiv.symm.measurable.comp hG) h)
  have key {H : Env d → ℤ → ShellField d} (hH : Measurable H) :
      (P.map (envEquiv.symm ∘ H)).map envEquiv = P.map H := by
    rw [Measure.map_map envEquiv.measurable (envEquiv.symm.measurable.comp hH)]
    exact congrArg (Measure.map · P) (funext fun _ ↦ envEquiv.apply_symm_apply _)
  exact (key hF).symm.trans (h'.trans (key hG))

/-- The library's law of the `k`-th shell. -/
theorem toMeasure_shellMarginalLaw (hP : IsShellModel P γ cstar) (k : ℤ) :
    (ShellField.shellMarginalLaw (libLaw hP) k).toMeasure = P.map fun ω ↦ shellEquiv (ω k) :=
  Measure.map_map (measurable_pi_apply k) envEquiv.measurable

theorem libLaw_prefix (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hP : IsShellModel P γ cstar) :
    Algsuperdiff.Frozen.Assumptions.ShellLawPrefix d γ (libLaw hP) where
  dimension := hd
  gamma_pos := hγ.1
  gamma_le_quarter := hγ.2
  independent := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hP.indep) S
      (sets := fun k ↦ shellEquiv ⁻¹' A k) fun k hk ↦ shellEquiv.measurable (hA k hk)
    change P.map envEquiv _ = ∏ k ∈ S, P.map envEquiv _
    simp only [MeasurableEquiv.map_apply, Set.preimage_iInter]
    exact h
  marginal_scaling k := by
    have hm : Measurable (ShellField.triadicScale (d := d) γ k) :=
      (ShellField.continuous_triadicScale γ k).measurable
    have h0 : Measurable fun ω : Env d ↦ shellEquiv (ω 0) :=
      shellEquiv.measurable.comp (measurable_pi_apply 0)
    apply Subtype.ext
    refine (toMeasure_shellMarginalLaw hP k).trans ?_
    refine Eq.trans ?_ (congrArg (Measure.map (ShellField.triadicScale γ k))
      (toMeasure_shellMarginalLaw hP 0)).symm
    rw [Measure.map_map hm h0]
    refine law_eq (shellEquiv.measurable.comp (measurable_pi_apply k)) (hm.comp h0) ?_
    refine (hP.scaling k).trans ?_
    rw [zpow_neg]
    rfl

/-- The point σ-algebras of the paper contain the integral-generated ones of `(J1)`. -/
theorem lihLocalSigma_le (U : Set (Homogenization.Vec d)) (hU : MeasurableSet U) :
    ShellField.lihLocalSigma U ≤
      ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance := by
  let m : MeasurableSpace (ShellField d) :=
    ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance
  change _ ≤ m
  rw [ShellField.lihLocalSigma, Homogenization.LocalSigmaR, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨_, ⟨i, k, φ, hφ, hφU, t, ht, rfl⟩, rfl⟩
  have heval (x : U) : @Measurable _ _ m _ (fun j : ShellField d ↦ j x i k) := by
    have hm : @Measurable _ _ m _ (fun j : ShellField d ↦ j x) :=
      Measurable.of_comap_le (le_iSup_of_le x.1 (le_iSup_of_le x.2 le_rfl))
    exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hm)
  let : MeasurableSpace (ShellField d) := m
  have hjoint : Measurable (fun p : U × ShellField d ↦ p.2 p.1 i k) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun j ↦ ((continuous_apply k).comp
        ((continuous_apply i).comp (ShellField.valuePath j).continuous)).comp continuous_subtype_val)
      heval
  have hprod : Measurable (fun p : U × ShellField d ↦ p.2 p.1 i k * φ p.1) :=
    hjoint.mul (hφ.measurable.comp (measurable_subtype_coe.comp measurable_fst))
  let μ : Measure U := (volume : Measure (Homogenization.Vec d)).comap Subtype.val
  have : SigmaFinite μ := by
    apply SigmaFinite.of_map μ measurable_subtype_coe.aemeasurable
    rw [show μ.map Subtype.val = volume.restrict U from map_comap_subtype_coe hU volume]
    infer_instance
  have hint : Measurable (fun j : ShellField d ↦
      ∫ x : U, j x i k * φ x ∂μ) := hprod.stronglyMeasurable.integral_prod_left'.measurable
  have heq (j : ShellField d) : (∫ x : U, j x i k * φ x ∂μ) =
      Homogenization.entryTestR i k φ (ShellField.forgetShell j) := by
    calc
      _ = ∫ x in U, j x i k * φ x :=
        integral_subtype_comap (μ := volume) hU (fun x ↦ j x i k * φ x)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        mul_eq_zero_of_right _ (Function.notMem_support.1 fun h ↦ hx (hφU h))
  have hentry : Measurable (fun j : ShellField d ↦
      Homogenization.entryTestR i k φ (ShellField.forgetShell j)) := by
    simp_rw [← heq]
    exact hint
  exact hentry ht

/-- The paper's range of dependence, on the library's sample space. -/
theorem libLaw_pointRange (hP : IsShellModel P γ cstar) (U U' : Set (Homogenization.Vec d))
    (hU : MeasurableSet U) (hU' : MeasurableSet U')
    (h : ∀ x ∈ U, ∀ x' ∈ U', Real.sqrt d ≤ Homogenization.Book.Ch02.vecNorm (x - x')) :
    Indep (⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
      (⨆ x ∈ U', MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
      (libLaw hP).toMeasure := by
  have hpre (V : Set (Vec d)) (t : Set (ℤ → ShellField d))
      (ht : MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x)
        inferInstance] t) :
      MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance]
        (envEquiv ⁻¹' t) := by
    have h' : MeasurableSpace.comap envEquiv (⨆ x ∈ V, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance) =
        ⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance := by
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    rw [← h']
    exact ⟨t, ht, rfl⟩
  rw [Indep_iff]
  intro t₁ t₂ h₁ h₂
  change P.map envEquiv _ = P.map envEquiv _ * P.map envEquiv _
  simp only [MeasurableEquiv.map_apply, Set.preimage_inter]
  exact (Indep_iff _ _ _).1 (hP.range_dependence U U' hU hU' h) _ _ (hpre U t₁ h₁) (hpre U' t₂ h₂)

theorem libLaw_J1_mean_zero (hP : IsShellModel P γ cstar) (x : Homogenization.Vec d) :
    ∫ F : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d, F 0 x ∂(libLaw hP).toMeasure = 0 := by
  change (∫ F : ℤ → ShellField d, F 0 x ∂(P.map envEquiv)) = 0
  rw [integral_map_equiv]
  change (∫ ω : Env d, ω 0 x ∂P) = 0
  ext i k
  calc
    _ = ∫ ω : Env d, ω 0 x i k ∂P := by
      have hrow := eval_integral (μ := P) (f := fun ω : Env d ↦
        fun i k ↦ ω 0 x i k) (fun i ↦ Integrable.of_eval fun k ↦ (hP.mean_zero x i k).1) i
      exact (congrFun hrow k).trans (eval_integral (fun k ↦ (hP.mean_zero x i k).1) k)
    _ = _ := (hP.mean_zero x i k).2

theorem libLaw_J1 (hP : IsShellModel P γ cstar) :
    Algsuperdiff.Frozen.Assumptions.ShellLawJ1 d (libLaw hP) where
  integrable x := by
    change Integrable _ (P.map envEquiv)
    rw [integrable_map_equiv]
    exact Integrable.of_eval fun i ↦ Integrable.of_eval fun k ↦ (hP.mean_zero x i k).1
  mean_zero x := libLaw_J1_mean_zero hP x
  stationary z := by
    have h0 : Measurable fun ω : Env d ↦ shellEquiv (ω 0) :=
      shellEquiv.measurable.comp (measurable_pi_apply 0)
    have hz := toMeasure_shellMarginalLaw hP 0
    refine (congrArg (Measure.map _) hz).trans (Eq.trans ?_ hz.symm)
    rw [Measure.map_map (ShellField.measurable_translate z) h0]
    exact law_eq ((ShellField.measurable_translate z).comp h0) h0 (hP.stationary z)
  range_dependence U V hU hV h := by
    rw [Indep_iff]
    intro t₁ t₂ h₁ h₂
    have hle : ∀ W : Set (Homogenization.Vec d), ∀ t, MeasurableSet[ShellField.lihLocalSigma W] t →
        MeasurableSet t := fun W t ht ↦ ShellField.lihLocalSigma_le_borel W t ht
    have hpre (W : Set (Homogenization.Vec d)) (hW : MeasurableSet W) (t : Set (ShellField d))
        (ht : MeasurableSet[ShellField.lihLocalSigma W] t) :
        MeasurableSet[⨆ x ∈ W, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x)
          inferInstance] ((fun ω : ℤ → ShellField d ↦ ω 0) ⁻¹' t) := by
      have h' : MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0) (⨆ x ∈ W,
          MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance) =
          ⨆ x ∈ W, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance := by
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
      rw [← h']
      exact ⟨t, lihLocalSigma_le W hW t ht, rfl⟩
    change (libLaw hP).toMeasure.map (fun ω ↦ ω 0) _ =
      (libLaw hP).toMeasure.map (fun ω ↦ ω 0) _ * (libLaw hP).toMeasure.map (fun ω ↦ ω 0) _
    rw [Measure.map_apply (measurable_pi_apply 0) ((hle _ _ h₁).inter (hle _ _ h₂)),
      Measure.map_apply (measurable_pi_apply 0) (hle _ _ h₁),
      Measure.map_apply (measurable_pi_apply 0) (hle _ _ h₂), Set.preimage_inter]
    exact (Indep_iff _ _ _).1 (libLaw_pointRange hP U V hU hV fun x hx y hy ↦ h hx hy) _ _
      (hpre U hU t₁ h₁) (hpre V hV t₂ h₂)

private theorem ofReal_sSup_range_le {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    {C : ℝ≥0∞} (h : ∀ a, ENNReal.ofReal (f a) ≤ C) :
    ENNReal.ofReal (sSup (Set.range f)) ≤ C := by
  by_cases hC : C = ⊤
  · rw [hC]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hC]
  apply csSup_le (Set.range_nonempty f)
  rintro _ ⟨a, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hC).1 (h a)

private theorem ofReal_zero_le (C : ℝ≥0∞) : ENNReal.ofReal 0 ≤ C :=
  ENNReal.ofReal_zero.le.trans zero_le

private theorem ofReal_matrixDerivativeNorm_le (D : ShellField.MatrixDerivative d)
    {C : ℝ≥0∞} (h : ∀ v : ShellField.EuclideanUnitVector d,
      ENNReal.ofReal (Homogenization.Book.Ch02.matrixOperatorNorm (D v.1)) ≤ C) :
    ENNReal.ofReal (ShellField.matrixDerivativeNorm D) ≤ C := by
  apply ofReal_sSup_range_le
  intro o
  cases o with
  | none => exact ofReal_zero_le _
  | some v => exact h v

/-- The library's `(J2)` observable is at most the paper's. -/
theorem j2Observable_le (j : Shell d) :
    ENNReal.ofReal (ShellField.j2Observable d (shellEquiv j)) ≤ c2Norm j := by
  let K := shellEquiv j
  have hmem (x : ShellField.UnitOpenCubePoint d) : x.1 ∈ cube (0 : Vec d) 0 := by
    have hx := Homogenization.mem_openCubeSet_originCube_iff.1 x.2
    simpa [cube, abs_lt] using hx
  have hval : ENNReal.ofReal (ShellField.unitCubeValueNorm K) ≤
      ⨆ x ∈ cube (0 : Vec d) 0, ENNReal.ofReal (opNorm (j x)) := by
    apply ofReal_sSup_range_le
    intro o
    cases o with
    | none => exact ofReal_zero_le _
    | some x => exact le_iSup_of_le x.1 (le_iSup_of_le (hmem x) le_rfl)
  have hder : ENNReal.ofReal (ShellField.unitCubeDerivNorm K) ≤
      ⨆ x ∈ cube (0 : Vec d) 0, ⨆ v : {v : Vec d // vnorm v ≤ 1},
        ENNReal.ofReal (opNorm (fderiv ℝ j x v.1)) := by
    apply ofReal_sSup_range_le
    intro o
    cases o with
    | none => exact ofReal_zero_le _
    | some x =>
      apply ofReal_matrixDerivativeNorm_le
      intro v
      exact le_iSup_of_le x.1 (le_iSup_of_le (hmem x) (le_iSup_of_le v le_rfl))
  have hsecond : ENNReal.ofReal (ShellField.unitCubeSecondDerivNorm K) ≤
      ⨆ x ∈ cube (0 : Vec d) 0, ⨆ u : {u : Vec d // vnorm u ≤ 1},
        ⨆ v : {v : Vec d // vnorm v ≤ 1},
          ENNReal.ofReal (opNorm (fderiv ℝ (fderiv ℝ j) x u.1 v.1)) := by
    apply ofReal_sSup_range_le
    intro o
    cases o with
    | none => exact ofReal_zero_le _
    | some x =>
      apply ofReal_sSup_range_le
      intro w
      cases w with
      | none => exact ofReal_zero_le _
      | some u =>
        apply ofReal_matrixDerivativeNorm_le
        intro v
        exact le_iSup_of_le x.1 (le_iSup_of_le (hmem x)
          (le_iSup_of_le u (le_iSup_of_le v le_rfl)))
  rw [c2Norm, ShellField.j2Observable,
    ENNReal.ofReal_add (add_nonneg (ShellField.unitCubeValueNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ShellField.unitCubeDerivNorm_nonneg _)))
      (mul_nonneg (Nat.cast_nonneg _) (ShellField.unitCubeSecondDerivNorm_nonneg _)),
    ENNReal.ofReal_add (ShellField.unitCubeValueNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ShellField.unitCubeDerivNorm_nonneg _)),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact add_le_add (add_le_add hval (mul_le_mul_right hder _)) (mul_le_mul_right hsecond _)

theorem libLaw_J2 (hP : IsShellModel P γ cstar) :
    Algsuperdiff.Frozen.Assumptions.ShellLawJ2 d (libLaw hP) where
  gaussian_tail t ht := by
    change P.map envEquiv _ ≤ _
    rw [MeasurableEquiv.map_apply]
    refine (measure_mono fun ω hω ↦ ?_).trans (hP.tail t ht)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).2 hω |>.trans_le
      (j2Observable_le (ω 0))

theorem libLaw_J3 (hP : IsShellModel P γ cstar) :
    Algsuperdiff.Frozen.Assumptions.ShellLawJ3 d (libLaw hP) where
  hyperoctahedral R hR := by
    apply Subtype.ext
    refine (Measure.map_map (ShellField.measurable_rotateSequence R hR) envEquiv.measurable).trans ?_
    refine law_eq_seq ((ShellField.measurable_rotateSequence R hR).comp envEquiv.measurable)
      envEquiv.measurable ?_
    exact hP.symm R hR
  negation := by
    apply Subtype.ext
    refine (Measure.map_map ShellField.measurable_negateSequence envEquiv.measurable).trans ?_
    refine law_eq_seq (ShellField.measurable_negateSequence.comp envEquiv.measurable)
      envEquiv.measurable (Eq.trans ?_ hP.neg)
    congr 1
    funext ω k x
    exact ShellField.negate_apply _ _

theorem measurable_conjShell_transpose (R : Homogenization.Mat d) :
    Measurable (AnomalousScaling.conjShell (Homogenization.matTranspose R)) :=
  AnomalousScaling.measurable_conjShell _

end Bridge

end
end IntermittencyChallenge
end
