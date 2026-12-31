module

public import MatrixChaos.Separable.Restart.Independence
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.tensorAExp
import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Common.FieldLaw.Freezing
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-! # Length moments for the Radon argument

These are the fixed-point inputs to the spatial martingale in Section 8, line 41.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {σS2 σΩ2 β : ℝ}

/-- The first length exponent used for the spatially integrated martingale is positive. -/
theorem radon_lengthExponent_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hβ : β ≠ 0) :
    0 < β ^ 2 * tensorAExp d σS2 σΩ2 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < σS2 + σΩ2 := by
    refine lt_of_le_of_ne (add_nonneg hS hΩ) fun h => hne ?_
    have h₁ : σS2 = 0 := by linarith
    have h₂ : σΩ2 = 0 := by linarith
    rw [h₁, h₂]
  have hb : tensorB d σS2 ≤ σS2 / 2 := by
    unfold tensorB
    apply (div_le_iff₀ (by linarith : 0 < (d : ℝ) + 2)).mpr
    nlinarith only [mul_nonneg hS (sub_nonneg.mpr hd')]
  have hA : 0 < tensorAExp d σS2 σΩ2 1 := by
    simp only [tensorAExp, tensorA, tensorC, mul_one, one_pow]
    linarith only [hc, hb, hΩ]
  exact mul_pos (sq_pos_of_ne_zero hβ) hA

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem integral_rpow_canonical_length (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hN : IsSepNoise P X σS2 σΩ2 k₀) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    Integrable (fun ω => euclidNorm (sepChaos hN β t x ω *ᵥ e) ^ p) P ∧
      ∫ ω, euclidNorm (sepChaos hN β t x ω *ᵥ e) ^ p ∂P =
        Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 p * t) := by
  obtain ⟨hG, hG_eq⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk hk₁ hN β x
  rw [hG_eq]
  exact (hasLaw_log_norm_leftBrownian hd hS hΩ hne hG β he t).2 p

private theorem integral_rpow_length (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    Integrable (fun ω => euclidNorm (E t ω x *ᵥ e) ^ p) P ∧
      ∫ ω, euclidNorm (E t ω x *ᵥ e) ^ p ∂P =
        Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 p * t) := by
  have h := integral_rpow_canonical_length (β := β) hd hS hΩ hne hk hk₁ hX he t x p
  have heq := (hE.2 t x).fun_comp (fun A => euclidNorm (A *ᵥ e) ^ p)
  exact ⟨h.1.congr heq.symm, (integral_congr_ae heq).trans h.2⟩

/-- The normalized length `Y_t(x)` used in the Radon argument. -/
@[expose] noncomputable def radonNormalizedLength (σS2 σΩ2 β : ℝ)
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (e : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(β ^ 2 * tensorAExp d σS2 σΩ2 1 * (t : ℝ))) * euclidNorm (E t ω x *ᵥ e)

/-- At each spatial point the length normalized by its mean has mean one and
second moment `exp (β² b(𝖢) t)`. Both moments are integrable. -/
theorem radon_normalizedLength_moments (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let Y := fun ω => radonNormalizedLength σS2 σΩ2 β E e t ω x
    (Integrable Y P ∧ ∫ ω, Y ω ∂P = 1) ∧
      (Integrable (fun ω => Y ω ^ 2) P ∧
        ∫ ω, Y ω ^ 2 ∂P = Real.exp (β ^ 2 * tensorB d σS2 * t)) := by
  let c := β ^ 2 * tensorAExp d σS2 σΩ2 1 * (t : ℝ)
  let Y := fun ω => Real.exp (-c) * euclidNorm (E t ω x *ᵥ e)
  change (Integrable Y P ∧ ∫ ω, Y ω ∂P = 1) ∧
    (Integrable (fun ω => Y ω ^ 2) P ∧
      ∫ ω, Y ω ^ 2 ∂P = Real.exp (β ^ 2 * tensorB d σS2 * t))
  have h₁ := integral_rpow_length hd hS hΩ hne hk hk₁ hE he t x 1
  have h₂ := integral_rpow_length hd hS hΩ hne hk hk₁ hE he t x 2
  simp only [Real.rpow_one] at h₁
  simp only [Real.rpow_two] at h₂
  refine ⟨⟨h₁.1.const_mul _, ?_⟩, ?_⟩
  · rw [show (∫ ω, Y ω ∂P) = Real.exp (-c) * ∫ ω, euclidNorm (E t ω x *ᵥ e) ∂P from
      integral_const_mul _ _, h₁.2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · simp only [Y, mul_pow]
    refine ⟨h₂.1.const_mul _, ?_⟩
    rw [integral_const_mul, h₂.2, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold c tensorAExp
    ring

private theorem integral_canonical_length_mulVec (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hN : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) :
    Integrable (fun ω => euclidNorm (sepChaos hN β t x ω *ᵥ v)) P ∧
      ∫ ω, euclidNorm (sepChaos hN β t x ω *ᵥ v) ∂P =
        Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 1 * t) * euclidNorm v := by
  by_cases hv : v = 0
  · subst v
    simp [euclidNorm]
  let n := euclidNorm v
  have hvv : 0 ≤ v ⬝ᵥ v := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hn : 0 < n := Real.sqrt_pos_of_pos (lt_of_le_of_ne hvv
    fun h => hv (dotProduct_self_eq_zero.mp h.symm))
  let e := n⁻¹ • v
  have he : e ⬝ᵥ e = 1 := by
    rw [show e = n⁻¹ • v from rfl, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← Real.sq_sqrt hvv]
    change n⁻¹ * (n⁻¹ * n ^ 2) = 1
    field_simp [hn.ne']
  have hv' : n • e = v := by simp [e, smul_smul, hn.ne']
  have h := integral_rpow_canonical_length (β := β) hd hS hΩ hne hk hk₁ hN he t x 1
  simp only [Real.rpow_one] at h
  have hscale (A : Matrix (Fin d) (Fin d) ℝ) :
      euclidNorm (A *ᵥ v) = n * euclidNorm (A *ᵥ e) := by
    conv_lhs => rw [← hv', Matrix.mulVec_smul]
    rw [euclidNorm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
    rfl
  simp_rw [hscale]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2, mul_comm]

private theorem measurable_length_mulVec :
    Measurable (fun z : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ => euclidNorm (z.2 *ᵥ z.1)) := by
  have hA (i j : Fin d) : Measurable
      (fun z : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ => z.2 i j) :=
    measurable_snd.eval_matrix
  have hv (j : Fin d) : Measurable
      (fun z : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ => z.1 j) := measurable_fst.eval
  simp only [euclidNorm, Matrix.mulVec, dotProduct]
  fun_prop

/-- Joint measurability in the sample and spatial point at each fixed time. -/
theorem measurable_radonNormalizedLength (hE : IsJointVersion hX β E)
    (e : Fin d → ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (radonNormalizedLength σS2 σΩ2 β E e t)) := by
  have hm := (measurable_length_mulVec (d := d)).comp
    ((measurable_const (a := e)).prodMk (hE.1 t))
  exact measurable_const.mul hm

private theorem measurable_radon_past_mulVec (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (e : Fin d → ℝ) :
    Measurable[augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s]
      (fun ω => E s ω x *ᵥ e) := by
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm := (stronglyMeasurable_sepChaos_filtration hX hk₁ β hE s x).measurable
  let 𝒢 := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s
  let _ : MeasurableSpace Ω := 𝒢
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun ω => ∑ j, E s ω x i j * e j)
  exact Finset.measurable_sum _ fun j _ =>
    (hm.eval_matrix (i := i) (j := j)).mul (measurable_const (a := e j))

/-- At each point the normalized length is measurable for the augmented past. -/
theorem measurable_radonNormalizedLength_past (hE : IsJointVersion hX β E)
    (hk₁ : k₀ 0 = 1) (e : Fin d → ℝ) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s]
      (fun ω => radonNormalizedLength σS2 σΩ2 β E e s ω x) := by
  have hn : Measurable (euclidNorm : (Fin d → ℝ) → ℝ) := by
    unfold euclidNorm dotProduct
    fun_prop
  have h := hn.comp (measurable_radon_past_mulVec hk₁ hE s x e)
  let m := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s
  let _ : MeasurableSpace Ω := m
  exact measurable_const.mul h

private theorem radon_length_restart_ae (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (s u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (e : Fin d → ℝ) :
    (fun ω => euclidNorm (E (s + u) ω x *ᵥ e)) =ᵐ[P]
      fun ω => euclidNorm (sepChaos (isSepNoise_restart hX s hk.1) β u
        (Real.exp (s : ℝ) • x) ω *ᵥ (E s ω x *ᵥ e)) := by
  filter_upwards [hE.2 (s + u) x, hE.2 s x, sepChaos_restart_ae hX hk hk₁ β s u x] with ω ht hs hr
  simp only [ht, ← hs, hr, Matrix.mulVec_mulVec]

/-- Conditional first length moment given the whole field's augmented past. -/
theorem condExp_radon_length (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (s u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let 𝒢 := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s
    P[(fun ω => euclidNorm (E (s + u) ω x *ᵥ e)) | 𝒢] =ᵐ[P]
      fun ω => Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 1 * u) *
        euclidNorm (E s ω x *ᵥ e) := by
  let ℱ := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))
  let hR := isSepNoise_restart hX s hk.1
  let W := sepChaos hR β u (Real.exp (s : ℝ) • x)
  let Y := fun ω => E s ω x *ᵥ e
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hY := measurable_radon_past_mulVec hk₁ hE s x e
  have hband := indep_sepChaos_band_past hX hk hk₁ β (t := s + u) le_self_add
    (fun _ : Unit => x)
  have hi : Indep (MeasurableSpace.comap W inferInstance) (ℱ s) P := by
    apply indep_of_indep_of_le_left hband
    simpa only [W, hR, add_tsub_cancel_left, Function.comp_def] using
      ((measurable_pi_apply ()).comp (Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap (fun ω (_ : Unit) =>
          sepChaos hR β (s + u - s) (Real.exp (s : ℝ) • x) ω) inferInstance]
          (fun ω (_ : Unit) => sepChaos hR β (s + u - s) (Real.exp (s : ℝ) • x) ω))).comap_le
  have heq := radon_length_restart_ae hk hk₁ hE s u x e
  have hI := (integral_rpow_length hd hS hΩ hne hk hk₁ hE he (s + u) x 1).1
  simp only [Real.rpow_one] at hI
  refine (condExp_congr_ae heq).trans ((condExp_comp_indep_eq (ℱ.le s) hY W.measurable hi
    measurable_length_mulVec (hI.congr heq)).trans ?_)
  exact .of_forall fun ω =>
    (integral_canonical_length_mulVec (β := β) hd hS hΩ hne hk hk₁ hR u _ (Y ω)).2

private theorem radon_separated_bands (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (s u : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) (hsep : Real.exp (-(s : ℝ)) ≤ ‖x - y‖) :
    let hR := isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk).1
    let A := sepChaos hR β u (Real.exp (s : ℝ) • x)
    let B := sepChaos hR β u (Real.exp (s : ℝ) • y)
    IndepFun A B P ∧ Indep (MeasurableSpace.comap (fun ω => (A ω, B ω)) inferInstance)
      (augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s) P := by
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let hK := SatisfiesK2.satisfiesK1 hd hk
  let hR := isSepNoise_restart hX s hK.1
  let z := fun i : Bool => if i then y else x
  let A (i : Bool) := sepChaos hR β u (Real.exp (s : ℝ) • z i)
  let W := fun ω => (A false ω, A true ω)
  let ℱ := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))
  let m (i : Option Bool) : MeasurableSpace Ω :=
    i.elim (ℱ s) (fun j => MeasurableSpace.comap (A j) inferInstance)
  have hi : iIndep m P := by
    refine iIndep_of_iIndep_of_le
      (iIndep_sepChaos_spatial_bands_past hX hd hk hk₁ β s (fun _ : Bool => s + u)
        (fun _ => le_self_add) (fun i (_ : Unit) => z i) ?_) ?_
    · intro a b hab _ _
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact hsep
      · simpa only [z, Bool.false_eq_true, ite_false, ite_true, norm_sub_rev] using hsep
      · exact (hab rfl).elim
    · intro i
      cases i with
      | none => exact le_rfl
      | some j =>
        let A' (ω : Ω) (_ : Unit) := sepChaos hR β (s + u - s) (Real.exp (s : ℝ) • z j) ω
        have hA' : Measurable[MeasurableSpace.comap A' inferInstance] A' :=
          Measurable.of_comap_le le_rfl
        simpa only [m, Option.elim_some, A, A', Function.comp_def, add_tsub_cancel_left] using
          ((measurable_pi_apply ()).comp hA').comap_le
  have hm (i : Option Bool) : m i ≤ ‹MeasurableSpace Ω› := by
    cases i with
    | none => exact ℱ.le _
    | some j => exact (A j).measurable.comap_le
  have hind : Indep (MeasurableSpace.comap W inferInstance) (ℱ s) P := by
    have hh := indep_iSup_of_disjoint hm hi (S := Set.range some) (T := {none}) (by simp)
    refine indep_of_indep_of_le hh ?_ (le_iSup₂_of_le none (by simp) le_rfl)
    change MeasurableSpace.comap (fun ω => (A false ω, A true ω))
      (MeasurableSpace.prod inferInstance inferInstance) ≤ _
    rw [MeasurableSpace.comap_prodMk]
    exact sup_le (le_iSup₂_of_le (some false) ⟨false, rfl⟩ le_rfl)
      (le_iSup₂_of_le (some true) ⟨true, rfl⟩ le_rfl)
  have hAB : IndepFun (A false) (A true) P :=
    hi.indep (show (some false : Option Bool) ≠ some true by decide)
  exact ⟨hAB, hind⟩

private theorem integral_radon_pair_before_normalization
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (s u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (hsep : Real.exp (-(s : ℝ)) ≤ ‖x - y‖) :
    (∫ ω, euclidNorm (E (s + u) ω x *ᵥ e) * euclidNorm (E (s + u) ω y *ᵥ e) ∂P) =
      Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 1 * u) ^ 2 *
        ∫ ω, euclidNorm (E s ω x *ᵥ e) * euclidNorm (E s ω y *ᵥ e) ∂P := by
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let hK := SatisfiesK2.satisfiesK1 hd hk
  let hR := isSepNoise_restart hX s hK.1
  let A := sepChaos hR β u (Real.exp (s : ℝ) • x)
  let B := sepChaos hR β u (Real.exp (s : ℝ) • y)
  let W := fun ω => (A ω, B ω)
  let V := fun ω => (E s ω x *ᵥ e, E s ω y *ᵥ e)
  let ℱ := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))
  obtain ⟨hAB, hind⟩ := radon_separated_bands (hX := hX) (β := β) hd hk hk₁ s u x y hsep
  have hV : Measurable[ℱ s] V := (measurable_radon_past_mulVec hk₁ hE s x e).prodMk
    (measurable_radon_past_mulVec hk₁ hE s y e)
  have hW : Measurable W := A.measurable.prodMk B.measurable
  let g₁ (p : ((Fin d → ℝ) × (Fin d → ℝ)) ×
      (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)) :=
    (p.1.1, p.2.1)
  let g₂ (p : ((Fin d → ℝ) × (Fin d → ℝ)) ×
      (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)) :=
    (p.1.2, p.2.2)
  have hm₁ : Measurable g₁ := measurable_fst.fst.prodMk measurable_snd.fst
  have hm₂ : Measurable g₂ := measurable_fst.snd.prodMk measurable_snd.snd
  let g := fun p => euclidNorm ((g₁ p).2 *ᵥ (g₁ p).1) * euclidNorm ((g₂ p).2 *ᵥ (g₂ p).1)
  have hg₁ := (measurable_length_mulVec (d := d)).comp hm₁
  have hg₂ := (measurable_length_mulVec (d := d)).comp hm₂
  have hg : Measurable g := hg₁.mul hg₂
  have hprod_ae : (fun ω => euclidNorm (E (s + u) ω x *ᵥ e) *
      euclidNorm (E (s + u) ω y *ᵥ e)) =ᵐ[P] fun ω => g (V ω, W ω) := by
    exact (radon_length_restart_ae hK hk₁ hE s u x e).mul
      (radon_length_restart_ae hK hk₁ hE s u y e)
  have hLp (z : EuclideanSpace ℝ (Fin d)) :
      MemLp (fun ω => euclidNorm (E (s + u) ω z *ᵥ e)) 2 P := by
    have h₁ := (integral_rpow_length hd hS hΩ hne hK hk₁ hE he (s + u) z 1).1
    have h₂ := (integral_rpow_length hd hS hΩ hne hK hk₁ hE he (s + u) z 2).1
    simp only [Real.rpow_one] at h₁
    simp only [Real.rpow_two] at h₂
    exact (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).2 h₂
  have hI : Integrable (fun ω => g (V ω, W ω)) P :=
    ((hLp x).integrable_mul (hLp y)).congr hprod_ae
  have hfreeze := condExp_comp_indep_eq (h := g) (W := W) (Y := V) (ℱ.le s) hV hW hind hg hI
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 1
  have hcalc (ω : Ω) : (∫ ω', g (V ω, W ω') ∂P) =
      Real.exp (a * u) ^ 2 *
        (euclidNorm (E s ω x *ᵥ e) * euclidNorm (E s ω y *ᵥ e)) := by
    have hA₁ := integral_canonical_length_mulVec (β := β) hd hS hΩ hne hK hk₁ hR
      u (Real.exp (s : ℝ) • x) (V ω).1
    have hA₂ := integral_canonical_length_mulVec (β := β) hd hS hΩ hne hK hk₁ hR
      u (Real.exp (s : ℝ) • y) (V ω).2
    have h' := hAB.comp
      ((measurable_length_mulVec (d := d)).comp (measurable_const (a := (V ω).1) |>.prodMk measurable_id))
      ((measurable_length_mulVec (d := d)).comp (measurable_const (a := (V ω).2) |>.prodMk measurable_id))
    have heq := h'.integral_fun_mul_eq_mul_integral hA₁.1.aestronglyMeasurable hA₂.1.aestronglyMeasurable
    change (∫ ω', g (V ω, W ω') ∂P) = _ at heq
    rw [heq]
    change (∫ ω', euclidNorm (sepChaos hR β u (Real.exp (s : ℝ) • x) ω' *ᵥ (V ω).1) ∂P) *
      (∫ ω', euclidNorm (sepChaos hR β u (Real.exp (s : ℝ) • y) ω' *ᵥ (V ω).2) ∂P) = _
    rw [hA₁.2, hA₂.2]
    change (Real.exp (a * u) * _) * (Real.exp (a * u) * _) = _
    dsimp [V]
    ring
  calc
    (∫ ω, euclidNorm (E (s + u) ω x *ᵥ e) * euclidNorm (E (s + u) ω y *ᵥ e) ∂P) =
        ∫ ω, g (V ω, W ω) ∂P := integral_congr_ae hprod_ae
    _ = ∫ ω, (P[(fun ω => g (V ω, W ω)) | ℱ s]) ω ∂P :=
      (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, ∫ ω', g (V ω, W ω') ∂P ∂P := integral_congr_ae hfreeze
    _ = ∫ ω, Real.exp (a * u) ^ 2 *
        (euclidNorm (E s ω x *ᵥ e) * euclidNorm (E s ω y *ᵥ e)) ∂P :=
      integral_congr_ae (.of_forall hcalc)
    _ = _ := integral_const_mul _ _

/-- Spatial separation cancels all fresh length factors in the normalized pair moment. -/
theorem integral_radon_length_pair_of_separated (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (s u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (hsep : Real.exp (-(s : ℝ)) ≤ ‖x - y‖) :
    let Y := radonNormalizedLength σS2 σΩ2 β E e
    (∫ ω, Y (s + u) ω x * Y (s + u) ω y ∂P) = ∫ ω, Y s ω x * Y s ω y ∂P := by
  have hmean := integral_radon_pair_before_normalization hd hS hΩ hne hk hk₁ hE he s u x y hsep
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 1
  dsimp only
  change (∫ ω, (Real.exp (-(a * ((s + u : ℝ≥0) : ℝ))) * _) *
    (Real.exp (-(a * ((s + u : ℝ≥0) : ℝ))) * _) ∂P) =
      ∫ ω, (Real.exp (-(a * s)) * _) * (Real.exp (-(a * s)) * _) ∂P
  simp_rw [mul_mul_mul_comm (Real.exp _) _ (Real.exp _) _, ← sq, integral_const_mul]
  rw [hmean, ← mul_assoc, ← mul_pow, ← Real.exp_add, NNReal.coe_add]
  rw [show -(a * ((s : ℝ) + u)) + a * u = -(a * s) by ring]

/-- The normalized pair moment is controlled by the integrable spatial power
from the second step of the Radon argument, off the diagonal. -/
theorem integral_radon_length_pair_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (hxy : x ≠ y) :
    let b := β ^ 2 * tensorB d σS2
    let Y := radonNormalizedLength σS2 σΩ2 β E e
    Integrable (fun ω => Y t ω x * Y t ω y) P ∧
      ∫ ω, Y t ω x * Y t ω y ∂P ≤ Real.exp b * (min ‖x - y‖ 1) ^ (-b) := by
  let b := β ^ 2 * tensorB d σS2
  let Y := radonNormalizedLength σS2 σΩ2 β E e
  let hK := SatisfiesK2.satisfiesK1 hd hk
  let m := min ‖x - y‖ 1
  have hm : 0 < m := lt_min (norm_sub_pos_iff.mpr hxy) zero_lt_one
  have hm₁ : m ≤ 1 := min_le_right _ _
  let r := Real.toNNReal (-Real.log m)
  have hr : (r : ℝ) = -Real.log m := Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos hm.le hm₁))
  have hrsep : Real.exp (-(r : ℝ)) ≤ ‖x - y‖ := by
    rw [hr, neg_neg, Real.exp_log hm]
    exact min_le_left _ _
  have hb : 0 ≤ b := by unfold b tensorB; positivity
  have hM (u : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :=
    radon_normalizedLength_moments hd hS hΩ hne hK hk₁ hE he u z
  have hLp (u : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) : MemLp (fun ω => Y u ω z) 2 P :=
    (memLp_two_iff_integrable_sq (hM u z).1.1.aestronglyMeasurable).2 (hM u z).2.1
  have hpair (u : ℝ≥0) : Integrable (fun ω => Y u ω x * Y u ω y) P :=
    (hLp u x).integrable_mul (hLp u y)
  have hbound (u : ℝ≥0) : ∫ ω, Y u ω x * Y u ω y ∂P ≤ Real.exp (b * u) := by
    calc
      _ ≤ ∫ ω, ((Y u ω x) ^ 2 + (Y u ω y) ^ 2) / 2 ∂P :=
        integral_mono (hpair u) (((hM u x).2.1.add (hM u y).2.1).div_const 2) fun ω => by
          nlinarith only [sq_nonneg (Y u ω x - Y u ω y)]
      _ = _ := by
        rw [integral_div, integral_add (hM u x).2.1 (hM u y).2.1, (hM u x).2.2, (hM u y).2.2]
        ring
  refine ⟨hpair t, ?_⟩
  have hfinal : Real.exp (b * (r : ℝ)) ≤ Real.exp b * m ^ (-b) := by
    rw [hr, Real.rpow_def_of_pos hm]
    have heq : b * -Real.log m = Real.log m * -b := by ring
    rw [heq]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr hb)
  by_cases ht : t ≤ r
  · exact (hbound t).trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hb)).trans hfinal)
  · have hrt : r ≤ t := le_of_not_ge ht
    have h := integral_radon_length_pair_of_separated hd hS hΩ hne hk hk₁ hE he r (t - r) x y hrsep
    dsimp only at h
    rw [add_tsub_cancel_of_le hrt] at h
    exact h.le.trans ((hbound r).trans hfinal)

end MatrixChaos.Separable
