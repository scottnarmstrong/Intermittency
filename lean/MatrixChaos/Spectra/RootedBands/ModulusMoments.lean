module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Separable.Radon1.Aligned
import MatrixChaos.Spectra.RootedBands.Modulus
import MatrixChaos.Spectra.RootedBands.ModulusLaw
import MatrixChaos.Spectra.Brownian.Restart
import MatrixChaos.Spectra.Version.DerivativeMoments
import MatrixChaos.Spectra.Version.JetCompatibility
import MatrixChaos.Separable.Smooth.Version.DerivativeNorm
import MatrixChaos.Energy.Bands.Norms
import MatrixChaos.Composition.Inverse.Sup
import MatrixChaos.Composition.Smooth.Limits.Taylor
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_apply_zero

/-! # Moments of the band modulus (`12-spectra.tex:49`)

`Υ_i(x)` has moments of all orders, with bounds which depend only on `(d, 𝖢, β, k₀)` and the
order. By the law of `Υ_i(x)` it suffices to treat `Υ_0(0)`, a supremum over a fixed ball of the
entries of `E_1`, `E_1⁻¹` and `∇E_1`; the derivative moments of the smooth version and Kolmogorov's
supremum bound at an order above the dimension control it. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

section Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem stronglyMeasurable_fderiv_spatial {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (f ω)) :
    StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (f p.1) p.2 := by
  have he (p : Ω × EuclideanSpace ℝ (Fin d)) : fderiv ℝ (f p.1) p.2 =
      Smooth.spatialCoordinateDerivative
        (fun a => fderiv ℝ (f p.1) p.2 (EuclideanSpace.single a 1)) :=
    Smooth.eq_spatialCoordinateDerivative_of_apply_single fun _ => rfl
  rw [funext he]
  exact (Smooth.continuous_spatialCoordinateDerivative.measurable.comp
    (Measurable.of_eval fun a => Smooth.measurable_spatial_partial hm
      (fun ω => (hf ω).differentiable (by simp)) (EuclideanSpace.single a 1))).stronglyMeasurable

/-- A smooth random field whose value and gradient have moments of an order above the dimension
has a supremum over a ball with a finite moment of that order. -/
private theorem lintegral_iSup_ball_lt_top [SFinite P] {f : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (f ω)) {p : ℕ}
    (hp : d < p) {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x, ∫⁻ ω, ENNReal.ofReal (‖f ω x‖ ^ p) ∂P ≤ ENNReal.ofReal C)
    (h₁ : ∀ x, ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (f ω) x‖ ^ p) ∂P ≤ ENNReal.ofReal C)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ ω, (⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖f ω y‖ₑ ^ p) ∂P < ∞ := by
  have he (z : ℝ) : ENNReal.ofReal (‖z‖ ^ p) = ‖z‖ₑ ^ p := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  obtain ⟨K, -, hK⟩ := compFlow_lintegral_sup_pow_le (G := ℝ) (d := d) (p := p) (b := p)
    (by omega) hp
  refine (hK P (fun y ω => f ω y) 0 hR hC hC
    (fun y => hm.comp (measurable_id.prodMk measurable_const)) (fun ω => (hf ω).continuous)
    (by simpa only [he] using h₀ 0) fun y z _ _ => ?_).trans_lt ENNReal.ofReal_lt_top
  have h := lintegral_norm_sub_pow_le (P := P) (F := f) (fun ω => (hf ω).of_le (by simp))
    (stronglyMeasurable_fderiv_spatial hm hf) p hC z (y - z) fun r _ => h₁ _
  simpa only [he, add_sub_cancel] using h

private theorem norm_fderiv_partial_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EuclideanSpace ℝ (Fin d)) (e : Fin d) :
    ‖fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single e 1)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hd' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v => ?_
  have he : fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single e 1)) x v =
      fderiv ℝ (fderiv ℝ f) x v (EuclideanSpace.single e 1) := by
    rw [(hd'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  rw [he]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp only [PiLp.norm_single, norm_one, mul_one]
  exact ContinuousLinearMap.le_opNorm _ _

end Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {X E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The scalar fields which bound the modulus: entries of `Γ`, of `Γ⁻¹`, and of `∇Γ`. -/
private noncomputable def modulusField (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | .inl p => fun y => F y p.1 p.2
  | .inr (.inl p) => fun y => (F y)⁻¹ p.1 p.2
  | .inr (.inr p) => fun y => fderiv ℝ (fun y' => F y' p.1 p.2.1) y (EuclideanSpace.single p.2.2 1)

private theorem matrixOpNorm_le_sum (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixOpNorm A ≤ ∑ p : Fin d × Fin d, |A p.1 p.2| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hi (i : Fin d) : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i‖ ≤ (∑ j, |A i j|) * ‖v‖ := by
    rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i = ∑ j, A i j * v j from rfl, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
  have hv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ≤ ∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A v) i‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine hv.trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  rw [← Finset.sum_mul, Fintype.sum_prod_type]

private theorem norm_fderiv_toEuclideanCLM_le
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun y => F y i j) (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖ ≤
      ∑ p : Fin d × Fin d × Fin d,
        |fderiv ℝ (fun y' => F y' p.1 p.2.1) y (EuclideanSpace.single p.2.2 1)| := by
  let T : (Fin d → Fin d → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hE (i j : Fin d) : HasFDerivAt (fun y' => F y' i j) (fderiv ℝ (fun y' => F y' i j) y) y :=
    ((hF i j).differentiable (by simp) y).hasFDerivAt
  have hpi : HasFDerivAt (𝕜 := ℝ) (F := Fin d → Fin d → ℝ) (fun y' => F y')
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (fun y' => F y' i j) y) y :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => hE i j
  have hD := (T.hasFDerivAt.comp y hpi).fderiv
  have hsum (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
      |fderiv ℝ (fun y' => F y' i j) y v| ≤
        (∑ a, |fderiv ℝ (fun y' => F y' i j) y (EuclideanSpace.single a 1)|) * ‖v‖ := by
    rw [Smooth.eq_spatialCoordinateDerivative_of_apply_single
      (L := fderiv ℝ (fun y' => F y' i j) y) fun _ => rfl,
      Smooth.spatialCoordinateDerivative_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Smooth.spatialCoordinateDerivative_single, smul_eq_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j => fderiv ℝ (fun y' => F y' i j) y v) :=
    congrArg (fun D => D v) hD
  rw [hv]
  refine (matrixOpNorm_le_sum _).trans ?_
  simp only [Matrix.of_apply]
  refine (Finset.sum_le_sum fun p _ => hsum p.1 p.2 v).trans_eq ?_
  rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

/-- The modulus of a smooth nonsingular field is at most the sum of the suprema of the scalar
fields on a slightly larger ball. -/
private theorem modulusFunctional_le_sum {R R' : ℝ} (hR : 0 < R) (hRR : R < R')
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun y => F y i j) (hdet : ∀ y, (F y).det ≠ 0) :
    modulusFunctional R (fun p => F (modulusPoint d p)) ≤
      ∑ a, ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R', ‖modulusField F a y‖ₑ := by
  rw [modulusFunctional_eq hR hF hdet]
  refine iSup₂_le fun y hy => ?_
  have hsum : matrixOpNorm (F y) + matrixOpNorm (F y)⁻¹ +
      ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖ ≤
        ∑ a, |modulusField F a y| := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    exact add_le_add (add_le_add (matrixOpNorm_le_sum _) (matrixOpNorm_le_sum _))
      (norm_fderiv_toEuclideanCLM_le hF y)
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Real.enorm_eq_ofReal_abs]
  exact le_iSup (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' => ‖modulusField F a y‖ₑ)
    ⟨y, Metric.closedBall_subset_ball hRR hy⟩

private theorem modulusField_regular (hE' : IsSmoothContVersion hX β E')
    (a : (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d)) :
    Measurable (Function.uncurry fun ω => modulusField (E' 1 ω) a) ∧
      ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (modulusField (E' 1 ω) a) := by
  have hEm : Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) => E' 1 q.1 q.2 := hE'.1.2.2.1 1
  match a with
  | .inl (i, j) =>
    exact ⟨(measurable_pi_apply j).comp ((measurable_pi_apply i).comp hEm),
      fun ω => hE'.2.1 1 ω i j⟩
  | .inr (.inl (i, j)) =>
    exact ⟨(measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_matrix_inv hEm)),
      fun ω => Separable.contDiff_radon_matrix_inv (hE'.2.1 1 ω) (hE'.2.2 1 ω) i j⟩
  | .inr (.inr (i, j, e)) =>
    exact ⟨Smooth.measurable_spatial_partial (f := fun ω y => E' 1 ω y i j)
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hEm))
        (fun ω => (hE'.2.1 1 ω i j).differentiable (by simp)) _,
      fun ω => ((hE'.2.1 1 ω i j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const⟩

private theorem lintegral_modulusField_lt_top (hE' : IsSmoothContVersion hX β E')
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) {p : ℕ} (hp : d < p)
    {R : ℝ} (hR : 0 < R)
    (a : (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d)) :
    ∫⁻ ω, (⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖modulusField (E' 1 ω) a y‖ₑ ^ p) ∂P < ∞ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  choose C hC using fun k : ℕ => hE'.derivative_moment_bounds hd hS hΩ hne hk₀ k p hp1 1
  have hof {g : Ω → ℝ} {c : ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hg : Integrable (fun ω => g ω ^ (p : ℝ)) P)
      (hc : ∫ ω, g ω ^ (p : ℝ) ∂P ≤ c) :
      ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂P ≤ ENNReal.ofReal c := by
    simp only [← Real.rpow_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun ω => Real.rpow_nonneg (hg0 ω) _)]
    exact ENNReal.ofReal_le_ofReal hc
  have hfwd (k : ℕ) (x i j) : ∫⁻ ω, ENNReal.ofReal
      (‖iteratedFDeriv ℝ k (fun y => E' 1 ω y i j) x‖ ^ p) ∂P ≤ ENNReal.ofReal (C k) := by
    obtain ⟨h₁, h₂, h₃⟩ := hC k 1 le_rfl x i j
    refine hof (fun _ => norm_nonneg _) h₁ (le_trans (le_add_of_nonneg_right ?_) h₃)
    exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hinv (k : ℕ) (x i j) : ∫⁻ ω, ENNReal.ofReal
      (‖iteratedFDeriv ℝ k (fun y => (E' 1 ω y)⁻¹ i j) x‖ ^ p) ∂P ≤ ENNReal.ofReal (C k) := by
    obtain ⟨h₁, h₂, h₃⟩ := hC k 1 le_rfl x i j
    refine hof (fun _ => norm_nonneg _) h₂ (le_trans (le_add_of_nonneg_left ?_) h₃)
    exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  let K := max 0 (max (C 0) (max (C 1) (C 2)))
  have hK0 : 0 ≤ K := le_max_left _ _
  have hK (k : ℕ) (hk : k ≤ 2) : ENNReal.ofReal (C k) ≤ ENNReal.ofReal K := by
    apply ENNReal.ofReal_le_ofReal
    interval_cases k <;> simp [K]
  obtain ⟨hm, hs⟩ := modulusField_regular hE' a
  refine lintegral_iSup_ball_lt_top (f := fun ω => modulusField (E' 1 ω) a) hm hs hp hK0
    (fun x => ?_) (fun x => ?_) hR
  · match a with
    | .inl (i, j) =>
      have h := (hfwd 0 x i j).trans (hK 0 (by omega))
      simp only [norm_iteratedFDeriv_zero] at h
      exact h
    | .inr (.inl (i, j)) =>
      have h := (hinv 0 x i j).trans (hK 0 (by omega))
      simp only [norm_iteratedFDeriv_zero] at h
      exact h
    | .inr (.inr (i, j, e)) =>
      refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) ?_ p)).trans ((hfwd 1 x i j).trans (hK 1 (by omega)))
      rw [norm_iteratedFDeriv_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)
  · match a with
    | .inl (i, j) =>
      have h := (hfwd 1 x i j).trans (hK 1 (by omega))
      simp only [norm_iteratedFDeriv_one] at h
      exact h
    | .inr (.inl (i, j)) =>
      have h := (hinv 1 x i j).trans (hK 1 (by omega))
      simp only [norm_iteratedFDeriv_one] at h
      exact h
    | .inr (.inr (i, j, e)) =>
      refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) ?_ p)).trans ((hfwd 2 x i j).trans (hK 2 le_rfl))
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact norm_fderiv_partial_le (hE'.2.1 1 ω i j) x e

private theorem enorm_modulusField_smul_le {c : ℝ} (hc : 0 < c)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun y => F y i j) (hdet : ∀ y, (F y).det ≠ 0)
    (a : (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖modulusField (fun y => c • F y) a y‖ₑ ≤ ENNReal.ofReal (max c c⁻¹) * ‖modulusField F a y‖ₑ := by
  have key {b z w : ℝ} (hb : 0 < b) (hbc : b ≤ max c c⁻¹) (hw : w = b * z) :
      ‖w‖ₑ ≤ ENNReal.ofReal (max c c⁻¹) * ‖z‖ₑ := by
    rw [hw, enorm_mul, Real.enorm_eq_ofReal hb.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbc) _
  match a with
  | .inl (i, j) => exact key hc (le_max_left _ _) rfl
  | .inr (.inl (i, j)) =>
    refine key (inv_pos.2 hc) (le_max_right _ _) ?_
    let _ := invertibleOfNonzero hc.ne'
    change (c • F y)⁻¹ i j = c⁻¹ * (F y)⁻¹ i j
    rw [Matrix.inv_smul (F y) c (isUnit_iff_ne_zero.2 (hdet y)), invOf_eq_inv]
    rfl
  | .inr (.inr (i, j, e)) =>
    refine key hc (le_max_left _ _) ?_
    change fderiv ℝ (fun y' => c * F y' i j) y (EuclideanSpace.single e 1) =
      c * fderiv ℝ (fun y' => F y' i j) y (EuclideanSpace.single e 1)
    rw [fderiv_const_mul ((hF i j).differentiable (by simp) y)]
    rfl

private theorem bandModulus_zero_ae (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') :
    ∀ᵐ ω ∂P, bandModulus hE' 0 ω 0 = modulusFunctional (3 * Real.sqrt d) fun p =>
      detOneFlow σS2 σΩ2 β E' 1 ω (modulusPoint d p) := by
  filter_upwards [ae_all_iff.2 fun p => detOneFlow_initial_ae hd hk₀ hk₀1 hE' (modulusPoint d p)]
    with ω hω
  rw [bandModulus_eq_modulusFunctional hd]
  congr 1
  funext p
  have hp : (0 : EuclideanSpace ℝ (Fin d)) + Real.exp (-(((0 : ℕ) : ℝ≥0) : ℝ)) • modulusPoint d p =
      modulusPoint d p := by simp
  unfold bandFlow
  rw [hp, Nat.cast_zero, zero_add, hω p, inv_one, Matrix.mul_one]

private theorem lintegral_bandModulus_zero_lt_top (hE' : IsSmoothContVersion hX β E')
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) {p : ℕ} (hp : d < p) :
    ∫⁻ ω, bandModulus hE' 0 ω 0 ^ (p : ℝ) ∂P < ∞ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hR : 0 < 3 * Real.sqrt d := by positivity
  let R' := 3 * Real.sqrt d + 1
  let c := Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (1 : ℝ≥0) / 2)
  let K := ENNReal.ofReal (max c c⁻¹)
  let I := (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d × Fin d)
  let S (a : I) (ω : Ω) := ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R',
    ‖modulusField (E' 1 ω) a y‖ₑ ^ p
  have hSfin (a : I) : ∫⁻ ω, S a ω ∂P < ∞ :=
    lintegral_modulusField_lt_top hE' hd hS hΩ hne hk₀ hp (by positivity) a
  have hbound : ∀ᵐ ω ∂P, bandModulus hE' 0 ω 0 ^ (p : ℝ) ≤
      ((Finset.univ : Finset I).card : ℝ≥0∞) ^ ((p : ℝ) - 1) * (K ^ (p : ℝ) * ∑ a, S a ω) := by
    filter_upwards [bandModulus_zero_ae hd (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hE'] with ω hω
    rw [hω]
    have h := modulusFunctional_le_sum (d := d) hR (lt_add_one (3 * Real.sqrt d))
      (F := fun y => detOneFlow σS2 σΩ2 β E' 1 ω y)
      (fun i j => contDiff_const.mul (hE'.2.1 1 ω i j)) (detOneFlow_det_ne_zero hE' 1 ω)
    refine (ENNReal.rpow_le_rpow h (Nat.cast_nonneg p)).trans
      ((ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp1).trans ?_)
    gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h₁ : (⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R',
        ‖modulusField (fun y => detOneFlow σS2 σΩ2 β E' 1 ω y) a y‖ₑ) ≤
        K * ⨆ y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R',
          ‖modulusField (E' 1 ω) a y‖ₑ :=
      iSup_le fun y => (enorm_modulusField_smul_le (Real.exp_pos _) (hE'.2.1 1 ω)
        (hE'.2.2 1 ω) a y).trans (mul_le_mul_right (le_iSup
          (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' =>
            ‖modulusField (E' 1 ω) a y‖ₑ) y) _)
    refine (ENNReal.rpow_le_rpow h₁ (Nat.cast_nonneg p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg p),
      Energy.bands_iSup_rpow _ (zero_lt_one.trans_le hp1)]
    simp only [S, ENNReal.rpow_natCast]
  refine (lintegral_mono_ae hbound).trans_lt ?_
  have hcard : ((Finset.univ : Finset I).card : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hp1) (ENNReal.natCast_ne_top _)
  have hKt : K ^ (p : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg p) ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hcard, lintegral_const_mul' _ _ hKt]
  refine ENNReal.mul_lt_top hcard.lt_top (ENNReal.mul_lt_top hKt.lt_top ?_)
  have hSm (a : I) : Measurable (S a) := by
    obtain ⟨hm, hs⟩ := modulusField_regular hE' a
    exact compFlow_measurable_iSup
      (A := fun (y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R') ω =>
        ‖modulusField (E' 1 ω) a y‖ₑ ^ p)
      (fun y => ((hm.comp (measurable_id.prodMk measurable_const)).enorm).pow_const p)
      (fun ω => (ENNReal.continuous_pow p).comp ((hs ω).continuous.comp continuous_subtype_val).enorm)
  rw [lintegral_finsetSum _ fun a _ => hSm a]
  exact ENNReal.sum_lt_top.2 fun a _ => hSfin a

/-- **Moments of the band modulus** (`12-spectra.tex:49`): all orders, with a constant which depends
only on `(d, 𝖢, β, k₀)` and the order. -/
theorem exists_lintegral_bandModulus_rpow_le (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        ∫⁻ ω, bandModulus hE' i ω x ^ p ∂P ≤ ENNReal.ofReal C := by
  by_cases h : ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ ∧
      ∃ (Ω : Type uLaw) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsSmoothContVersion hX β E'
  · obtain ⟨φ, hk₀, Ω, _, P, _, X, hX, E', hE'⟩ := h
    obtain ⟨N, hN⟩ := exists_nat_gt (max p d)
    have hNd : d < N := by exact_mod_cast (le_max_right p (d : ℝ)).trans_lt hN
    have hfin : ∫⁻ ω, bandModulus hE' 0 ω 0 ^ p ∂P < ∞ := by
      refine (lintegral_mono fun ω => (?_ : _ ≤ 1 + bandModulus hE' 0 ω 0 ^ (N : ℝ))).trans_lt ?_
      · rcases le_total (bandModulus hE' 0 ω 0) 1 with h1 | h1
        · exact (ENNReal.rpow_le_one h1 hp.le).trans le_self_add
        · exact (ENNReal.rpow_le_rpow_of_exponent_le h1
            ((le_max_left _ _).trans hN.le)).trans le_add_self
      · rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
          lintegral_bandModulus_zero_lt_top hE' hd hS hΩ hne hk₀ hNd⟩
    refine ⟨(∫⁻ ω, bandModulus hE' 0 ω 0 ^ p ∂P).toReal + 1, by positivity, ?_⟩
    intro φ' hk₀' Ω' _ P' _ X' hX' F' hF' i x
    have hid := (identDistrib_bandModulus hd (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hF' hE'
      i 0 x 0).comp (ENNReal.continuous_rpow_const (y := p)).measurable
    refine hid.lintegral_eq.trans_le ?_
    exact (ENNReal.ofReal_toReal hfin.ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  · refine ⟨1, one_pos, fun φ hk₀ Ω _ P _ X hX E' hE' i x => ?_⟩
    exact absurd ⟨φ, hk₀, Ω, _, P, _, X, hX, E', hE'⟩ h

/-- **Tail of the band modulus**: `P (Υ_i(x) > e^u) ≤ C_p e^{-p u}`. -/
theorem exists_measure_bandModulus_gt_le (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hE' : IsSmoothContVersion hX β E') (i : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ),
        P {ω | ENNReal.ofReal (Real.exp u) < bandModulus hE' i ω x} ≤
          ENNReal.ofReal (C * Real.exp (-(p * u))) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_bandModulus_rpow_le hd hS hΩ hne β k₀ hp
  refine ⟨C, hC, fun φ hk₀ Ω _ P _ X hX E' hE' i x u => ?_⟩
  have hm := (measurable_bandModulus_apply hd (hk₀.apply_zero hd) hE' i x).pow_const p
  have h0 : ENNReal.ofReal (Real.exp (p * u)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsub : {ω | ENNReal.ofReal (Real.exp u) < bandModulus hE' i ω x} ⊆
      {ω | ENNReal.ofReal (Real.exp (p * u)) ≤ bandModulus hE' i ω x ^ p} := by
    intro ω hω
    have := ENNReal.rpow_le_rpow (le_of_lt hω) hp.le
    rwa [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le, ← Real.exp_mul, mul_comm u] at this
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hm.aemeasurable h0
    ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    mul_comm C, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul_right (h φ hk₀ P X hX E' hE' i x) _

end MatrixChaos.Spectra
