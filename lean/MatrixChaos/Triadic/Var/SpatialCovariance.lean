module

public import MatrixChaos.Triadic.Var.MixedMoment
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.Probability.Moments.Variance
import MatrixChaos.Triadic.Mart.Spatial
import MatrixChaos.Common.FourierPos.Positivity
import MatrixChaos.Kernel.K2
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Spatial covariance at the first triadic scale -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal BigOperators

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β κ₀ : ℝ} {k₀ φ : (EuclideanSpace ℝ (Fin d)) → ℝ} {v : (EuclideanSpace ℝ (Fin d)) → Fin d → ℝ}

private theorem triadic_joint_entry_memLp {μ : Measure ((EuclideanSpace ℝ (Fin d)))} [IsFiniteMeasure μ]
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : Measurable (Function.uncurry (X 0)))
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Measurable F)
    (hF₂ : ∀ x, MemLp (fun ω => F (X 0 ω x)) 2 P) :
    MemLp (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => F (X 0 p.1 p.2)) 2 (P.prod μ) := by
  refine (memLp_two_iff_integrable_sq (hF.comp hXm).aestronglyMeasurable).2 ?_
  have hsq x := (memLp_two_iff_integrable_sq (hF₂ x).aestronglyMeasurable).1 (hF₂ x)
  refine (integrable_prod_iff' ((hF.pow_const 2).comp hXm).aestronglyMeasurable).2
    ⟨.of_forall fun x => hsq x, ?_⟩
  have he (x : (EuclideanSpace ℝ (Fin d))) :
      (∫ ω, ‖F (X 0 ω x) ^ 2‖ ∂P) = ∫ ω, ‖F (X 0 ω 0) ^ 2‖ ∂P :=
    ((identDistrib_triadicNoise_eval hX 0 x).comp (hF.pow_const 2).norm).integral_eq
  change Integrable (fun x => ∫ ω, ‖F (X 0 ω x) ^ 2‖ ∂P) μ
  simp only [he]
  exact integrable_const _

omit [IsProbabilityMeasure P] in
private theorem triadic_measurable_test_pairing
    {U : Ω → (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ}
    (hU : Measurable (Function.uncurry U)) (hv : Continuous v) (e : Fin d → ℝ) :
    Measurable (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => v p.2 ⬝ᵥ (U p.1 p.2 *ᵥ e)) := by
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (((continuous_apply i).comp hv).measurable.comp measurable_snd).mul
      (Finset.measurable_sum _ fun j _ =>
        ((((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hU).mul_const (e j)))

private theorem triadic_memLp_test_pairing {μ : Measure ((EuclideanSpace ℝ (Fin d)))} [IsFiniteMeasure μ]
    {U : Ω → (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ}
    (hU : ∀ i j, MemLp (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => U p.1 p.2 i j) 2 (P.prod μ))
    (hv : Continuous v) (hvc : HasCompactSupport v) (e : Fin d → ℝ) :
    MemLp (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => v p.2 ⬝ᵥ (U p.1 p.2 *ᵥ e)) 2 (P.prod μ) := by
  simp only [dotProduct, mulVec]
  refine memLp_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => ?_
  have hc : Continuous (fun x : (EuclideanSpace ℝ (Fin d)) => v x i) := (continuous_apply i : Continuous (fun w : Fin d → ℝ => w i)).comp hv
  have hs : HasCompactSupport (fun x : (EuclideanSpace ℝ (Fin d)) => v x i) :=
    hvc.comp_left (g := fun w : Fin d → ℝ => w i) (Pi.zero_apply i)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  have hw : MemLp (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => v p.2 i) ∞ (P.prod μ) :=
    MemLp.of_bound (hc.measurable.comp measurable_snd).aestronglyMeasurable C
      (.of_forall fun p => hC p.2)
  exact hw.fun_mul (memLp_finsetSum Finset.univ fun j _ => (hU i j).mul_const (e j))

private theorem triadic_integral_test_mul {μ : Measure ((EuclideanSpace ℝ (Fin d)))} [IsFiniteMeasure μ]
    {f g : Ω × (EuclideanSpace ℝ (Fin d)) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (P.prod μ)) (hg : MemLp g 2 (P.prod μ)) :
    (∫ ω, (∫ x, f (ω, x) ∂μ) * (∫ y, g (ω, y) ∂μ) ∂P) =
      ∫ x, ∫ y, ∫ ω, f (ω, x) * g (ω, y) ∂P ∂μ ∂μ := by
  let Y := fun ω => ∫ y, g (ω, y) ∂μ
  have hY : MemLp Y 2 P := memLp_two_integral_spatial hgm hg
  have hfY : Integrable (fun p : Ω × (EuclideanSpace ℝ (Fin d)) => f p * Y p.1) (P.prod μ) :=
    hf.integrable_mul (hY.comp_fst μ)
  calc
    _ = ∫ ω, ∫ x, f (ω, x) * Y ω ∂μ ∂P := by simp only [integral_mul_const, Y]
    _ = ∫ x, ∫ ω, f (ω, x) * Y ω ∂P ∂μ := integral_integral_swap hfY
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).prod_left_ae]
        with x hx
      have hmx : Measurable (fun ω : Ω => f (ω, x)) :=
        hfm.comp (measurable_id.prodMk measurable_const)
      have hfx : MemLp (fun ω => f (ω, x)) 2 P :=
        (memLp_two_iff_integrable_sq hmx.aestronglyMeasurable).2 hx
      calc
        _ = ∫ ω, ∫ y, f (ω, x) * g (ω, y) ∂μ ∂P := by simp only [integral_const_mul, Y]
        _ = _ := integral_integral_swap ((hfx.comp_fst μ).integrable_mul hg)

private theorem triadic_integral_linear_pair (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hm : Measurable (fun ω => X 0 ω 0)) (hk : SatisfiesK1 k₀)
    (x y : (EuclideanSpace ℝ (Fin d))) (e a b : Fin d → ℝ) :
    (∫ ω, (a ⬝ᵥ (exp (β • X 0 ω x) *ᵥ e)) * (b ⬝ᵥ (X 0 ω y *ᵥ e)) ∂P) =
      (k₀ (x - y) / k₀ 0) * (a ⬝ᵥ (triadicMixedMoment P (fun ω => X 0 ω 0) β e *ᵥ b)) := by
  have hU (i : Fin d) : MemLp (fun ω => (exp (β • X 0 ω x) *ᵥ e) i) 2 P := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun j _ =>
      (memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX 0 x) β i j
        (p := 2) (by norm_num)).mul_const (e j)
  have hV (i : Fin d) : MemLp (fun ω => (X 0 ω y *ᵥ e) i) 2 P := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun j _ =>
      (((hasCov_triadicNoise_eval hX 0 y).1 i j).1).mul_const (e j)
  have hmul (i j : Fin d) : Integrable (fun ω =>
      a i * b j * ((exp (β • X 0 ω x) *ᵥ e) i * (X 0 ω y *ᵥ e) j)) P :=
    ((hU i).integrable_mul (hV j)).const_mul _
  have hexp (ω : Ω) : (a ⬝ᵥ (exp (β • X 0 ω x) *ᵥ e)) * (b ⬝ᵥ (X 0 ω y *ᵥ e)) =
      ∑ i, ∑ j, a i * b j * ((exp (β • X 0 ω x) *ᵥ e) i * (X 0 ω y *ᵥ e) j) := by
    simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hmul i j))]
  conv_rhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hmul i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_triadic_mixed_pair hX hm hk]
  ring

private theorem triadic_centered_linear_test (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (x : (EuclideanSpace ℝ (Fin d))) (a e : Fin d → ℝ) :
    (∫ ω, a ⬝ᵥ (X 0 ω x *ᵥ e) ∂P) = 0 := by
  have hX₂ i j := ((hasCov_triadicNoise_eval hX 0 x).1 i j).1.integrable one_le_two
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    ((hX₂ i j).mul_const _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun j _ => ((hX₂ _ j).mul_const _).const_mul _),
    integral_const_mul, integral_mul_const, hX.centred, zero_mul, mul_zero, Finset.sum_const_zero]

private theorem triadic_kernel_pairing_ne_zero (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ κ₀ φ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v) (hv0 : v ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ((2 * β)⁻¹ • (A + Aᵀ)).PosDef) :
    (∫ x, ∫ y, (k₀ (x - y) / k₀ 0) * (v x ⬝ᵥ (A *ᵥ v y))) ≠ 0 := by
  let q (M : Matrix (Fin d) (Fin d) ℝ)
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (k₀ (p.1 - p.2) / k₀ 0) * (v p.1 ⬝ᵥ (M *ᵥ v p.2))
  let J (M : Matrix (Fin d) (Fin d) ℝ) := ∫ p, q M p ∂(volume.prod volume)
  have hc := (MatrixChaos.SatisfiesK2.satisfiesK1 hd hk).1
  have hint M : Integrable (q M) (volume.prod volume) := by
    have hcont : Continuous (q M) :=
      ((hc.comp (continuous_fst.sub continuous_snd)).div_const _).mul
        ((hv.continuous.comp continuous_fst).dotProduct
          (continuous_const.matrix_mulVec (hv.continuous.comp continuous_snd)))
    apply hcont.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (hvc.prod hvc) fun p hp => ?_
    have he : p.1 ∉ tsupport v ∨ p.2 ∉ tsupport v := by
      by_cases h : p.1 ∈ tsupport v
      · exact Or.inr fun h' => hp ⟨h, h'⟩
      · exact Or.inl h
    rcases he with h | h
    · simp only [q, image_eq_zero_of_notMem_tsupport h, zero_dotProduct, mul_zero]
    · simp only [q, image_eq_zero_of_notMem_tsupport h, mulVec_zero, dotProduct_zero, mul_zero]
  have hsym : J Aᵀ = J A := by
    have he (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        q Aᵀ p = q A p.swap := by
      have hk' : k₀ (p.1 - p.2) = k₀ (p.2 - p.1) := by
        rw [Kernel.k2_apply_sub hk p.1 p.2, Kernel.k2_apply_sub hk p.2 p.1]
        simp only [mul_comm (φ (_ - p.1))]
      simp only [q, Prod.fst_swap, Prod.snd_swap, hk', dotProduct_transpose_mulVec]
    calc
      _ = ∫ p, q A p.swap ∂(volume.prod volume) := integral_congr_ae (.of_forall he)
      _ = _ := integral_prod_swap (q A)
  have hlin : J ((2 * β)⁻¹ • (A + Aᵀ)) = (2 * β)⁻¹ * (J A + J Aᵀ) := by
    have he (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        q ((2 * β)⁻¹ • (A + Aᵀ)) p = (2 * β)⁻¹ * (q A p + q Aᵀ p) := by
      simp only [q, smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      ring
    simp only [J, he]
    rw [integral_const_mul, integral_add (hint A) (hint Aᵀ)]
  have hφ0 : φ ≠ 0 := by
    intro hz
    have hn := hk.2.2.2.2.2.1
    rw [hz] at hn
    simp at hn
  have hpos := FourierPos.integral_integral_convKernel_pos hk.2.1 hk.2.2.1 hk.2.2.2.1
    hφ0 hv hvc hv0 (a := 1) one_pos hA
  have hkernel (z : EuclideanSpace ℝ (Fin d)) : k₀ z / k₀ 0 = ∫ y, φ y * φ (y - z) := by
    rw [hk.2.2.2.2.2.2, Kernel.k2_apply_zero hk]
    exact mul_div_cancel_left₀ _ hk.1.ne'
  have hJpos : 0 < J ((2 * β)⁻¹ • (A + Aᵀ)) := by
    change 0 < ∫ p, q ((2 * β)⁻¹ • (A + Aᵀ)) p ∂(volume.prod volume)
    rw [integral_prod _ (hint _)]
    simpa only [q, hkernel, one_smul] using hpos
  rw [hlin, hsym] at hJpos
  intro hz
  have hJ0 : J A = 0 := (integral_prod (q A) (hint A)).trans hz
  simp only [hJ0, add_zero, mul_zero, lt_irrefl] at hJpos

/-- At the first scale the exponential test has positive variance when the symmetric
mixed moment, divided by the coupling, is positive definite. -/
theorem triadic_variance_zero_pos (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ κ₀ φ)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (Function.uncurry (X 0)))
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v) (hv0 : v ≠ 0)
    (e : Fin d → ℝ)
    (hA : let A := triadicMixedMoment P (fun ω => X 0 ω 0) β e
      ((2 * β)⁻¹ • (A + Aᵀ)).PosDef) :
    0 < variance (fun ω => ∫ x, v x ⬝ᵥ (exp (β • X 0 ω x) *ᵥ e)) P := by
  let K := tsupport v
  let μ := volume.restrict K
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hvc.measure_lt_top.ne
  let U := fun ω x => exp (β • X 0 ω x)
  let f := fun p : Ω × EuclideanSpace ℝ (Fin d) => v p.2 ⬝ᵥ (U p.1 p.2 *ᵥ e)
  let g := fun p : Ω × EuclideanSpace ℝ (Fin d) => v p.2 ⬝ᵥ (X 0 p.1 p.2 *ᵥ e)
  let Z := fun ω => ∫ x, f (ω, x) ∂μ
  let Y := fun ω => ∫ x, g (ω, x) ∂μ
  have hU : Measurable (Function.uncurry U) :=
    continuous_matrixExp.measurable.comp (hXm.const_smul β)
  have hfm : Measurable f := triadic_measurable_test_pairing hU hv.continuous e
  have hgm : Measurable g := triadic_measurable_test_pairing hXm hv.continuous e
  have hf : MemLp f 2 (P.prod μ) := triadic_memLp_test_pairing (fun i j => by
    have hentry : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => exp (β • M) i j) :=
      ((continuous_matrixExp.comp (continuous_id.const_smul β)).matrix_elem i j).measurable
    exact triadic_joint_entry_memLp hX hXm hentry fun x =>
      memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX 0 x) β i j (by norm_num))
    hv.continuous hvc e
  have hg : MemLp g 2 (P.prod μ) := triadic_memLp_test_pairing (fun i j =>
    triadic_joint_entry_memLp (μ := μ)
      (F := fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hX hXm
      ((measurable_pi_apply j).comp (measurable_pi_apply i))
      fun x => ((hasCov_triadicNoise_eval hX 0 x).1 i j).1) hv.continuous hvc e
  have hZ : MemLp Z 2 P := memLp_two_integral_spatial hfm hf
  have hY0 : (∫ ω, Y ω ∂P) = 0 := by
    rw [show (∫ ω, Y ω ∂P) = ∫ x, ∫ ω, g (ω, x) ∂P ∂μ from
      integral_integral_swap (hg.integrable one_le_two)]
    simp only [g, triadic_centered_linear_test hX, integral_zero]
  have hvar : 0 < variance Z P := by
    by_contra! h
    have hz : variance Z P = 0 := le_antisymm h (variance_nonneg _ _)
    have hZconst := ae_eq_integral_of_variance_eq_zero hZ hz
    have hZY : (∫ ω, Z ω * Y ω ∂P) = 0 := by
      calc
        _ = ∫ ω, (∫ z, Z z ∂P) * Y ω ∂P :=
          integral_congr_ae (hZconst.mono fun ω hω => congrArg (· * Y ω) hω)
        _ = 0 := by rw [integral_const_mul, hY0, mul_zero]
    have hZY' := triadic_integral_test_mul hfm hgm hf hg
    change (∫ ω, Z ω * Y ω ∂P) = _ at hZY'
    simp only [f, g, U] at hZY'
    simp_rw [triadic_integral_linear_pair hX hXm.of_uncurry_right
      (MatrixChaos.SatisfiesK2.satisfiesK1 hd hk)] at hZY'
    let A := triadicMixedMoment P (fun ω => X 0 ω 0) β e
    let q (x y : EuclideanSpace ℝ (Fin d)) := (k₀ (x - y) / k₀ 0) * (v x ⬝ᵥ (A *ᵥ v y))
    have hx x (hx : x ∉ K) : ∀ y, q x y = 0 := fun y => by
      simp only [q, image_eq_zero_of_notMem_tsupport hx, zero_dotProduct, mul_zero]
    have hy y (hy : y ∉ K) : ∀ x, q x y = 0 := fun x => by
      simp only [q, image_eq_zero_of_notMem_tsupport hy, mulVec_zero, dotProduct_zero, mul_zero]
    have he : (∫ x, ∫ y, q x y ∂μ ∂μ) = ∫ x, ∫ y, q x y := by
      simp_rw [μ, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy' => hy y hy' _)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx' => ?_
      simp only [hx x hx', integral_zero]
    exact (triadic_kernel_pairing_ne_zero hd hk hv hvc hv0 hA) (he.symm.trans (hZY'.symm.trans hZY))
  have he (ω : Ω) : Z ω = ∫ x, f (ω, x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [f, image_eq_zero_of_notMem_tsupport hx, zero_dotProduct]
  simpa only [show Z = (fun ω => ∫ x, v x ⬝ᵥ (exp (β • X 0 ω x) *ᵥ e)) from funext he]
    using hvar

end MatrixChaos.Triadic
