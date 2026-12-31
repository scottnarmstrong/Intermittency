module

public import MatrixChaos.Separable.Radon1.Aligned
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Separable.Radon1.Covariance
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.sepChaos_spec
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # The finite-time second moment of the Radon correction

The weighted entry covariance from Section 8, line 39 is summed and integrated
over the cutoff support. Diagonal moments justify Fubini before using the
off-diagonal covariance estimate.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace Metric
open scoped NNReal ENat ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
private theorem radon_abs_product_bound {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) {C : ℝ} (hfC : ∫ ω, f ω ^ 2 ∂P ≤ C)
    (hgC : ∫ ω, g ω ^ 2 ∂P ≤ C) :
    (∫ ω, |f ω * g ω| ∂P) ≤ C := by
  calc
    (∫ ω, |f ω * g ω| ∂P) ≤ ∫ ω, (f ω ^ 2 + g ω ^ 2) / 2 ∂P := by
      apply integral_mono (hf.integrable_mul hg).abs
        ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
      intro ω
      change |f ω * g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2
      rw [abs_mul]
      nlinarith only [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    _ ≤ C := by
      rw [integral_div, integral_add hf.integrable_sq hg.integrable_sq]
      linarith only [hfC, hgC]

omit [IsProbabilityMeasure P] in
private theorem radon_sum_covariance {ι : Type*} [Fintype ι] {u v : ι → Ω → ℝ}
    (hu : ∀ i, MemLp (u i) 2 P) (hv : ∀ i, MemLp (v i) 2 P) {C : ℝ}
    (h : ∀ i j, |∫ ω, u i ω * v j ω ∂P| ≤ C) :
    |∫ ω, (∑ i, u i ω) * (∑ j, v j ω) ∂P| ≤ (Fintype.card ι : ℝ)^2 * C := by
  simp_rw [Fintype.sum_mul_sum]
  rw [integral_finsetSum _ (f := fun i ω => ∑ j, u i ω * v j ω)
    (fun i _ => integrable_finsetSum _ (f := fun j ω => u i ω * v j ω)
      fun j _ => (hu i).integrable_mul (hv j))]
  have he (i : ι) := integral_finsetSum (μ := P) Finset.univ
    (f := fun j ω => u i ω * v j ω) (fun j _ => (hu i).integrable_mul (hv j))
  simp_rw [he]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, C :=
      Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]; ring

private theorem radon_frob_secondMoment (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => frobNorm (E s ω x)) 2 P ∧
      ∫ ω, frobNorm (E s ω x) ^ 2 ∂P = d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * s) := by
  have hm : Measurable (fun ω => E s ω x) :=
    (hE.1 s).comp (measurable_id.prodMk measurable_const)
  have hc : Continuous (frobNorm (d := d)) := by
    simpa only [Real.rpow_one] using
      (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)
  have hi := fun i j => (sepMart_memLp_entry hE s x i j).integrable_sq
  have hK : kernelK k₀ s x x = s := by simp [kernelK, hk₁]
  refine ⟨(memLp_two_iff_integrable_sq (f := fun ω => frobNorm (E s ω x))
    (hc.measurable.comp hm).aestronglyMeasurable).2 ?_, ?_⟩
  · simp_rw [frobNorm_sq_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  · simp_rw [frobNorm_sq_eq_sum_entries]
    rw [integral_finsetSum _ (f := fun i ω => ∑ j, E s ω x i j ^ 2)
      (fun i _ => integrable_finsetSum _ (f := fun j ω => E s ω x i j ^ 2) fun j _ => hi i j)]
    have he (i : Fin d) := integral_finsetSum (μ := P) Finset.univ
      (f := fun j ω => E s ω x i j ^ 2) (fun j _ => hi i j)
    simp_rw [he]
    simpa only [hK, ← pow_two] using sepMart_integral_pairing hd hS hΩ hne hk hk₁ hE s x x

omit [IsProbabilityMeasure P] in
private theorem radon_spatial_secondMoment {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {Y : Ω → S → ℝ}
    (hm : Measurable (Function.uncurry Y)) (hY : ∀ x, MemLp (fun ω => Y ω x) 2 P)
    {B : ℝ} (hB : ∀ x, ∫ ω, Y ω x ^ 2 ∂P ≤ B)
    {K : S × S → ℝ} (hK : Integrable K (μ.prod μ))
    (hcov : ∀ᵐ p ∂(μ.prod μ), (∫ ω, Y ω p.1 * Y ω p.2 ∂P) ≤ K p)
    [IsFiniteMeasure P] :
    Integrable (fun ω => (∫ x, Y ω x ∂μ) ^ 2) P ∧
      (∫ ω, (∫ x, Y ω x ∂μ) ^ 2 ∂P) ≤ ∫ p, K p ∂(μ.prod μ) := by
  let g (q : (S × S) × Ω) := Y q.2 q.1.1 * Y q.2 q.1.2
  have hg : Measurable g :=
    (hm.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hm.comp (measurable_snd.prodMk measurable_fst.snd))
  have hi : Integrable g ((μ.prod μ).prod P) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2
      ⟨.of_forall fun p => (hY p.1).integrable_mul (hY p.2), ?_⟩
    refine (integrable_const B).mono'
      hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [g, Real.norm_eq_abs]
    exact radon_abs_product_bound (hY p.1) (hY p.2) (hB p.1) (hB p.2)
  have he (ω : Ω) : (∫ x, Y ω x ∂μ) ^ 2 = ∫ p, g (p, ω) ∂(μ.prod μ) := by
    change (∫ x, Y ω x ∂μ) ^ 2 = ∫ p, Y ω p.1 * Y ω p.2 ∂(μ.prod μ)
    rw [sq, integral_prod_mul]
  simp_rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  exact integral_mono_ae hi.integral_prod_left hK hcov

omit [IsProbabilityMeasure P] in
private theorem radon_kernel_support_integral {α : ℝ} (hd : 1 ≤ d) (hα : α < d)
    (s : ℝ≥0) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (B : ℝ)
    (hB : 0 ≤ B) :
    let μ := volume.restrict K
    let J := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      if Real.exp (s : ℝ) * ‖p.1 - p.2‖ < 1 then
        (Real.exp (s : ℝ) * ‖p.1 - p.2‖) ^ (-α) else 0
    Integrable (fun p => B * J p) (μ.prod μ) ∧
      (∫ p, B * J p ∂(μ.prod μ)) ≤
        B * (volume.real K * (Real.exp (-(d : ℝ) * s) *
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖z‖ ^ (-α))) := by
  intro μ J
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  let e := Real.exp (s : ℝ)
  let c := Real.exp (-(d : ℝ) * s) *
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖z‖ ^ (-α)
  have hJ := integral_radonCentered_kernel hd hα s
  have hnn (p) : 0 ≤ J p := by
    dsimp only [J]
    split <;> positivity
  have hm : Measurable J := by
    have hr : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        e * ‖p.1 - p.2‖) := continuous_const.mul (continuous_fst.sub continuous_snd).norm
    exact (hr.measurable.pow_const _).ite (measurableSet_lt hr.measurable measurable_const)
      measurable_const
  have hle (x) : ∫ y, J (x, y) ∂μ ≤ c := by
    exact (setIntegral_le_integral (hJ x).1 (.of_forall fun y => hnn (x, y))).trans_eq
      (hJ x).2
  have hi : Integrable J (μ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨.of_forall fun x => (hJ x).1.integrableOn, ?_⟩
    refine (integrable_const c).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hnn _)] using hle x
  refine ⟨hi.const_mul B, ?_⟩
  rw [integral_const_mul, integral_prod _ hi]
  refine mul_le_mul_of_nonneg_left ?_ hB
  simpa only [integral_const, smul_eq_mul, μ, measureReal_restrict_apply_univ] using
    integral_mono hi.integral_prod_left (integrable_const c) hle

private theorem radon_weighted_entry_sq (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀)
    (hk₁ : k₀ 0 = 1) (hE : IsJointVersion hX β E) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {A : Ω → ℝ}
    (hA : Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s] A)
    (hALp : MemLp A 2 P) {B : ℝ} (hB : 0 ≤ B) (hAsq : ∫ ω, A ω ^ 2 ∂P ≤ B) :
    let u := fun ω => A ω * (E t ω x * (E s ω x)⁻¹ - 1) i j
    MemLp u 2 P ∧ ∫ ω, u ω ^ 2 ∂P ≤ B * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * (↑(t - s) : ℝ)) := by
  intro u
  let Z := sepChaos (isSepNoise_restart hX s hk.1) β (t - s) (Real.exp (s : ℝ) • x)
  obtain ⟨hi, he⟩ := integral_radonCentered_band_mul_coefficient
    (hX := hX) (β := β) hk hk₁ s (t - s) x x i j i j (hA.pow_const 2) hALp.integrable_sq
  have hratio := sepChaos_band_eq_mul_inv_ae hd hX hk hk₁ β hE hst x
  have heq : (fun ω => u ω ^ 2) =ᵐ[P]
      fun ω => A ω ^ 2 * ((Z ω - 1) i j * (Z ω - 1) i j) := by
    filter_upwards [hratio] with ω hh
    change (A ω * (E t ω x * (E s ω x)⁻¹ - 1) i j) ^ 2 = _
    rw [hh, mul_pow, pow_two ((Z ω - 1) i j)]
  have hZ := (integral_radonCentered_entry_sq_le (hX := isSepNoise_restart hX s hk.1)
    (β := β) hd hS hΩ hne hk hk₁ (t - s) (Real.exp (s : ℝ) • x) i j).2
  have hLpZ : MemLp (fun ω => (Z ω - 1) i j) 2 P :=
    ((sepChaos_spec (isSepNoise_restart hX s hk.1) β (t - s)
      (Real.exp (s : ℝ) • x)).1.1 i j).sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
  have hum : AEStronglyMeasurable u P := (hALp.aestronglyMeasurable.mul
    hLpZ.aestronglyMeasurable).congr (hratio.mono fun ω hh => by
      change A ω * (Z ω - 1) i j = A ω * (E t ω x * (E s ω x)⁻¹ - 1) i j
      change E t ω x * (E s ω x)⁻¹ = Z ω at hh
      rw [hh])
  refine ⟨(memLp_two_iff_integrable_sq hum).2 (hi.congr heq.symm), ?_⟩
  rw [integral_congr_ae heq, he]
  change (∫ ω, A ω ^ 2 ∂P) * (∫ ω, (Z ω - 1) i j * (Z ω - 1) i j ∂P) ≤ _
  simp only [← sq]
  exact mul_le_mul hAsq hZ (integral_nonneg fun _ => sq_nonneg _) hB

private theorem radon_measurable_matrix_mul {S : Type*} [MeasurableSpace S]
    {F G : S → Matrix (Fin d) (Fin d) ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun x => F x * G x) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ =>
    (hF.eval_matrix (i := i) (j := k)).mul (hG.eval_matrix (i := k) (j := j))

private theorem radon_measurable_matrix_transpose {S : Type*} [MeasurableSpace S]
    {F : S → Matrix (Fin d) (Fin d) ℝ} (hF : Measurable F) :
    Measurable (fun x => (F x)ᵀ) :=
  Measurable.of_eval_matrix _ fun i j => hF.eval_matrix (i := j) (j := i)

private theorem radon_measurable_coefficient {S : Type*} [MeasurableSpace S]
    {T : Ω → S → Matrix (Fin d) (Fin d) ℝ} {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hT : Measurable (Function.uncurry T)) (hG : Measurable G) (x : S) (i j : Fin d) :
    Measurable (fun ω => (T ω x * (G ω)ᵀ) i j) := by
  have hpair : Measurable (fun ω : Ω => (ω, x)) := measurable_prodMk_right
  have hTx : Measurable (fun ω => T ω x) := hT.comp hpair
  exact (radon_measurable_matrix_mul hTx (radon_measurable_matrix_transpose hG)).eval_matrix

/-- Uniform in the terminal time, the square of the finite-time Radon correction
has expectation at most a dimension and exponent dependent constant times
the support volume and `exp (-(d - α) * s)`. -/
theorem integral_radonAligned_correction_sq_le (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    (hs : ∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E t ω x i j))
    (hdet : ∀ t ω x, (E t ω x).det ≠ 0)
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hχ : ∀ x, |χ x| ≤ 1) {s t : ℝ≥0} (hst : s ≤ t) :
    let α := β ^ 2 * tensorC σS2 σΩ2
    let R := fun ω => funPairing
      (fun x => testMatrix (radonAlignedTest χ (E s ω) (by omega) (hs s ω) (hdet s ω)) x *
        (E s ω x)ᵀ)
      (fun x => E t ω x * (E s ω x)⁻¹ - 1)
    Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ^ 2 ∂P) ≤
        ((d : ℝ)^5 * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖z‖ ^ (-α)) *
          volume.real (tsupport χ) * Real.exp (-(d - α) * s) := by
  intro α R
  let S := EuclideanSpace ℝ (Fin d)
  let K := tsupport χ
  let μ : Measure S := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 χ.hasCompactSupport.measure_lt_top.ne
  let h₁ := SatisfiesK2.satisfiesK1 hd hk
  let Ψ := fun ω => radonAlignedTest χ (E s ω) (by omega) (hs s ω) (hdet s ω)
  let A (ω : Ω) (x : S) := testMatrix (Ψ ω) x * (E s ω x)ᵀ
  let W (ω : Ω) (x : S) := E t ω x * (E s ω x)⁻¹ - 1
  let u (x : S) (i : Fin d × Fin d) (ω : Ω) := A ω x i.1 i.2 * W ω x i.1 i.2
  let Y (ω : Ω) (x : S) := ∑ i, u x i ω
  let B := (d : ℝ) * Real.exp (α * s)
  let D := B * Real.exp (α * (↑(t - s) : ℝ))
  have hnorm x := radon_frob_secondMoment hd hS hΩ hne h₁ hk₁ hE s x
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hΨm : Measurable[(ℱ s).prod inferInstance]
      (Function.uncurry fun ω x => testMatrix (Ψ ω) x) :=
    measurable_radonAlignedTest hX hk₁ hE s χ (by omega) (hs s) (hdet s)
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hEm (x : S) : Measurable[ℱ s] (fun ω => E s ω x) :=
    (stronglyMeasurable_sepChaos_filtration hX hk₁ β hE s x).measurable
  have hAm (x : S) (i : Fin d × Fin d) : Measurable[ℱ s] (fun ω => A ω x i.1 i.2) :=
    @radon_measurable_coefficient d Ω (ℱ s) S inferInstance
      (fun ω x => testMatrix (Ψ ω) x) (fun ω => E s ω x) hΨm (hEm x) x i.1 i.2
  have hA (x : S) (i : Fin d × Fin d) (ω : Ω) : |A ω x i.1 i.2| ≤ frobNorm (E s ω x) :=
    (abs_apply_le_frobNorm _ _ _).trans <|
      (frobNorm_radonAlignedTest_mul_transpose χ (E s ω) (by omega) (hs s ω)
        (hdet s ω) x).trans (mul_le_of_le_one_left (frobNorm_nonneg _) (hχ x))
  have hALp (x : S) (i : Fin d × Fin d) : MemLp (fun ω => A ω x i.1 i.2) 2 P := by
    apply (hnorm x).1.mono' ((hAm x i).mono (ℱ.le s) le_rfl).aestronglyMeasurable
    exact .of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg (E s ω x))] using hA x i ω
  have hAsq (x : S) (i : Fin d × Fin d) : (∫ ω, A ω x i.1 i.2 ^ 2 ∂P) ≤ B := by
    refine le_trans ?_ (hnorm x).2.le
    apply integral_mono (hALp x i).integrable_sq (hnorm x).1.integrable_sq
    intro ω
    change A ω x i.1 i.2 ^ 2 ≤ frobNorm (E s ω x) ^ 2
    rw [← sq_abs (A ω x i.1 i.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA x i ω) _
  have hΨm' : Measurable (Function.uncurry fun ω x => testMatrix (Ψ ω) x) :=
    hΨm.comp ((measurable_id'' (ℱ.le s)).prodMap measurable_id)
  have hAm' : Measurable (Function.uncurry A) :=
    radon_measurable_matrix_mul hΨm' (radon_measurable_matrix_transpose (hE.1 s))
  have hInv : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hWm : Measurable (Function.uncurry W) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    have h := radon_measurable_matrix_mul (hE.1 t) (hInv.comp (hE.1 s))
    exact (h.eval_matrix (i := i) (j := j)).sub measurable_const
  have hum (i : Fin d × Fin d) : Measurable (Function.uncurry fun ω x => u x i ω) :=
    (hAm'.eval_matrix (i := i.1) (j := i.2)).mul (hWm.eval_matrix (i := i.1) (j := i.2))
  have hu (x : S) (i : Fin d × Fin d) :
      MemLp (u x i) 2 P ∧ ∫ ω, u x i ω ^ 2 ∂P ≤ D :=
    radon_weighted_entry_sq hd hS hΩ hne h₁ hk₁ hE hst x i.1 i.2
      (hAm x i) (hALp x i) (by positivity) (hAsq x i)
  have hY (x : S) : MemLp (fun ω => Y ω x) 2 P :=
    memLp_finsetSum _ fun i _ => (hu x i).1
  have hYs (x : S) : ∫ ω, Y ω x ^ 2 ∂P ≤ (d : ℝ)^4 * D := by
    have h := radon_sum_covariance (fun i => (hu x i).1) (fun i => (hu x i).1) fun i j =>
      abs_integral_le_integral_abs.trans
        (radon_abs_product_bound (hu x i).1 (hu x j).1 (hu x i).2 (hu x j).2)
    have hcard : (Fintype.card (Fin d × Fin d) : ℝ)^2 = (d : ℝ)^4 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hcard] at h
    exact (le_abs_self _).trans (by simpa only [Y, sq] using h)
  let J (p : S × S) :=
    if Real.exp (s : ℝ) * ‖p.1 - p.2‖ < 1 then
      (Real.exp (s : ℝ) * ‖p.1 - p.2‖) ^ (-α) else 0
  have hcov (x y : S) (hxy : x ≠ y) :
      (∫ ω, Y ω x * Y ω y ∂P) ≤ ((d : ℝ)^4 * B) * J (x, y) := by
    have hentry (i j : Fin d × Fin d) : |∫ ω, u x i ω * u y j ω ∂P| ≤ B * J (x, y) := by
      let C := fun ω => A ω x i.1 i.2 * A ω y j.1 j.2
      have hh := abs_integral_radonCentered_ratio_mul_coefficient_le hd hS hΩ hne hk hk₁ hE hst
        hxy i.1 i.2 j.1 j.2 ((hAm x i).mul (hAm y j))
        ((hALp x i).integrable_mul (hALp y j))
      have he : (∫ ω, u x i ω * u y j ω ∂P) =
          ∫ ω, C ω * (W ω x i.1 i.2 * W ω y j.1 j.2) ∂P := by
        apply integral_congr_ae (.of_forall fun ω => ?_)
        dsimp only [u, C]
        ring
      rw [he]
      exact hh.2.trans (mul_le_mul_of_nonneg_right
        (abs_integral_le_integral_abs.trans
          (radon_abs_product_bound (hALp x i) (hALp y j) (hAsq x i) (hAsq y j)))
        (by split <;> positivity))
    have h := radon_sum_covariance (fun i => (hu x i).1) (fun i => (hu y i).1) hentry
    refine (le_abs_self _).trans (h.trans_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  have hne_ae : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have hp : MeasurableSet {p : S × S | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    exact (Measure.ae_prod_iff_ae_ae hp).2
      (.of_forall fun x => (μ.ae_ne x).mono fun _ h => Ne.symm h)
  have hJ := radon_kernel_support_integral (by omega : 1 ≤ d) hα s χ.hasCompactSupport
    ((d : ℝ)^4 * B) (by positivity)
  have hYm : Measurable (Function.uncurry Y) := Finset.measurable_fun_sum _ fun i _ => hum i
  have hF := radon_spatial_secondMoment (μ := μ) hYm hY hYs hJ.1
    (hne_ae.mono fun p hp => hcov p.1 p.2 hp)
  have hR (ω : Ω) : R ω = ∫ x, Y ω x ∂μ := by
    have hYf (x : S) : Y ω x = frob (A ω x) (W ω x) := by
      simp only [Y, u, frob_eq_sum_entries, Fintype.sum_prod_type]
    change (∫ x, frob (A ω x) (W ω x)) = _
    simp_rw [← hYf]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    have h0 (i j : Fin d) : Ψ ω i j x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx (tsupport_radonAlignedTest_subset _ _ _ _ _ i j h)
    simp only [Y, u, A, testMatrix, Matrix.mul_apply, Matrix.of_apply, h0, zero_mul,
      Finset.sum_const_zero]
  simp_rw [hR]
  refine ⟨hF.1, hF.2.trans (hJ.2.trans_eq ?_)⟩
  dsimp only [B, K]
  rw [show -(↑d - α) * (s : ℝ) = α * s + (-↑d) * s by ring, Real.exp_add]
  ring

end MatrixChaos.Separable
