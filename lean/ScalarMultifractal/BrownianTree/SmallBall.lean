module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.frobNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import MatrixChaos.Angular.SmallTime.Expansion
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Double.Limit.Cascade
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import MatrixChaos.Frozen.identDistrib_mul_brownianSL
import MatrixChaos.Tensor.Gaussian.LinearImage
import MatrixChaos.Tensor.Gaussian.SecondMoments
import ScalarMultifractal.SigmaOne.Law.Upper

/-! # Small balls of the entries of the matrix Brownian motion

Source: *The multifractal structure*, `sections/11-increments.tex:71`. The source bounds the density of `F₁ζ/|F₁ζ|` on
the sphere through the spherical harmonics. Here `P[|f · F₁ζ| ≤ ρ]` is bounded, uniformly in the unit vectors `f, ζ`,
by the first step of a short time `s`: `F₁ = A B` in law with `A, B` independent copies of `F_s` and `F_{1-s}`, and
`f · A w = f · w + f · G_s w + O(s)` in `L²`, where `f · G_s w` is Gaussian with variance at least `s/(d+2)` for a
unit vector `w`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
/-- A Gaussian variable of variance at least `v > 0` puts mass at most `2r/√v` on an interval of
half-length `r`. -/
private theorem measure_abs_add_le_of_gaussian {X : Ω → ℝ} (hX : HasGaussianLaw X P) {v : ℝ}
    (hv : 0 < v) (hvar : v ≤ Var[X; P]) (c r : ℝ) :
    P {ω | |c + X ω| ≤ r} ≤ ENNReal.ofReal (2 * r / Real.sqrt v) := by
  have hV : 0 < Var[X; P] := hv.trans_le hvar
  have hset : {ω | |c + X ω| ≤ r} = X ⁻¹' Set.Icc (-c - r) (-c + r) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
    hX.map_eq_gaussianReal, gaussianReal_apply _ (Real.toNNReal_pos.2 hV).ne']
  have hpdf (x : ℝ) : gaussianPDF P[X] Var[X; P].toNNReal x ≤ ENNReal.ofReal (Real.sqrt v)⁻¹ := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, Real.coe_toNNReal _ hV.le]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans ?_
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    · refine inv_anti₀ (Real.sqrt_pos.2 hv) (Real.sqrt_le_sqrt ?_)
      nlinarith only [Real.pi_gt_three, hvar, hV]
  refine (lintegral_mono hpdf).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

private theorem dotProduct_sq_le (f w : Fin d → ℝ) : (f ⬝ᵥ w) ^ 2 ≤ (f ⬝ᵥ f) * (w ⬝ᵥ w) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f w
  simpa only [dotProduct, ← sq] using h

/-- `|v · B w| ≤ |v| |B|_F` for a unit vector `w`. -/
theorem abs_dotProduct_mulVec_le (v : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ w = 1) : |v ⬝ᵥ (B *ᵥ w)| ≤ euclidNorm v * frobNorm B := by
  refine (Real.abs_le_sqrt (dotProduct_sq_le v (B *ᵥ w))).trans ?_
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [Real.sqrt_mul hv]
  exact mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_frobNorm hw) (Real.sqrt_nonneg _)

private noncomputable def dotMulVecLinear (f w : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun M := f ⬝ᵥ (M *ᵥ w)
  map_add' M N := by rw [add_mulVec, dotProduct_add]
  map_smul' c M := by rw [smul_mulVec, dotProduct_smul]; rfl

/-- `f · G_s w` is Gaussian with variance at least `s/(d+2)` for unit vectors `f, w`. -/
private theorem variance_dotProduct_ge (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s : ℝ≥0) {f w : Fin d → ℝ} (hf : f ⬝ᵥ f = 1) (hw : w ⬝ᵥ w = 1) :
    HasGaussianLaw (fun ω ↦ f ⬝ᵥ (G s ω *ᵥ w)) P ∧
      (s : ℝ) / (d + 2) ≤ Var[fun ω ↦ f ⬝ᵥ (G s ω *ᵥ w); P] := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < (d : ℝ) - 1 := by linarith
  have hgp : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  have hgl : HasGaussianLaw (G s) P := hgp.hasGaussianLaw_eval s
  have hlaw : HasGaussianLaw (fun ω ↦ f ⬝ᵥ (G s ω *ᵥ w)) P :=
    Tensor.hasGaussianLaw_linearMap_matrix hgl (dotMulVecLinear f w)
  refine ⟨hlaw, ?_⟩
  have hcov : HasCov P (G s) (isoTensor d (s / 2) (s / 2)) := by
    convert hG.cov s using 1
    funext i j k l
    simp only [isoTensor, lambdaS, lambdaOmega]
    ring
  have hexp (ω : Ω) : (f ⬝ᵥ (G s ω *ᵥ w)) ^ 2 =
      ∑ i, ∑ k, f i * f k * ((G s ω *ᵥ w) i * (G s ω *ᵥ w) k) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hint (i k : Fin d) : Integrable (fun ω ↦ f i * f k *
      ((G s ω *ᵥ w) i * (G s ω *ᵥ w) k)) P :=
    ((Tensor.memLp_mulVec_of_hasCov hcov w i).integrable_mul
      (Tensor.memLp_mulVec_of_hasCov hcov w k)).const_mul _
  have hmean : ∫ ω, f ⬝ᵥ (G s ω *ᵥ w) ∂P = 0 := by
    simp only [dotProduct, mulVec]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun j _ ↦
      ((hcov.1 i j).1.integrable one_le_two).mul_const _).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      ((hcov.1 i j).1.integrable one_le_two).mul_const _]
    simp only [integral_mul_const, (hcov.1 _ _).2, zero_mul, Finset.sum_const_zero, mul_zero]
  have hentry (i k : Fin d) : ∫ ω, (G s ω *ᵥ w) i * (G s ω *ᵥ w) k ∂P = _ :=
    congrFun (congrFun (Tensor.matrixIntegral_vecMulVec_of_hasCov_isoTensor hcov w) i) k
  rw [variance_of_integral_eq_zero hlaw.aemeasurable hmean]
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint i k]
  simp only [integral_finsetSum _ fun k _ ↦ hint _ k, integral_const_mul, hentry,
    Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.one_apply, hw,
    mul_one]
  have hsum (a b : ℝ) : ∑ i, ∑ k, f i * f k * (a * (if i = k then 1 else 0) + b * (w i * w k)) =
      a * (f ⬝ᵥ f) + b * (f ⬝ᵥ w) ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [dotProduct, dotProduct, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, hf, mul_one]
  have hc : (f ⬝ᵥ w) ^ 2 ≤ 1 := by simpa only [hf, hw, one_mul] using dotProduct_sq_le f w
  have key : (lambdaS d (s / 2) + lambdaOmega d (s / 2)) / 2 +
      ((lambdaS d (s / 2) - lambdaOmega d (s / 2)) / 2 - lambdaS d (s / 2) / d) * (f ⬝ᵥ w) ^ 2 =
      s / (d + 2) + 2 * s / ((d - 1) * (d + 2)) * (1 - (f ⬝ᵥ w) ^ 2) := by
    simp only [lambdaS, lambdaOmega]
    field_simp
    ring
  rw [key]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 hc))

/-- One short step: `P[|f · F_s w| ≤ r] ≤ η` for some `s ≤ 1` and `r > 0`, for all unit vectors. -/
private theorem exists_measure_step_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {η : ℝ}
    (hη : 0 < η) : ∃ s : ℝ≥0, s ≤ 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ f w : Fin d → ℝ, f ⬝ᵥ f = 1 →
      w ⬝ᵥ w = 1 → P {ω | |f ⬝ᵥ (brownianSL hG s ω *ᵥ w)| ≤ r} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, HC⟩ := integral_frobNorm_brownianSL_sub_one_sub_sq_le hd hG
  have hD : 0 < Real.sqrt ((d : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  set θ := η / (8 * Real.sqrt ((d : ℝ) + 2)) with hθ
  have hθ0 : 0 < θ := by positivity
  set s₀ := min 1 (η * θ ^ 2 / (2 * (C + 1))) with hs₀
  have hs0 : 0 < s₀ := by positivity
  let s : ℝ≥0 := ⟨s₀, hs0.le⟩
  have hs1 : s ≤ 1 := min_le_left _ _
  obtain ⟨hi, hI⟩ := HC s hs1
  have hr : 0 < θ * Real.sqrt s₀ := mul_pos hθ0 (Real.sqrt_pos.2 hs0)
  refine ⟨s, hs1, θ * Real.sqrt s₀, hr, fun f w hf hw ↦ ?_⟩
  set r := θ * Real.sqrt s₀ with hr'
  let R (ω : Ω) := brownianSL hG s ω - 1 - G s ω
  obtain ⟨hgauss, hvar⟩ := variance_dotProduct_ge hd hG s hf hw
  have hsub : {ω | |f ⬝ᵥ (brownianSL hG s ω *ᵥ w)| ≤ r} ⊆
      {ω | |f ⬝ᵥ w + f ⬝ᵥ (G s ω *ᵥ w)| ≤ 2 * r} ∪ {ω | r ^ 2 ≤ frobNorm (R ω) ^ 2} := by
    intro ω hω
    by_cases h : r ≤ frobNorm (R ω)
    · exact Or.inr (pow_le_pow_left₀ hr.le h 2)
    · refine Or.inl ?_
      have h1 := abs_dotProduct_mulVec_le f (R ω) hw
      rw [euclidNorm, hf, Real.sqrt_one, one_mul] at h1
      have h2 : f ⬝ᵥ w + f ⬝ᵥ (G s ω *ᵥ w) =
          f ⬝ᵥ (brownianSL hG s ω *ᵥ w) - f ⬝ᵥ (R ω *ᵥ w) := by
        simp only [R, sub_mulVec, one_mulVec, dotProduct_sub]
        ring
      have hω' : |f ⬝ᵥ (brownianSL hG s ω *ᵥ w)| ≤ r := hω
      change |_| ≤ _
      rw [h2]
      exact (abs_sub _ _).trans (by linarith [not_le.1 h])
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hg := measure_abs_add_le_of_gaussian hgauss (v := s₀ / (d + 2)) (by positivity) hvar
    (f ⬝ᵥ w) (2 * r)
  have hge : 2 * (2 * r) / Real.sqrt (s₀ / (d + 2)) = η / 2 := by
    rw [Real.sqrt_div hs0.le, hr', hθ]
    have := (Real.sqrt_pos.2 hs0).ne'
    field_simp
    norm_num
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (.of_forall fun ω ↦ sq_nonneg (frobNorm (R ω))) hi (r ^ 2)
  have hm' : P.real {ω | r ^ 2 ≤ frobNorm (R ω) ^ 2} ≤ η / 2 := by
    refine le_of_mul_le_mul_left (hm.trans (hI.trans ?_)) (pow_pos hr 2)
    have h3 : s₀ * (2 * (C + 1)) ≤ η * θ ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [hr', mul_pow, Real.sq_sqrt hs0.le]
    change C * s₀ ^ 2 ≤ _
    nlinarith only [h3, hs0, hC]
  rw [hge] at hg
  have hm2 : P {ω | r ^ 2 ≤ frobNorm (R ω) ^ 2} ≤ ENNReal.ofReal (η / 2) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hm'
  refine (add_le_add hg hm2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- `P[|F_t ζ| ≤ κ] ≤ κ` for a unit vector `ζ`, from `E|F_t ζ|⁻¹ ≤ 1`. -/
private theorem measure_euclidNorm_mulVec_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) {ζ : Fin d → ℝ} (hζ : ζ ⬝ᵥ ζ = 1) {κ : ℝ} (hκ : 0 < κ) :
    P {ω | euclidNorm (brownianSL hG t ω *ᵥ ζ) ≤ κ} ≤ ENNReal.ofReal κ := by
  obtain ⟨hi, hI⟩ := (hasLaw_log_norm_brownianSL hd hG hζ t).2 (-1)
  obtain ⟨V, -, -, hdet, hFV⟩ := SigmaOne.Law.exists_transpose_version hd hG
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : ∫ ω, euclidNorm (brownianSL hG t ω *ᵥ ζ) ^ (-1 : ℝ) ∂P ≤ 1 := by
    rw [hI, chatAExp_eq hd]
    refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ?_ t.coe_nonneg)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (.of_forall fun ω ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) (-1 : ℝ)) hi κ⁻¹
  have hm' : P.real {ω | κ⁻¹ ≤ euclidNorm (brownianSL hG t ω *ᵥ ζ) ^ (-1 : ℝ)} ≤ κ := by
    have h := hm.trans hle
    rwa [inv_mul_le_iff₀ hκ, mul_one] at h
  refine (measure_mono_ae ?_).trans ((ofReal_measureReal (measure_ne_top P _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hm'))
  filter_upwards [hFV t] with ω hω hN
  have hF : (brownianSL hG t ω).det ≠ 0 := by
    rw [hω, det_transpose, hdet]
    exact one_ne_zero
  have hpos : 0 < euclidNorm (brownianSL hG t ω *ᵥ ζ) := by
    refine Real.sqrt_pos.2 ((Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).lt_of_ne' fun h ↦ ?_)
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hF (dotProduct_self_eq_zero.1 h)
    rw [hz, zero_dotProduct] at hζ
    exact zero_ne_one hζ
  change κ⁻¹ ≤ _
  rw [Real.rpow_neg_one]
  exact inv_anti₀ hpos hN

/-- For every `η > 0` there is `ρ > 0` with `P[|f · F₁ ζ| ≤ ρ] ≤ η` for all unit vectors `f, ζ`. -/
theorem exists_measure_dotProduct_brownianSL_one_le (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ f ζ : Fin d → ℝ, f ⬝ᵥ f = 1 → ζ ⬝ᵥ ζ = 1 →
      P {ω | |f ⬝ᵥ (brownianSL hG 1 ω *ᵥ ζ)| ≤ ρ} ≤ ENNReal.ofReal η := by
  obtain ⟨s, hs, r, hr, H⟩ := exists_measure_step_le hd hG (half_pos hη)
  have hκ : 0 < η / 2 := half_pos hη
  refine ⟨r * (η / 2), mul_pos hr hκ, fun f ζ hf hζ ↦ ?_⟩
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := {A | |f ⬝ᵥ (A *ᵥ ζ)| ≤ r * (η / 2)}
  have hcont : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ |f ⬝ᵥ (A *ᵥ ζ)| :=
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).abs
  have hS : MeasurableSet S := (isClosed_le hcont continuous_const).measurableSet
  let A (p : Ω × Ω) := brownianSL hG s p.1
  let B (p : Ω × Ω) := brownianSL hG (1 - s) p.2
  have hFs := (brownianSL hG s).measurable
  have hFt := (brownianSL hG (1 - s)).measurable
  have hA : IdentDistrib A (brownianSL hG s) (P.prod P) P :=
    ⟨(hFs.comp measurable_fst).aemeasurable, hFs.aemeasurable, by
      rw [show A = brownianSL hG s ∘ Prod.fst from rfl, ← Measure.map_map hFs measurable_fst,
        measurePreserving_fst.map_eq]⟩
  have hB : IdentDistrib B (brownianSL hG (1 - s)) (P.prod P) P :=
    ⟨(hFt.comp measurable_snd).aemeasurable, hFt.aemeasurable, by
      rw [show B = brownianSL hG (1 - s) ∘ Prod.snd from rfl, ← Measure.map_map hFt measurable_snd,
        measurePreserving_snd.map_eq]⟩
  have hAB := identDistrib_mul_brownianSL hd hG s (1 - s) hA hB (indepFun_prod hFs hFt)
  rw [add_tsub_cancel_of_le hs] at hAB
  have hT : MeasurableSet {p : Ω × Ω | brownianSL hG s p.1 * brownianSL hG (1 - s) p.2 ∈ S} := by
    have hmul : Continuous fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        q.1 * q.2 := continuous_fst.matrix_mul continuous_snd
    exact (hmul.measurable.comp ((hFs.comp measurable_fst).prodMk (hFt.comp measurable_snd))) hS
  have heq : P {ω | |f ⬝ᵥ (brownianSL hG 1 ω *ᵥ ζ)| ≤ r * (η / 2)} =
      (P.prod P) {p : Ω × Ω | brownianSL hG s p.1 * brownianSL hG (1 - s) p.2 ∈ S} :=
    (hAB.measure_mem_eq hS).symm
  rw [heq, Measure.prod_apply_symm hT]
  let E : Set Ω := {ω | euclidNorm (brownianSL hG (1 - s) ω *ᵥ ζ) ≤ η / 2}
  have hE : MeasurableSet E := by
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ euclidNorm (A *ᵥ ζ) :=
      ((continuous_id.matrix_mulVec continuous_const).dotProduct
        (continuous_id.matrix_mulVec continuous_const)).sqrt
    exact hFt ((isClosed_le hc continuous_const).measurableSet)
  have hpt (ω : Ω) : P ((fun x ↦ (x, ω)) ⁻¹'
      {p : Ω × Ω | brownianSL hG s p.1 * brownianSL hG (1 - s) p.2 ∈ S}) ≤
      ENNReal.ofReal (η / 2) + E.indicator 1 ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact prob_le_one.trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      set N := euclidNorm (brownianSL hG (1 - s) ω *ᵥ ζ) with hN
      have hN' : η / 2 < N := not_le.1 hω
      have hN0 : 0 < N := hκ.trans hN'
      have hu : (N⁻¹ • (brownianSL hG (1 - s) ω *ᵥ ζ)) ⬝ᵥ
          (N⁻¹ • (brownianSL hG (1 - s) ω *ᵥ ζ)) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, ← SigmaOne.Law.euclidNorm_sq_eq_dotProduct, ← hN]
        simp only [smul_eq_mul]
        field_simp
      refine (measure_mono fun x hx ↦ ?_).trans (H f _ hf hu)
      have hx' : |f ⬝ᵥ ((brownianSL hG s x * brownianSL hG (1 - s) ω) *ᵥ ζ)| ≤ r * (η / 2) := hx
      change |_| ≤ r
      rw [mulVec_smul, dotProduct_smul, mulVec_mulVec, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos hN0, inv_mul_le_iff₀ hN0, mul_comm N]
      exact hx'.trans (mul_le_mul_of_nonneg_left hN'.le hr.le)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one hE]
  refine (add_le_add_right (measure_euclidNorm_mulVec_le hd hG (1 - s) hζ hκ) _).trans_eq ?_
  rw [← ENNReal.ofReal_add hκ.le hκ.le, add_halves]

end ScalarMultifractal.BrownianTree
