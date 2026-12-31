module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-! # Gaussian shift and rooted tails for a varying tilt (`12-spectra.tex:70`, `12-spectra.tex:137`, `12-spectra.tex:173-175`)

`L 0, L 1, …` is a path in `ℝ^d`, adapted to a filtration, whose increments are independent of the
past and have the exponential moments of a Gaussian vector of mean `ℓ` and covariance `k P_𝔞`. The
weight `variableTilt` tilts the `i`-th increment by `θ i ∈ 𝔞`. Under the weight the increments are
independent with mean `ℓ + k θ i` and covariance `k P_𝔞`, the path stays close to its mean, and an
event of the band `i` independent of the past costs at most the square root of its probability times
`e^{(k/2) |θ_i|²}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The density `w_n = ∏_{i<n} exp (θ_i · (L_{i+1} - L_i - ℓ) - (k/2) |θ_i|²)` of the tilt which
varies with the band (`12-spectra.tex:173`). -/
@[expose] noncomputable def variableTilt (d : ℕ) (hd : 2 ≤ d) (v : ℝ) (θ L : ℕ → Fin d → ℝ)
    (n : ℕ) : ℝ :=
  ∏ i ∈ range n, Real.exp (θ i ⬝ᵥ (L (i + 1) - L i - qrDrift d hd v) -
    spectraK d hd v / 2 * (θ i ⬝ᵥ θ i))

/-- The mean of `L_n - L_0` under the varying tilt. -/
@[expose] noncomputable def variableTiltMean (d : ℕ) (hd : 2 ≤ d) (v : ℝ) (θ : ℕ → Fin d → ℝ)
    (n : ℕ) : Fin d → ℝ :=
  ∑ i ∈ range n, (qrDrift d hd v + spectraK d hd v • θ i)

theorem variableTilt_pos (hd : 2 ≤ d) (v : ℝ) (θ L : ℕ → Fin d → ℝ) (n : ℕ) :
    0 < variableTilt d hd v θ L n :=
  prod_pos fun _ _ => Real.exp_pos _

theorem variableTilt_succ (hd : 2 ≤ d) (v : ℝ) (θ L : ℕ → Fin d → ℝ) (n : ℕ) :
    variableTilt d hd v θ L (n + 1) = variableTilt d hd v θ L n *
      Real.exp (θ n ⬝ᵥ (L (n + 1) - L n - qrDrift d hd v) -
        spectraK d hd v / 2 * (θ n ⬝ᵥ θ n)) :=
  prod_range_succ _ _

/-- For a constant tilt the density telescopes. -/
theorem variableTilt_const (hd : 2 ≤ d) (v : ℝ) (θ : Fin d → ℝ) (L : ℕ → Fin d → ℝ) (n : ℕ) :
    variableTilt d hd v (fun _ => θ) L n =
      Real.exp (θ ⬝ᵥ (L n - L 0 - (n : ℝ) • qrDrift d hd v) -
        spectraK d hd v * (θ ⬝ᵥ θ) / 2 * n) := by
  induction n with
  | zero => simp [variableTilt]
  | succ n ih =>
    rw [variableTilt_succ, ih, ← Real.exp_add]
    congr 1
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

theorem variableTiltMean_const (hd : 2 ≤ d) (v : ℝ) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) (n : ℕ) :
    variableTiltMean d hd v (fun _ => θ) n = (n : ℝ) • tiltPoint d hd v θ hθ := by
  simp only [variableTiltMean, sum_const, card_range, tiltPoint, Nat.cast_smul_eq_nsmul]

theorem projSumZero_dot_self_add {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) (b : Fin d → ℝ) :
    projSumZero d (θ + b) ⬝ᵥ projSumZero d (θ + b) =
      θ ⬝ᵥ θ + 2 * (b ⬝ᵥ θ) + projSumZero d b ⬝ᵥ projSumZero d b := by
  have hs : ∑ i, θ i = 0 := hθ
  have hp : projSumZero d (θ + b) = θ + projSumZero d b := by
    funext i
    simp only [projSumZero, Pi.add_apply, sum_add_distrib, hs, zero_add]
    ring
  have hc : projSumZero d b ⬝ᵥ θ = b ⬝ᵥ θ := by
    simp only [projSumZero, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum, hs, mul_zero, sub_zero]
  rw [hp, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm θ (projSumZero d b), hc]
  ring

theorem projSumZero_single_dot_le (hd : 2 ≤ d) (a : Fin d) (c : ℝ) :
    projSumZero d (Pi.single a c) ⬝ᵥ projSumZero d (Pi.single a c) ≤ c ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h : projSumZero d (Pi.single a c) ⬝ᵥ projSumZero d (Pi.single a c) = c ^ 2 - c ^ 2 / d := by
    have hs : ∑ j, (Pi.single a c : Fin d → ℝ) j = c := by simp
    have h1 : projSumZero d (Pi.single a c) =
        (Pi.single a c : Fin d → ℝ) - fun _ => c / d := by
      funext i
      simp only [projSumZero, hs, Pi.sub_apply]
    have h2 : (fun _ : Fin d => c / d) ⬝ᵥ (fun _ : Fin d => c / d) = c ^ 2 / d := by
      simp only [dotProduct, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2]
    simp only [single_dotProduct, dotProduct_single, Pi.single_eq_same]
    ring
  rw [h]
  linarith [div_nonneg (sq_nonneg c) (Nat.cast_nonneg (α := ℝ) d)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {L : ℕ → Ω → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
private theorem measurable_increment (hL : ∀ n, Measurable[ℱ n] (L n)) {i n : ℕ} (hi : i < n) :
    Measurable[ℱ n] fun ω => L (i + 1) ω - L i ω :=
  ((hL (i + 1)).mono (ℱ.mono hi) le_rfl).sub ((hL i).mono (ℱ.mono hi.le) le_rfl)

omit [IsProbabilityMeasure P] in
private theorem lintegral_mul_increment (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    {n : ℕ} {G : Ω → ℝ≥0∞} (hG : Measurable[ℱ n] G) {f : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, G ω * f (L (n + 1) ω - L n ω) ∂P =
      (∫⁻ ω, G ω ∂P) * ∫⁻ ω, f (L (n + 1) ω - L n ω) ∂P := by
  have hD : Measurable fun ω => L (n + 1) ω - L n ω :=
    (measurable_increment hL n.lt_succ_self).mono (ℱ.le _) le_rfl
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (ℱ.le n)
    hD.comap_le (hind n).symm hG (hf.comp (Measurable.of_comap_le le_rfl))

/-- Expectations of products of functions of the successive increments factor. -/
theorem lintegral_prod_increments (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    {f : ℕ → (Fin d → ℝ) → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    ∫⁻ ω, ∏ i ∈ range n, f i (L (i + 1) ω - L i ω) ∂P =
      ∏ i ∈ range n, ∫⁻ ω, f i (L (i + 1) ω - L i ω) ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [prod_range_succ]
    rw [← ih]
    exact lintegral_mul_increment hL hind
      (Finset.measurable_fun_prod _ fun i hi =>
        (hf i).comp (measurable_increment hL (mem_range.1 hi))) (hf n)

variable {hd : 2 ≤ d} {v : ℝ} {θ : ℕ → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
theorem measurable_variableTilt (hL : ∀ n, Measurable[ℱ n] (L n)) (n : ℕ) :
    Measurable[ℱ n] fun ω => variableTilt d hd v θ (fun i => L i ω) n := by
  refine Finset.measurable_fun_prod _ fun i hi => Real.measurable_exp.comp ?_
  refine Measurable.sub_const ?_ _
  have h := (measurable_increment hL (mem_range.1 hi)).sub_const (qrDrift d hd v)
  exact Finset.measurable_fun_sum _ fun a _ => ((measurable_pi_apply a).comp h).const_mul _

private theorem measurable_tiltFactor (a c : Fin d → ℝ) (r : ℝ) :
    Measurable fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp (a ⬝ᵥ (z - c) + r)) := by
  have h : Continuous fun z : Fin d → ℝ => Real.exp (a ⬝ᵥ (z - c) + r) := by fun_prop
  exact h.measurable.ennreal_ofReal

/-- **The Gaussian shift.** Under the varying tilt the increments are independent Gaussian vectors
with means `ℓ + k θ i` and covariance `k P_𝔞`; the statement is the joint exponential moment. -/
theorem lintegral_variableTilt_mul_exp (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) (b : ℕ → Fin d → ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n *
        Real.exp (∑ i ∈ range n, b i ⬝ᵥ (L (i + 1) ω - L i ω -
          (qrDrift d hd v + spectraK d hd v • θ i)))) ∂P =
      ENNReal.ofReal (Real.exp (∑ i ∈ range n,
        spectraK d hd v / 2 * (projSumZero d (b i) ⬝ᵥ projSumZero d (b i)))) := by
  let c (i : ℕ) := -(spectraK d hd v / 2 * (θ i ⬝ᵥ θ i)) - spectraK d hd v * (b i ⬝ᵥ θ i)
  let f (i : ℕ) (z : Fin d → ℝ) :=
    ENNReal.ofReal (Real.exp ((θ i + b i) ⬝ᵥ (z - qrDrift d hd v) + c i))
  have he (ω : Ω) : ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n *
      Real.exp (∑ i ∈ range n, b i ⬝ᵥ (L (i + 1) ω - L i ω -
        (qrDrift d hd v + spectraK d hd v • θ i)))) =
      ∏ i ∈ range n, f i (L (i + 1) ω - L i ω) := by
    rw [variableTilt, Real.exp_sum, ← prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    refine prod_congr rfl fun i _ => ?_
    simp only [f, c]
    rw [← Real.exp_add]
    congr 2
    simp only [add_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hstep (i : ℕ) : ∫⁻ ω, f i (L (i + 1) ω - L i ω) ∂P = ENNReal.ofReal (Real.exp
      (spectraK d hd v / 2 * (projSumZero d (b i) ⬝ᵥ projSumZero d (b i)))) := by
    simp only [f, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hlaw,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      projSumZero_dot_self_add (hθ i)]
    congr 2
    simp only [c]
    ring
  simp only [he]
  rw [lintegral_prod_increments hL hind (fun i => measurable_tiltFactor _ _ _), Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _]
  exact prod_congr rfl fun i _ => hstep i

/-- The varying tilt has mean one. -/
theorem lintegral_variableTilt (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) ∂P = 1 := by
  have h0 : projSumZero d 0 = 0 := by
    funext i
    simp [projSumZero]
  simpa [h0] using lintegral_variableTilt_mul_exp hL hind hlaw hθ (fun _ => 0) n

omit [IsProbabilityMeasure P] in
/-- The varying tilt is a martingale: a function of the past does not see later factors. -/
theorem lintegral_variableTilt_mul_past (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) {m n : ℕ} (hmn : m ≤ n) {g : Ω → ℝ≥0∞}
    (hg : Measurable[ℱ m] g) :
    ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) * g ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) m) * g ω ∂P := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    let f (z : Fin d → ℝ) := ENNReal.ofReal (Real.exp (θ n ⬝ᵥ (z - qrDrift d hd v) +
      -(spectraK d hd v / 2 * (θ n ⬝ᵥ θ n))))
    have he (ω : Ω) : ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) (n + 1)) * g ω =
        (ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) * g ω) *
          f (L (n + 1) ω - L n ω) := by
      rw [variableTilt_succ,
        ENNReal.ofReal_mul (variableTilt_pos hd v θ _ n).le, mul_right_comm]
      simp only [f, sub_eq_add_neg]
    have h1 : ∫⁻ ω, f (L (n + 1) ω - L n ω) ∂P = 1 := by
      have hs : ∑ i, θ n i = 0 := hθ n
      have hp : projSumZero d (θ n) = θ n := by
        funext i
        simp [projSumZero, hs]
      simp only [f, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hlaw,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hp, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    simp only [he]
    have hG : Measurable[ℱ n] fun ω =>
        ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) * g ω :=
      (measurable_variableTilt hL n).ennreal_ofReal.mul (hg.mono (ℱ.mono hmn) le_rfl)
    have hf : Measurable f := measurable_tiltFactor _ _ _
    rw [lintegral_mul_increment hL hind hG hf, h1, mul_one]

/-- An event of the band `i` which is independent of the past at `i` has weight at most
`e^{(k/2) |θ_i|²} P(A)^{1/2}` (conditional Cauchy-Schwarz, `12-spectra.tex:137`). -/
theorem lintegral_variableTilt_indicator_le (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) {i n : ℕ} (hi : i < n) {A : Set Ω}
    (hA : MeasurableSet[ℱ (i + 1)] A)
    (hAi : Indep (MeasurableSpace.generateFrom {A}) (ℱ i) P) :
    ∫⁻ ω in A, ENNReal.ofReal (variableTilt d hd v θ (fun j => L j ω) n) ∂P ≤
      ENNReal.ofReal (Real.exp (spectraK d hd v / 2 * (θ i ⬝ᵥ θ i))) * P A ^ (1 / 2 : ℝ) := by
  classical
  let k := spectraK d hd v
  let W (ω : Ω) := ENNReal.ofReal (variableTilt d hd v θ (fun j => L j ω) i)
  let f (r : ℝ) (z : Fin d → ℝ) := ENNReal.ofReal (Real.exp ((r • θ i) ⬝ᵥ (z - qrDrift d hd v) +
    -(r * (k / 2 * (θ i ⬝ᵥ θ i)))))
  have hAΩ : MeasurableSet A := ℱ.le _ _ hA
  have hW : Measurable[ℱ i] W :=
    (measurable_variableTilt (hd := hd) (v := v) (θ := θ) hL i).ennreal_ofReal
  have hWΩ : Measurable W := hW.mono (ℱ.le _) le_rfl
  have hD : Measurable fun ω => L (i + 1) ω - L i ω :=
    (measurable_increment hL i.lt_succ_self).mono (ℱ.le _) le_rfl
  have hW1 : ∫⁻ ω, W ω ∂P = 1 := lintegral_variableTilt hL hind hlaw hθ i
  have hf (r : ℝ) : Measurable (f r) := measurable_tiltFactor _ _ _
  have hf2 : ∫⁻ ω, f 2 (L (i + 1) ω - L i ω) ∂P = ENNReal.ofReal (Real.exp (k * (θ i ⬝ᵥ θ i))) := by
    have hs : ∑ a, (2 • θ i) a = 0 := by
      simp only [Pi.smul_apply, ← Finset.smul_sum, show ∑ a, θ i a = 0 from hθ i, smul_zero]
    have hp : projSumZero d ((2 : ℝ) • θ i) = (2 : ℝ) • θ i := by
      funext a
      simp only [projSumZero, Pi.smul_apply, ← Finset.smul_sum, show ∑ a, θ i a = 0 from hθ i,
        smul_zero, zero_div, sub_zero]
    simp only [f, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hlaw,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hp]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, k]
    congr 2
    ring
  have h2 : ∫⁻ ω, (W ω ^ (1 / 2 : ℝ) * f 1 (L (i + 1) ω - L i ω)) ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (Real.exp (k * (θ i ⬝ᵥ θ i))) := by
    have he (ω : Ω) : (W ω ^ (1 / 2 : ℝ) * f 1 (L (i + 1) ω - L i ω)) ^ (2 : ℝ) =
        W ω * f 2 (L (i + 1) ω - L i ω) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      simp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) zero_le_two, ← Real.exp_mul]
      congr 3
      simp only [smul_dotProduct, smul_eq_mul]
      ring
    simp only [he]
    rw [lintegral_mul_increment hL hind hW (hf 2), hW1, one_mul, hf2]
  have h3 : ∫⁻ ω, (W ω ^ (1 / 2 : ℝ) * A.indicator 1 ω) ^ (2 : ℝ) ∂P = P A := by
    have he (ω : Ω) : (W ω ^ (1 / 2 : ℝ) * A.indicator 1 ω) ^ (2 : ℝ) =
        W ω * A.indicator 1 ω := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      by_cases h : ω ∈ A <;> simp [h]
    simp only [he]
    refine (lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (ℱ.le i)
      (MeasurableSpace.generateFrom_le fun _ h => (Set.mem_singleton_iff.1 h).symm ▸ hAΩ) hAi.symm hW
      ((@measurable_one ℝ≥0∞ Ω _ (MeasurableSpace.generateFrom {A}) _).indicator
        (MeasurableSpace.measurableSet_generateFrom rfl))).trans ?_
    rw [hW1, one_mul, lintegral_indicator_one hAΩ]
  calc ∫⁻ ω in A, ENNReal.ofReal (variableTilt d hd v θ (fun j => L j ω) n) ∂P
      = ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun j => L j ω) n) *
          A.indicator 1 ω ∂P := by
        rw [← lintegral_indicator hAΩ]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ A <;> simp [h]
    _ = ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun j => L j ω) (i + 1)) *
          A.indicator 1 ω ∂P :=
        lintegral_variableTilt_mul_past hL hind hlaw hθ hi
          ((@measurable_one ℝ≥0∞ Ω _ (ℱ (i + 1)) _).indicator hA)
    _ = ∫⁻ ω, ((fun ω => W ω ^ (1 / 2 : ℝ) * f 1 (L (i + 1) ω - L i ω)) *
          fun ω => W ω ^ (1 / 2 : ℝ) * A.indicator 1 ω) ω ∂P := by
        refine lintegral_congr fun ω => ?_
        have hsq : W ω ^ (1 / 2 : ℝ) * W ω ^ (1 / 2 : ℝ) = W ω := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), add_halves,
            ENNReal.rpow_one]
        rw [variableTilt_succ, ENNReal.ofReal_mul (variableTilt_pos hd v θ _ i).le, Pi.mul_apply,
          mul_mul_mul_comm, hsq, ← mul_assoc]
        simp only [f, W, k, one_smul, one_mul, sub_eq_add_neg]
    _ ≤ (∫⁻ ω, (W ω ^ (1 / 2 : ℝ) * f 1 (L (i + 1) ω - L i ω)) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, (W ω ^ (1 / 2 : ℝ) * A.indicator 1 ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P .two_two
          ((hWΩ.pow_const _).mul ((hf 1).comp hD)).aemeasurable
          ((hWΩ.pow_const _).mul (measurable_one.indicator hAΩ)).aemeasurable
    _ = _ := by
        rw [h2, h3, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
          ← Real.exp_mul]
        congr 3
        simp only [k]
        ring

end MatrixChaos.Spectra
