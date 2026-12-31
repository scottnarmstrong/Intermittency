module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Double.Coupling.Variance
import MatrixChaos.Composition.Double.Coupling.KernelTaylor
import MatrixChaos.Composition.Instance.Covariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Moments of the jets of the increments, uniformly in the horizon

For `0 ≤ u ≤ u'` and `h = u' - u`, with constants depending only on `d` and `Q`
(`sections/07-pf-composition.tex:58, 60-69`):
* `E|ΔW(x)|^m ≤ c (e^{-2u} h)^{m/2}`,
* `E‖DΔW(x)‖^m ≤ c h^{m/2}`,
* `E‖DΔW(x) - DΔW(y)‖² ≤ c h e^{2u'} |x - y|²`,
for `m ∈ {2, 4}`. The generic bounds for flow drivers have constants growing with the horizon; these do
not.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private theorem couple_gaussian_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hg : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = 0) (q : ℕ) {B : ℝ}
    (hB : ∫ ω, X ω ^ 2 ∂P ≤ B) :
    Integrable (fun ω => |X ω| ^ q) P ∧
      (∫ ω, |X ω| ^ q ∂P) ≤ (∫ z, |z| ^ q ∂gaussianReal 0 1) * B ^ ((q : ℝ) / 2) := by
  let := hg.isProbabilityMeasure
  have hvar : Var[X; P] ≤ B := by
    simpa only [variance_eq_integral hg.aemeasurable, hm, sub_zero] using hB
  let c := Real.sqrt (Var[X; P])
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : (NNReal.mk (c ^ 2) (sq_nonneg c)) = (Var[X; P]).toNNReal := by
    ext
    simp [c, Real.sq_sqrt (variance_nonneg X P), Real.toNNReal_of_nonneg (variance_nonneg X P)]
  refine ⟨by simpa only [Real.norm_eq_abs] using
    (hg.memLp (p := (q : ℝ≥0∞)) (ENNReal.natCast_ne_top q)).integrable_norm_pow', ?_⟩
  have hmap : P.map X = (gaussianReal 0 1).map (c * ·) := by
    rw [hg.map_eq_gaussianReal, hm, gaussianReal_map_const_mul, hc₂, mul_zero, mul_one]
  calc
    _ = ∫ z, |z| ^ q ∂(P.map X) := (integral_map hg.aemeasurable (by fun_prop)).symm
    _ = c ^ q * (∫ z, |z| ^ q ∂gaussianReal 0 1) := by
      rw [hmap, integral_map (by fun_prop : Measurable (c * ·)).aemeasurable (by fun_prop)]
      simp_rw [abs_mul, abs_of_nonneg hc, mul_pow, integral_const_mul]
    _ ≤ _ := by
      rw [mul_comm, show c = (Var[X; P]) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_natCast, ← Real.rpow_mul (variance_nonneg X P),
        show (1 / 2 : ℝ) * q = q / 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (variance_nonneg X P) hvar (by positivity))
        (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

private theorem couple_norm_le_sum (v : E d) : ‖v‖ ≤ ∑ i : Fin d, |v i| :=
  calc
    ‖v‖ = ‖∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)‖ := by
      congr 1
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      simp [norm_smul, Real.norm_eq_abs])

private theorem couple_opNorm_le_sum (L : E d →L[ℝ] E d) :
    ‖L‖ ≤ ∑ p : Fin d × Fin d, |L (EuclideanSpace.single p.1 1) p.2| := by
  rw [Fintype.sum_prod_type]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ a : Fin d, v a • EuclideanSpace.single a (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  calc ‖L v‖ = ‖∑ a : Fin d, v a • L (EuclideanSpace.single a 1)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ a : Fin d, ‖v a • L (EuclideanSpace.single a 1)‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin d, ‖v‖ * ∑ i : Fin d, |L (EuclideanSpace.single a 1) i| :=
        Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (PiLp.norm_apply_le v a) (couple_norm_le_sum _) (norm_nonneg _)
            (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- The `q`-th power of a sum of `n` terms. -/
private theorem couple_pow_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {q : ℕ}
    (hq : 1 ≤ q) : (∑ i, f i) ^ q ≤ (Fintype.card ι : ℝ) ^ (q - 1) * ∑ i, f i ^ q := by
  have := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := f) (fun i _ => hf i) (q - 1)
  rwa [Nat.sub_add_cancel hq, Finset.card_univ] at this


private theorem couple_fderiv_coord {F : E d → E d} (hF : Differentiable ℝ F) (x e : E d)
    (i : Fin d) : iteratedFDeriv ℝ 1 (fun z => F z i) x (fun _ => e) = fderiv ℝ F x e i := by
  rw [iteratedFDeriv_one_apply]
  exact congrArg (fun L : E d →L[ℝ] ℝ => L e)
    (((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv)

/-- A random vector dominated by an `ℓ¹` sum of centred Gaussian coordinates with variances at most
`b j T` has `q`-th moment at most `card^{q-1} M_q (∑ b_j^{q/2}) T^{q/2}`. -/
private theorem couple_lintegral_pow_le {Ω G ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [NormedAddCommGroup G] {Y : Ω → G} {Z : ι → Ω → ℝ} {b : ι → ℝ} {T : ℝ}
    (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, HasGaussianLaw (Z j) P) (hm : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (hv : ∀ j, ∫ ω, Z j ω ^ 2 ∂P ≤ b j * T) (hT : 0 ≤ T) (hY : ∀ ω, ‖Y ω‖ ≤ ∑ j, |Z j ω|)
    {q : ℕ} (hq : 1 ≤ q) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (q - 1) *
      ((∫ z, |z| ^ q ∂gaussianReal 0 1) * ((∑ j, b j ^ ((q : ℝ) / 2)) * T ^ ((q : ℝ) / 2)))) := by
  set M := ∫ z, |z| ^ q ∂gaussianReal 0 1
  have hmom := fun j => couple_gaussian_pow (hg j) (hm j) q (hv j)
  have hint : Integrable (fun ω => ∑ j, |Z j ω| ^ q) P :=
    integrable_finsetSum _ fun j _ => (hmom j).1
  have hpt : ∀ ω, ‖Y ω‖ ^ q ≤ (Fintype.card ι : ℝ) ^ (q - 1) * ∑ j, |Z j ω| ^ q := fun ω =>
    (pow_le_pow_left₀ (norm_nonneg _) (hY ω) q).trans
      (couple_pow_sum_le (fun j => abs_nonneg _) hq)
  calc ∫⁻ ω, ‖Y ω‖ₑ ^ q ∂P ≤ ∫⁻ ω, ENNReal.ofReal
        ((Fintype.card ι : ℝ) ^ (q - 1) * ∑ j, |Z j ω| ^ q) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, (Fintype.card ι : ℝ) ^ (q - 1) * ∑ j, |Z j ω| ^ q ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (.of_forall fun ω => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hmom j).1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j, ∫ ω, |Z j ω| ^ q ∂P ≤ ∑ j, M * (b j * T) ^ ((q : ℝ) / 2) :=
              Finset.sum_le_sum fun j _ => (hmom j).2
          _ = _ := by
              simp_rw [Real.mul_rpow (hb _) hT]
              rw [← Finset.mul_sum, ← Finset.sum_mul]

variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The second moment of a vector dominated by an `ℓ¹` sum of square-integrable coordinates. -/
private theorem couple_lintegral_sq_le {Ω G ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [NormedAddCommGroup G] {Y : Ω → G} {Z : ι → Ω → ℝ} {v : ι → ℝ}
    (hZ : ∀ j, MemLp (Z j) 2 P) (hv : ∀ j, ∫ ω, Z j ω ^ 2 ∂P ≤ v j)
    (hY : ∀ ω, ‖Y ω‖ ≤ ∑ j, |Z j ω|) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ j, v j) := by
  have hint : Integrable (fun ω => ∑ j, Z j ω ^ 2) P :=
    integrable_finsetSum _ fun j _ => (hZ j).integrable_sq
  have hpt : ∀ ω, ‖Y ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, Z j ω ^ 2 := fun ω => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hY ω) 2).trans ?_
    have := couple_pow_sum_le (f := fun j => |Z j ω|) (fun j => abs_nonneg _) (q := 2) (by norm_num)
    simpa only [sq_abs, show 2 - 1 = 1 from rfl, pow_one] using this
  calc ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ j, Z j ω ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, (Fintype.card ι : ℝ) * ∑ j, Z j ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (.of_forall fun ω => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hZ j).integrable_sq]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hv j) (by positivity)

/-- `E|ΔW(x)|^m ≤ c (e^{-2u} h)^{m/2}` for `m ∈ {2, 4}`, with `c` depending only on `Q`. -/
theorem exists_coupleJet_position (hQ : IsIsotropicDivFreeCov Q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ {u u' : ℝ≥0}, u ≤ u' → ∀ (x : EuclideanSpace ℝ (Fin d)) (m : ℕ), m = 2 ∨ m = 4 →
      ∫⁻ ω, ‖W u' ω x - W u ω x‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (c * (Real.exp (-2 * u) * ((u' - u : ℝ≥0) : ℝ)) ^ ((m : ℝ) / 2)) := by
  let C (m : ℕ) : ℝ := (d : ℝ) ^ (m - 1) * ((∫ z, |z| ^ m ∂gaussianReal 0 1) *
    ∑ i : Fin d, |Q 0 i i| ^ ((m : ℝ) / 2))
  have hC (m : ℕ) : 0 ≤ C m := by
    have : 0 ≤ ∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1 := integral_nonneg fun _ => by positivity
    positivity
  refine ⟨C 2 + C 4, add_nonneg (hC 2) (hC 4), fun {Ω} _ P W hW {u u'} hu x m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hg i : HasGaussianLaw (fun ω => (W u' ω x - W u ω x) i) P ∧
      ∫ ω, (W u' ω x - W u ω x) i ∂P = 0 := by
    simpa only [iteratedFDeriv_zero_apply] using
      hW.gaussian_iteratedFDeriv_increment u u' 0 i x (fun j => Fin.elim0 j)
  have hT : 0 ≤ Real.exp (-2 * u) * ((u' - u : ℝ≥0) : ℝ) := by positivity
  refine (couple_lintegral_pow_le (Z := fun i ω => (W u' ω x - W u ω x) i)
    (b := fun i => |Q 0 i i|) (T := Real.exp (-2 * u) * ((u' - u : ℝ≥0) : ℝ))
    (fun i => abs_nonneg _) (fun i => (hg i).1) (fun i => (hg i).2)
    (fun i => hW.integral_sq_increment_le hQ hu x i) hT
    (fun ω => couple_norm_le_sum _) hm1).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_fin]
  have : C m ≤ C 2 + C 4 := by
    rcases hm with rfl | rfl
    · exact le_add_of_nonneg_right (hC 4)
    · exact le_add_of_nonneg_left (hC 2)
  calc _ = C m * (Real.exp (-2 * u) * ((u' - u : ℝ≥0) : ℝ)) ^ ((m : ℝ) / 2) := by
        simp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

/-- `E‖DΔW(x)‖^m ≤ c h^{m/2}` for `m ∈ {2, 4}`, with `c` depending only on `Q`. -/
theorem exists_coupleJet_fderiv (hQ : IsIsotropicDivFreeCov Q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ {u u' : ℝ≥0}, u ≤ u' → ∀ (x : EuclideanSpace ℝ (Fin d)) (m : ℕ), m = 2 ∨ m = 4 →
      ∫⁻ ω, ‖fderiv ℝ (fun z => W u' ω z - W u ω z) x‖ₑ ^ m ∂P ≤
        ENNReal.ofReal (c * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2)) := by
  let R (p : Fin d × Fin d) : ℝ := |fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' p.2 p.2) z
    (EuclideanSpace.single p.1 1)) 0 (EuclideanSpace.single p.1 1)|
  let C (m : ℕ) : ℝ := ((d * d : ℕ) : ℝ) ^ (m - 1) * ((∫ z, |z| ^ m ∂gaussianReal 0 1) *
    ∑ p : Fin d × Fin d, R p ^ ((m : ℝ) / 2))
  have hC (m : ℕ) : 0 ≤ C m := by
    have : 0 ≤ ∫ z : ℝ, |z| ^ m ∂gaussianReal 0 1 := integral_nonneg fun _ => by positivity
    positivity
  refine ⟨C 2 + C 4, add_nonneg (hC 2) (hC 4), fun {Ω} _ P W hW {u u'} hu x m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hdiff (ω : Ω) : Differentiable ℝ (fun z => W u' ω z - W u ω z) := fun z =>
    (((hW.smooth u' ω).sub (hW.smooth u ω)).differentiable (by norm_num)) z
  have hg (p : Fin d × Fin d) : HasGaussianLaw (fun ω =>
      fderiv ℝ (fun z => W u' ω z - W u ω z) x (EuclideanSpace.single p.1 1) p.2) P ∧
      ∫ ω, fderiv ℝ (fun z => W u' ω z - W u ω z) x (EuclideanSpace.single p.1 1) p.2 ∂P = 0 := by
    simpa only [couple_fderiv_coord (hdiff _)] using
      hW.gaussian_iteratedFDeriv_increment u u' 1 p.2 x (fun _ => EuclideanSpace.single p.1 1)
  have hT : 0 ≤ ((u' - u : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  refine (couple_lintegral_pow_le (Z := fun p ω =>
      fderiv ℝ (fun z => W u' ω z - W u ω z) x (EuclideanSpace.single p.1 1) p.2)
    (b := R) (T := ((u' - u : ℝ≥0) : ℝ)) (fun p => abs_nonneg _) (fun p => (hg p).1)
    (fun p => (hg p).2) (fun p => ?_) hT (fun ω => couple_opNorm_le_sum _) hm1).trans ?_
  · have h := hW.integral_sq_fderiv_increment_eq hQ hu x (EuclideanSpace.single p.1 1) p.2
    simp only [couple_fderiv_coord (hdiff _)] at h
    rw [h]
    have := mul_le_mul_of_nonneg_right (neg_le_abs (fderiv ℝ (fun z => fderiv ℝ
      (fun z' => Q z' p.2 p.2) z (EuclideanSpace.single p.1 1)) 0 (EuclideanSpace.single p.1 1))) hT
    linarith
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  have : C m ≤ C 2 + C 4 := by
    rcases hm with rfl | rfl
    · exact le_add_of_nonneg_right (hC 4)
    · exact le_add_of_nonneg_left (hC 2)
  calc _ = C m * ((u' - u : ℝ≥0) : ℝ) ^ ((m : ℝ) / 2) := by
        simp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

/-- `E‖DΔW(x) - DΔW(y)‖² ≤ c h e^{2u'} |x - y|²`, with `c` depending only on `Q`
(the variant, `sections/07-pf-composition.tex:58`, with the quadratic bound). -/
theorem exists_coupleJet_sub (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ {u u' : ℝ≥0}, u ≤ u' → ∀ x y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖fderiv ℝ (fun z => W u' ω z - W u ω z) x -
          fderiv ℝ (fun z => W u' ω z - W u ω z) y‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (c * (((u' - u : ℝ≥0) : ℝ) * (Real.exp (2 * u') * ‖x - y‖ ^ 2))) := by
  obtain ⟨L, hL0, hL⟩ := hQ.exists_second_deriv_quadratic hd
  refine ⟨((d * d : ℕ) : ℝ) * ((d * d : ℕ) : ℝ) * (2 * L), by positivity,
    fun {Ω} _ P W hW {u u'} hu x y => ?_⟩
  have hdiff (ω : Ω) : Differentiable ℝ (fun z => W u' ω z - W u ω z) := fun z =>
    (((hW.smooth u' ω).sub (hW.smooth u ω)).differentiable (by norm_num)) z
  have hmem (z : EuclideanSpace ℝ (Fin d)) (p : Fin d × Fin d) : MemLp (fun ω =>
      fderiv ℝ (fun z' => W u' ω z' - W u ω z') z (EuclideanSpace.single p.1 1) p.2) 2 P := by
    simpa only [couple_fderiv_coord (hdiff _)] using
      (hW.gaussian_iteratedFDeriv_increment u u' 1 p.2 z
        (fun _ => EuclideanSpace.single p.1 1)).1.memLp_two
  let Z (p : Fin d × Fin d) (ω : Ω) : ℝ :=
    fderiv ℝ (fun z => W u' ω z - W u ω z) x (EuclideanSpace.single p.1 1) p.2 -
      fderiv ℝ (fun z => W u' ω z - W u ω z) y (EuclideanSpace.single p.1 1) p.2
  have hZ (p : Fin d × Fin d) : MemLp (Z p) 2 P := (hmem x p).sub (hmem y p)
  have hv (p : Fin d × Fin d) : ∫ ω, Z p ω ^ 2 ∂P ≤
      2 * L * (Real.exp (2 * u') * ‖x - y‖ ^ 2) * ((u' - u : ℝ≥0) : ℝ) := by
    have h := hW.integral_sq_fderiv_increment_sub_le hQ hu x y (EuclideanSpace.single p.1 1) p.2
      hL0 (hL p.2 p.2 p.1)
    simpa only [couple_fderiv_coord (hdiff _)] using h
  have hY (ω : Ω) : ‖fderiv ℝ (fun z => W u' ω z - W u ω z) x -
      fderiv ℝ (fun z => W u' ω z - W u ω z) y‖ ≤ ∑ p, |Z p ω| := by
    simpa [Z] using couple_opNorm_le_sum
      (fderiv ℝ (fun z => W u' ω z - W u ω z) x - fderiv ℝ (fun z => W u' ω z - W u ω z) y)
  refine (couple_lintegral_sq_le hZ hv hY).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_mul]
  ring

end MatrixChaos
