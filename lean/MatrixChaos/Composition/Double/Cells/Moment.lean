module

public import MatrixChaos.Composition.Double.Cells.Compare
public import MatrixChaos.Composition.Double.Cells.Cont
public import MatrixChaos.Composition.Double.Cells.Field
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.BackProv.Measurable
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Composition.Double.Limit.Law

/-! # Moments and oscillation of the cell averages of `E_u` (`sections/07-pf-composition.tex:73`)

For `r ≥ 0` with `∫₀ʳ g ≤ Λ` (e.g. `g = γ`, `γ r ≤ Λ`): the cell average `⨍_{Q} E_r` has the moments of a single value `E_r(y)`
(Jensen), and is `L²`-close, with error `O(γ)`, to the value `E_r(x)` at the centre of the cube.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The cell average of `E_r` has the moment bound of `E_r(y)`: for `n ≥ 2`,
`E |⨍_Q E_r|_F^n ≤ d^{n/2} e^{n(n-1)Λ/2}` if `∫₀ʳ g ≤ Λ` (continuous intensity `g ≥ 0`). -/
theorem integral_frobNorm_cellAverage_compE_pow_le_of_continuous (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hg0 : ∀ r, 0 ≤ g r) (hφ : IsCompFlow P W g φ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (n : ℕ) (hn : 2 ≤ n) {r Λ : ℝ} (_hr : 0 ≤ r)
    (hΛ : ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), g s.toNNReal ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r) ^ n) P ∧
      ∫ ω, frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r) ^ n ∂P ≤
        (d : ℝ) ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * Λ / 2) := by
  have hq : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := integral_frobNorm_cellAverage_sub_pow_le (P := P) (B := fun _ => 0)
    (X := fun ω y => compE φ 0 r.toNNReal ω y) (continuous_compE hφ _)
    (fun y i j => Matrix.measurable_iff.1 (hφ.measurable_compE zero_le y) i j)
    (fun _ _ => measurable_const) n x r (M := (d : ℝ) ^ ((n : ℝ) / 2) *
      Real.exp ((n : ℝ) * ((n : ℝ) - 1) * Λ / 2)) fun y _ => by
    obtain ⟨h1, h2⟩ := integral_frobNorm_rpow_compE_le_of_continuous hd hQ hW hg hg0 hφ hG₀ hq
      r.toNNReal y
    simp only [Real.rpow_natCast, sub_zero] at h1 h2 ⊢
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))⟩
    have : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    nlinarith
  simpa only [sub_zero] using this


/-- On the cube, `e^r |y - x| ≤ ½ √d`. -/
private theorem exp_mul_norm_sub_le {c y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hy : y ∈ cellCube c r) :
    Real.exp r * ‖y - c‖ ≤ Real.sqrt d / 2 := by
  have h2 : (Real.exp r * ‖y - c‖) ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hk (k : Fin d) : ‖(y - c) k‖ ^ 2 ≤ (Real.exp (-r) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using hy k) 2
    calc Real.exp r ^ 2 * ∑ k, ‖(y - c) k‖ ^ 2 ≤ Real.exp r ^ 2 * ∑ _k : Fin d, (Real.exp (-r) / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
      _ = d / 2 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          field_simp
          rw [mul_right_comm, ← Real.exp_add]; simp
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- **The cell average of `E_r` is `L²`-close to `E_r` at the centre**, with error `O(γ)`
(continuous intensity `0 ≤ g ≤ γ`, `∫₀ʳ g ≤ Λ`). -/
theorem integral_frobNorm_cellAverage_compE_sub_le_gen (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (Λ : ℝ) : ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, Continuous g → (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W g φ → ∀ r : ℝ, 0 ≤ r → ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), g s.toNNReal ≤ Λ →
      ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r -
        compE φ 0 r.toNNReal ω x) ^ 2) P ∧
        ∫ ω, frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r -
          compE φ 0 r.toNNReal ω x) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := integral_frobNorm_compE_sub_compE_le_gen hd hQ Λ
  refine ⟨C * (1 + (Real.sqrt d / 2) ^ 2), fun {Ω} _ P _ W hW γ hγ g hgc hg φ hφ r hr hrΛ x => ?_⟩
  have := integral_frobNorm_cellAverage_sub_pow_le (P := P) (X := fun ω y => compE φ 0 r.toNNReal ω y)
    (B := fun ω => compE φ 0 r.toNNReal ω x) (continuous_compE hφ _)
    (fun y i j => Matrix.measurable_iff.1 (hφ.measurable_compE zero_le y) i j)
    (fun i j => Matrix.measurable_iff.1 (hφ.measurable_compE zero_le x) i j) 2 x r
    (M := C * γ * (1 + (Real.sqrt d / 2) ^ 2)) fun y hy =>
    hC P W hW γ hγ g hgc hg φ hφ r.toNNReal hrΛ y x (Real.sqrt d / 2)
      (by rw [Real.coe_toNNReal _ hr]; exact exp_mul_norm_sub_le hy)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using this

/-- **The cell average of `E_r` is `L²`-close to `E_r` at the centre**, with error `O(γ)`
(constant intensity `γ`, `γ r ≤ Λ`). -/
theorem integral_frobNorm_cellAverage_compE_sub_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (Λ : ℝ) : ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W (fun _ => γ) φ → ∀ r : ℝ, 0 ≤ r → r ≤ Λ / γ →
      ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r -
        compE φ 0 r.toNNReal ω x) ^ 2) P ∧
        ∫ ω, frobNorm (cellAverage (compE φ 0 r.toNNReal ω) x r -
          compE φ 0 r.toNNReal ω x) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := integral_frobNorm_cellAverage_compE_sub_le_gen hd hQ Λ
  refine ⟨C, fun {Ω} _ P _ W hW γ hγ φ hφ r hr hrΛ x => hC P W hW γ hγ _ continuous_const
    (fun _ => ⟨hγ.le, le_rfl⟩) φ hφ r hr ?_ x⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.coe_toNNReal _ hr]
  exact (le_div_iff₀ hγ).1 hrΛ

omit [IsProbabilityMeasure P] in
/-- The cell average of `E_r` is a random matrix. -/
theorem measurable_cellAverage_compE {g : ℝ≥0 → ℝ} (hφ : IsCompFlow P W g φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measurable fun ω => cellAverage (compE φ 0 t ω) x r :=
  Matrix.measurable_iff.2 fun i j => measurable_cellAverage_apply (continuous_compE hφ t)
    (fun y i j => Matrix.measurable_iff.1 (hφ.measurable_compE zero_le y) i j) x r i j

/-- The tuple of cell averages `(⨍_{Q_i} E_{r_i})_i` has moments of all orders, bounded uniformly if
`∫₀^{r_i} g ≤ Λ` (continuous intensity `g ≥ 0`). -/
theorem integral_one_add_sum_frobNorm_cellAverage_compE_le_of_continuous (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hg0 : ∀ r, 0 ≤ g r) (hφ : IsCompFlow P W g φ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) (k : ℕ) {Λ : ℝ}
    (hΛ : ∀ i, ∫ s in (0 : ℝ)..((r i).toNNReal : ℝ), g s.toNNReal ≤ Λ) :
    Integrable (fun ω => (1 + ∑ i, frobNorm
        (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k) P ∧
      ∫ ω, (1 + ∑ i, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k ∂P ≤
        ((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
          Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))) := by
  have hmi (i : Fin m) := integral_frobNorm_cellAverage_compE_pow_le_of_continuous hd hQ hW hg hg0
    hφ hG₀ (k + 2) (by omega) (hr i) (hΛ i) (x i)
  have hmeas (i : Fin m) : Measurable fun ω => frobNorm
      (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i)) := by
    have := (continuous_frobNorm_rpow (d := d) zero_le_one).measurable.comp
      (measurable_cellAverage_compE hφ (r i).toNNReal (x i) (r i))
    simpa [Function.comp_def] using this
  obtain ⟨h1, h2⟩ := integrable_one_add_sum_frobNorm_pow
    (X := fun ω i => cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))
    (fun i => (hmeas i).aemeasurable) (n := k + 1) fun i => (hmi i).1
  have hs (ω : Ω) : 0 ≤ ∑ i, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i)) :=
    Finset.sum_nonneg fun _ _ => frobNorm_nonneg _
  have hb (ω : Ω) : (1 + ∑ i, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k ≤
      (1 + ∑ i, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ (k + 1 + 1) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (hs ω)) (by omega)
  have h0 (ω : Ω) : 0 ≤ (1 + ∑ i, frobNorm
      (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k :=
    pow_nonneg (add_nonneg zero_le_one (hs ω)) _
  refine ⟨h1.mono' ((measurable_const.add (Finset.measurable_sum _ fun i _ => hmeas i)).pow_const
    _).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (h0 ω)]
    exact hb ω
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall h0) h1
      (Filter.Eventually.of_forall hb)).trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
    calc ∑ i, ∫ ω, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i)) ^ (k + 1 + 1) ∂P
        ≤ ∑ _i : Fin m, (d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
            Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2) :=
          Finset.sum_le_sum fun i _ => (hmi i).2
      _ = _ := by simp

/-- The tuple of cell averages `(⨍_{Q_i} E_{r_i})_i` has moments of all orders, bounded uniformly in
`γ` if `γ r_i ≤ Λ`. -/
theorem integral_one_add_sum_frobNorm_cellAverage_compE_le (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) (k : ℕ) {Λ : ℝ} (hΛ : ∀ i, γ * r i ≤ Λ) :
    Integrable (fun ω => (1 + ∑ i, frobNorm
        (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k) P ∧
      ∫ ω, (1 + ∑ i, frobNorm (cellAverage (compE φ 0 (r i).toNNReal ω) (x i) (r i))) ^ k ∂P ≤
        ((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
          Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))) :=
  integral_one_add_sum_frobNorm_cellAverage_compE_le_of_continuous hd hQ hW continuous_const
    (fun _ => hγ.le) hφ hG₀ x r hr k fun i => by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.coe_toNNReal _ (hr i),
      mul_comm]
    exact hΛ i

end MatrixChaos
