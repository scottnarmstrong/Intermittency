module

public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import ScalarMultifractal.SigmaOne.Law.Moments
public import ScalarMultifractal.SigmaOne.Law.Weight
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Ito.Exist.StratL1
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import MatrixChaos.Noise.Moments2.Products
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Pointwise.Algebra
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # Growth of the triangular factor under the tilted law (Lemma 9.4)

Source: `sections/09-thin.tex:56`. With `Λ = φ · λ`, `z = ℓ + k φ` and `m ≥ max_i z_i`, the
quantities `E[e^{Λ(t)} |R_{pq}(t)|^r]` grow at most like `exp((c(φ) + r m + k r²) t)`, where
`E[e^{Λ(t)}] = exp(c(φ) t)`: the matrix of these moments at time one is upper triangular, its
diagonal is given by the Gaussian law of `λ`, and the column weights `K^p` with `K` large absorb
the other entries. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- The exponent of a perturbed tilt: `c(φ + r e_q) ≤ c(φ) + r z_q + k r² / 2`, `z = ℓ + k φ`. -/
theorem logDiagExponent_add_single_le (hd : 2 ≤ d) {φ : Fin d → ℝ} (hφ : ∑ i, φ i = 0)
    (r : ℝ) (q : Fin d) :
    logDiagExponent hd (φ + Pi.single q r) ≤ logDiagExponent hd φ +
      r * (ScalarMultifractal.qrDrift d hd q + (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * φ q) +
      (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) / 2 * r ^ 2 := by
  have h1 := mul_nonneg (Rate.rateVar_pos hd).le (show 0 ≤ r ^ 2 / (d : ℝ) by positivity)
  simp only [logDiagExponent, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
    Pi.add_apply, Finset.sum_add_distrib, hφ, Finset.sum_pi_single', Finset.mem_univ, ite_true,
    Pi.single_eq_same, zero_add]
  generalize (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) = k at h1 ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  linarith

/-- `e^{φ · λ(X)} σ₁(X)^r ≤ ∑_{p,q} e^{φ · λ(X)} |R_{pq}|^r`. -/
theorem exp_mul_matrixOpNorm_rpow_le [NeZero d] (φ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.det ≠ 0) :
    ENNReal.ofReal (Real.exp (φ ⬝ᵥ qrLog X hX)) * ENNReal.ofReal (matrixOpNorm X) ^ r ≤
      ∑ p, ∑ q, tiltEntry φ r p q X := by
  set R := (qrFrame X hX)ᵀ * X with hR
  have hfrob : frobNorm R ≤ ∑ x : Fin d × Fin d, |R x.1 x.2| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [frobNorm_sq_eq_sum_entries, ← Fintype.sum_prod_type' fun i j => R i j ^ 2]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun x : Fin d × Fin d => |R x.1 x.2|) fun _ _ => abs_nonneg _
  have h1 : ENNReal.ofReal (matrixOpNorm X) ^ r ≤
      ∑ x : Fin d × Fin d, ENNReal.ofReal |R x.1 x.2| ^ r := by
    refine (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal
      ((QR.Pointwise.qr_norm_bounds X hX).2.2.trans hfrob)).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _)) hr.le).trans ?_
    exact Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ => x ^ r) (ENNReal.zero_rpow_of_pos hr).le
      (fun x y => ENNReal.rpow_add_le_add_rpow x y hr.le hr1) _ _
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    (tiltEntry_of_det_ne_zero φ r p q hX).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The diagonal moments. -/
private theorem lintegral_tiltEntry_diag_le (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) {φ : Fin d → ℝ} (r : ℝ) (q : Fin d) (t : ℝ≥0) :
    ∫⁻ ω, tiltEntry φ r q q (V t ω) ∂P =
      ENNReal.ofReal (Real.exp (logDiagExponent hd (φ + Pi.single q r) * t)) := by
  rw [← lintegral_exp_dotProduct_qrLog hd hH hVm hV hdet t]
  refine lintegral_congr fun ω => ?_
  rw [tiltEntry_of_det_ne_zero _ _ _ _ (hdet t ω), (qrFrame_transpose_mul_spec _ (hdet t ω)).2.2 q,
    abs_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_dotProduct, single_dotProduct,
    mul_comm r]

/-- A bound for all entries. -/
private theorem lintegral_tiltEntry_le (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) {φ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (p q : Fin d) (t : ℝ≥0) :
    ∫⁻ ω, tiltEntry φ r p q (V t ω) ∂P ≤
      ENNReal.ofReal (Real.exp (logDiagExponent hd (2 • φ) * t) + (1 + d * Real.exp t)) := by
  have : NeZero d := ⟨by omega⟩
  have hHt := hH.transpose hd
  obtain ⟨hint, hle⟩ := integral_frobNorm_rpow_brownianSL_le hd hHt le_rfl t
  have hae : ∀ᵐ ω ∂P, frobNorm (brownianSL hHt t ω) = frobNorm (V t ω) := by
    filter_upwards [IsSlBrownian.transpose_brownianSL_ae_eq hHt (hHt.transpose hd) t, hV t]
      with ω h h1
    rw [h1, ← Noise.noise_frobNorm_transpose (brownianSL hHt t ω)]
    exact congrArg frobNorm h
  have hmom : ∫⁻ ω, ENNReal.ofReal (1 + frobNorm (V t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (1 + d * Real.exp t) := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (frobNorm (V t ω) ^ 2) ∂P ≤
        ENNReal.ofReal (d * Real.exp t) := by
      rw [lintegral_congr_ae
        (g := fun ω => ENNReal.ofReal (frobNorm (brownianSL hHt t ω) ^ (2 : ℝ)))
        (hae.mono fun ω h => by simp only [h, Real.rpow_two]),
        ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => Real.rpow_nonneg (frobNorm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal (hle.trans_eq ?_)
      norm_num
    calc ∫⁻ ω, ENNReal.ofReal (1 + frobNorm (V t ω) ^ 2) ∂P
        = ∫⁻ ω, (1 + ENNReal.ofReal (frobNorm (V t ω) ^ 2)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (frobNorm (V t ω) ^ 2) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      _ ≤ _ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
          gcongr
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
    ← lintegral_exp_dotProduct_qrLog hd hH hVm hV hdet t]
  refine le_trans ?_ (add_le_add le_rfl hmom)
  have hfm : Measurable fun ω => ENNReal.ofReal (1 + frobNorm (V t ω) ^ 2) :=
    (((measurable_frobNorm'.comp (hVm t)).pow_const 2).const_add 1).ennreal_ofReal
  rw [← lintegral_add_right _ hfm]
  refine lintegral_mono fun ω => ?_
  rw [tiltEntry_of_det_ne_zero _ _ _ _ (hdet t ω)]
  set y := |((qrFrame (V t ω) (hdet t ω))ᵀ * V t ω) p q| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hyf : y ≤ frobNorm (V t ω) := by
    refine (qr_abs_entry_le_matrixOpNorm _ p q).trans ?_
    rw [(QR.Pointwise.qr_norm_bounds _ (hdet t ω)).2.1]
    exact QR.Pointwise.matrixOpNorm_le_frobNorm _
  have hyr : y ^ r ≤ 1 + y := by
    rcases le_total y 1 with h | h
    · linarith [Real.rpow_le_one hy0 h hr.le]
    · linarith [(Real.rpow_le_rpow_of_exponent_le h hr1).trans_eq (Real.rpow_one y)]
  rw [ENNReal.ofReal_rpow_of_nonneg hy0 hr.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp ((2 • φ) ⬝ᵥ qrLog (V t ω) (hdet t ω)) =
      Real.exp (φ ⬝ᵥ qrLog (V t ω) (hdet t ω)) ^ 2 := by
    rw [← Real.exp_nat_mul, smul_dotProduct]
    simp
  rw [he]
  have hx := Real.exp_pos (φ ⬝ᵥ qrLog (V t ω) (hdet t ω))
  generalize Real.exp (φ ⬝ᵥ qrLog (V t ω) (hdet t ω)) = x at hx ⊢
  have h1 := mul_le_mul_of_nonneg_left hyr hx.le
  have h2 : y ^ 2 ≤ frobNorm (V t ω) ^ 2 := pow_le_pow_left₀ hy0 hyf 2
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]

/-- The growth bound: with `z = ℓ + k φ`, `m ≥ max_i z_i` and `0 < r ≤ 1`,
`∑_{p,q} E[e^{φ · λ(t)} |R_{pq}(t)|^r] ≤ C exp((c(φ) + r m + k r²) t)` for every `t ≥ 0`. -/
theorem exists_sum_lintegral_tiltEntry_le (hd : 2 ≤ d) (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) {φ : Fin d → ℝ} (hφ : ∑ i, φ i = 0) {r m : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hm : ∀ q, ScalarMultifractal.qrDrift d hd q +
      (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * φ q ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ∑ p, ∑ q, ∫⁻ ω, tiltEntry φ r p q (V t ω) ∂P ≤
      ENNReal.ofReal (C * Real.exp ((logDiagExponent hd φ + r * m +
        (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) * r ^ 2) * t)) := by
  have hk := Rate.rateVar_pos hd
  set k := (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) with hkdef
  set κ := logDiagExponent hd φ + r * m + k / 2 * r ^ 2
  set κ' := logDiagExponent hd φ + r * m + k * r ^ 2 with hκ'
  have hκκ : κ < κ' := by
    have := mul_pos hk (pow_pos hr 2)
    simp only [κ, κ']
    linarith
  let a (p q : Fin d) (t : ℝ≥0) := ∫⁻ ω, tiltEntry φ r p q (V t ω) ∂P
  have haL (p q : Fin d) (t : ℝ≥0) :
      ∫⁻ ω, tiltEntry φ r p q (leftBrownian hH 1 t ω) ∂P = a p q t :=
    lintegral_congr_ae ((hV t).symm.fun_comp (tiltEntry φ r p q))
  have hdiag (q : Fin d) : a q q 1 ≤ ENNReal.ofReal (Real.exp κ) := by
    simp only [a]
    rw [lintegral_tiltEntry_diag_le hd hH hVm hV hdet r q 1, NNReal.coe_one, mul_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := logDiagExponent_add_single_le hd hφ r q
    have h2 := mul_le_mul_of_nonneg_left (hm q) hr.le
    simp only [κ]
    linarith
  have hlow (p q : Fin d) (h : q < p) (t : ℝ≥0) : a p q t = 0 := by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    rw [tiltEntry_of_det_ne_zero _ _ _ _ (hdet t ω),
      (qrFrame_transpose_mul_spec _ (hdet t ω)).2.1 h, abs_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hr, mul_zero]
  set C₁ := Real.exp |logDiagExponent hd (2 • φ)| + (1 + d * Real.exp 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hall (p q : Fin d) {t : ℝ≥0} (ht : t ≤ 1) : a p q t ≤ ENNReal.ofReal C₁ := by
    have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    refine (lintegral_tiltEntry_le hd hH hVm hV hdet hr hr1 p q t).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine add_le_add (Real.exp_le_exp.2 ?_) (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ht') (Nat.cast_nonneg d)) 1)
    calc _ ≤ |logDiagExponent hd (2 • φ)| * t :=
          mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) ht'
  have hgap : 0 < Real.exp κ' - Real.exp κ := sub_pos.2 (Real.exp_lt_exp.2 hκκ)
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ d * (C₁ / K) ≤ Real.exp κ' - Real.exp κ := by
    refine ⟨max 1 (d * C₁ / (Real.exp κ' - Real.exp κ)), le_max_left _ _, ?_⟩
    have h := (div_le_iff₀ hgap).1 (le_max_right 1 (d * C₁ / (Real.exp κ' - Real.exp κ)))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hK0 : 0 < K := one_pos.trans_le hK1
  let c (p : Fin d) : ℝ≥0∞ := ENNReal.ofReal (K ^ (p : ℕ))
  have hB (q : Fin d) : ∑ p, c p * a p q 1 ≤ ENNReal.ofReal (Real.exp κ') * c q := by
    have hterm (p : Fin d) : c p * a p q 1 ≤ ENNReal.ofReal
        ((if p = q then K ^ (q : ℕ) * Real.exp κ else 0) + K ^ (q : ℕ) * (C₁ / K)) := by
      have hnn : 0 ≤ K ^ (q : ℕ) * (C₁ / K) := by positivity
      rcases lt_trichotomy p q with h | rfl | h
      · refine (mul_le_mul_right (hall p q le_rfl) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ite_eq_right h.ne, zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : K ^ (p : ℕ) * K ≤ K ^ (q : ℕ) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hK1 h
        rw [← mul_div_assoc, le_div_iff₀ hK0]
        calc _ = K ^ (p : ℕ) * K * C₁ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 hC₁0
      · refine (mul_le_mul_right (hdiag p) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ite_eq_left rfl]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hnn)
      · rw [hlow p q h, mul_zero]
        exact zero_le
    refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by split_ifs <;> positivity,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ = K ^ (q : ℕ) * (Real.exp κ + d * (C₁ / K)) := by ring
      _ ≤ K ^ (q : ℕ) * Real.exp κ' := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := mul_comm _ _
  let A (t : ℝ≥0) := ∑ p, ∑ q, c p * a p q t
  have hstep (t : ℝ≥0) : A (t + 1) ≤ ENNReal.ofReal (Real.exp κ') * A t := by
    have h := sum_lintegral_tiltEntry_add_le hd hH φ hr hr1 c (B := ENNReal.ofReal (Real.exp κ')) 1
      (fun q => by simpa only [haL] using hB q) t
    simpa only [haL] using h
  have hiter (s : ℝ≥0) (n : ℕ) : A (s + n) ≤ ENNReal.ofReal (Real.exp (κ' * n)) * A s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine (hstep _).trans ((mul_le_mul_right ih _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      push_cast
      ring
  set C₂ := ∑ p : Fin d, ∑ _q : Fin d, K ^ (p : ℕ) * C₁ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hstart {s : ℝ≥0} (hs : s ≤ 1) : A s ≤ ENNReal.ofReal C₂ := by
    rw [hC₂, ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => by positivity]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hall p q hs) _
  refine ⟨Real.exp |κ'| * C₂, by positivity, fun t => ?_⟩
  have hfl : ((⌊t⌋₊ : ℕ) : ℝ≥0) ≤ t := Nat.floor_le zero_le
  have hs : t - ⌊t⌋₊ ≤ 1 := tsub_le_iff_left.2 (Nat.lt_floor_add_one t).le
  have ht : t - ⌊t⌋₊ + ⌊t⌋₊ = t := tsub_add_cancel_of_le hfl
  have hA := (hiter (t - ⌊t⌋₊) ⌊t⌋₊).trans (mul_le_mul_right (hstart hs) _)
  rw [ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hA
  refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_) (hA.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hK1)
  · have hfl' : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := by exact_mod_cast hfl
    have hfl1 : (t : ℝ) - ⌊t⌋₊ ≤ 1 := by
      have : (t : ℝ) ≤ ⌊t⌋₊ + 1 := by exact_mod_cast (Nat.lt_floor_add_one t).le
      linarith
    have h1 : κ' * (⌊t⌋₊ : ℝ) ≤ |κ'| + κ' * t := by
      have h2 : -κ' * ((t : ℝ) - ⌊t⌋₊) ≤ |κ'| * 1 :=
        mul_le_mul (neg_le_abs κ') hfl1 (sub_nonneg.2 hfl') (abs_nonneg _)
      linarith
    calc Real.exp (κ' * ⌊t⌋₊) * C₂ ≤ Real.exp (|κ'| + κ' * t) * C₂ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) hC₂0
      _ = _ := by rw [Real.exp_add]; ring

end ScalarMultifractal.SigmaOne.Law
