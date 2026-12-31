module

public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.SigmaOne.Law.Rotation
public import AnomalousScaling.Model.Core.Rotation
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Spectra.Moments.Mass
import ScalarMultifractal.QR.Pointwise.Algebra
import ScalarMultifractal.SigmaOne.Law.Lower
import ScalarMultifractal.SigmaOne.Law.Tilting
import ScalarMultifractal.SigmaOne.Law.Upper
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The band estimates (Lemma 9.4 (c))

Source: `sections/09-thin.tex:49-52, 56`. `tr Y_t` is comparable with `e^{Z_t t}`, so the lower
bound of clause (a) and the averaging over rotations give the bands for a density matrix `D₁`,
uniformly in `D₁`. For `D₁ = e eᵗ` the rate is the Gaussian one, and the trace is bounded by a
deterministic
`B_L` up to a smaller exponential error. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos Homogenization Filter Topology
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- `e^{Z_t t} ≤ tr Y_t ≤ d e^{Z_t t}`. -/
private theorem trace_gramRate_bounds {t : ℝ≥0} (ht : 0 < t) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : 0 < matrixOpNorm X) :
    Real.exp (normRate t Xᵀ * t) ≤ trace (gramRate t Xᵀ) ∧
      trace (gramRate t Xᵀ) ≤ d * Real.exp (normRate t Xᵀ * t) := by
  have ht' : (0 : ℝ) < t := ht
  have hop : matrixOpNorm Xᵀ = matrixOpNorm X := Spectra.matrixOpNorm_transpose X
  have hZ : Real.exp (normRate t Xᵀ * t) = Real.exp (-(t : ℝ)) * matrixOpNorm Xᵀ ^ 2 := by
    have h : normRate t Xᵀ * t = -(t : ℝ) + (2 : ℕ) * Real.log (matrixOpNorm X) := by
      rw [normRate_transpose_eq ht hX]
      field_simp
      push_cast
      ring
    rw [h, Real.exp_add, Real.exp_nat_mul, Real.exp_log hX, hop]
  have htr : trace (gramRate t Xᵀ) = Real.exp (-(t : ℝ)) * frobNorm Xᵀ ^ 2 := by
    rw [gramRate, trace_smul, smul_eq_mul, frobNorm_sq_eq_sum_entries, ← Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  have hcol (a : Fin d) : ∑ i, Xᵀ i a ^ 2 ≤ matrixOpNorm Xᵀ ^ 2 := by
    have h := Energy.euclidNorm_mulVec_le_matrixOpNorm Xᵀ (Pi.single a 1)
    have h1 : euclidNorm (Pi.single a (1 : ℝ) : Fin d → ℝ) = 1 := by
      rw [euclidNorm, single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
    rw [h1, mul_one, mulVec_single_one] at h
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀
      (show 0 ≤ euclidNorm (Xᵀ.col a) from Real.sqrt_nonneg _) h 2)
    rw [euclidNorm_sq_eq_dotProduct]
    simp only [dotProduct, col_apply, sq]
  rw [hZ, htr]
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hop ▸ hX.le)
    (QR.Pointwise.matrixOpNorm_le_frobNorm _) 2) (Real.exp_pos _).le, ?_⟩
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [frobNorm_sq_eq_sum_entries, Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => hcol a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `tr(e eᵗ S) = e · S e`. -/
theorem trace_vecMulVec_mul_eq (e : Vec d) (S : Matrix (Fin d) (Fin d) ℝ) :
    trace (Matrix.vecMulVec e e * S) = vecDot e (matVecMul S e) := by
  change _ = e ⬝ᵥ S *ᵥ e
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 9.4 (c) for density matrices, at one point `x ≥ -1` and with a constant `c > J(x)`,
uniformly in `D₁`. -/
theorem eventually_le_measure_band [NeZero d] (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {x θ c : ℝ} (hx : -1 ≤ x) (hθ : 0 < θ) (hc : sigmaOneRate hd x hx < c) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Matrix (Fin d) (Fin d) ℝ, D.PosSemidef → trace D = 1 →
      ENNReal.ofReal (Real.exp (-(c * L))) ≤
        P ({ω | Real.exp ((x - θ / 2) * L) < trace (D * gramRate L.toNNReal
            (brownianSL hG L.toNNReal ω)) ∧
          trace (D * gramRate L.toNNReal (brownianSL hG L.toNNReal ω)) <
            Real.exp ((x + θ / 2) * L)} ∩
          {ω | trace (gramRate L.toNNReal (brownianSL hG L.toNNReal ω)) ≤
            Real.exp ((x + θ) * L)}) := by
  obtain ⟨z, hz, hzx, hJ⟩ := Rate.exists_sigmaOneRate_eq hd hx
  obtain ⟨V, -, -, hdet, hFV⟩ := exists_transpose_version hd hG
  set ε := (c - sigmaOneRate hd x hx) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hlow := eventually_le_measure_normRate hd hG hz (w := θ / 8) (η := ε) (by positivity) hε0
  rw [← hJ, hzx] at hlow
  have hd0 : (0 : ℝ) < d := by positivity
  have hlim {a : ℝ} (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, Real.log d ≤ a * L :=
    (tendsto_id.const_mul_atTop ha).eventually_ge_atTop _
  filter_upwards [tendsto_real_toNNReal_atTop.eventually hlow, eventually_gt_atTop 0,
    hlim (show 0 < θ / 8 by positivity), hlim hε0] with L hL hL0 hL1 hL2 D hD h1
  have hLc : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL0.le
  set t := L.toNNReal with ht
  have ht0 : 0 < t := Real.toNNReal_pos.2 hL0
  rw [hLc] at hL
  have hdexp {a : ℝ} (ha : Real.log d ≤ a) : (d : ℝ) ≤ Real.exp a :=
    (Real.log_le_iff_le_exp hd0).1 ha
  have hB : MeasurableSet (Set.Ioo (Real.exp ((x - θ / 4) * L)) (Real.exp ((x + θ / 4) * L))) :=
    measurableSet_Ioo
  have hZB : P {ω | |normRate t (brownianSL hG t ω) - x| < θ / 8} ≤
      P {ω | trace (gramRate t (brownianSL hG t ω)) ∈
        Set.Ioo (Real.exp ((x - θ / 4) * L)) (Real.exp ((x + θ / 4) * L))} := by
    refine measure_mono_ae ?_
    filter_upwards [hFV t] with ω hω (h : |normRate t (brownianSL hG t ω) - x| < θ / 8)
    have hX := (sup_qrLog_le_log_matrixOpNorm (X := V t ω)
      (by rw [hdet]; exact one_ne_zero)).1
    obtain ⟨h2, h3⟩ := trace_gramRate_bounds ht0 hX
    rw [← hω, hLc] at h2 h3
    obtain ⟨h4, h5⟩ := abs_lt.1 h
    constructor
    · refine lt_of_lt_of_le (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right ?_ hL0)) h2
      linarith
    · refine h3.trans_lt ?_
      calc (d : ℝ) * Real.exp (normRate t (brownianSL hG t ω) * L)
          < Real.exp (θ / 8 * L) * Real.exp ((x + θ / 8) * L) := by
            refine mul_lt_mul' (hdexp hL1) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right ?_ hL0))
              (Real.exp_pos _).le (Real.exp_pos _)
            linarith
        _ = _ := by rw [← Real.exp_add]; ring_nf
  have hchain := hL.trans (hZB.trans (measure_trace_gramRate_mem_le hd hG t hD h1 hB))
  have hsub : {ω | trace (gramRate t (brownianSL hG t ω)) / d ≤
          trace (D * gramRate t (brownianSL hG t ω)) ∧
        trace (D * gramRate t (brownianSL hG t ω)) ≤ trace (gramRate t (brownianSL hG t ω)) ∧
        trace (gramRate t (brownianSL hG t ω)) ∈
          Set.Ioo (Real.exp ((x - θ / 4) * L)) (Real.exp ((x + θ / 4) * L))} ⊆
      {ω | Real.exp ((x - θ / 2) * L) < trace (D * gramRate t (brownianSL hG t ω)) ∧
        trace (D * gramRate t (brownianSL hG t ω)) < Real.exp ((x + θ / 2) * L)} ∩
      {ω | trace (gramRate t (brownianSL hG t ω)) ≤ Real.exp ((x + θ) * L)} := by
    rintro ω ⟨h2, h3, h4, h5⟩
    have h6 : 0 < θ * L := by positivity
    refine ⟨⟨lt_of_lt_of_le ?_ h2, h3.trans_lt (h5.trans (Real.exp_lt_exp.2 (by linarith)))⟩,
      (h5.trans (Real.exp_lt_exp.2 (by linarith))).le⟩
    rw [lt_div_iff₀ hd0]
    refine lt_of_le_of_lt ?_ h4
    calc Real.exp ((x - θ / 2) * L) * d ≤ Real.exp ((x - θ / 2) * L) * Real.exp (θ / 4 * L) :=
          mul_le_mul_of_nonneg_left (hdexp (by linarith)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine le_trans ?_ (measure_mono hsub)
  have h2 : ENNReal.ofReal (Real.exp (-(ε * L))) * d ≤ 1 := by
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-(ε * L)) * d ≤ Real.exp (-(ε * L)) * Real.exp (ε * L) :=
          mul_le_mul_of_nonneg_left (hdexp hL2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ENNReal.ofReal (Real.exp (-(c * L)))
      = ENNReal.ofReal (Real.exp (-(ε * L))) *
          ENNReal.ofReal (Real.exp (-((sigmaOneRate hd x hx + ε) * L))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        linear_combination (-2 * L) * hε
    _ ≤ _ := (mul_le_mul_right hchain _).trans_eq (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left zero_le h2

/-- The lower bound for the Gaussian variables `log(e · Y_t e)`, uniformly in the unit
vector `e`. -/
private theorem eventually_le_measure_log_vecDot (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (x : ℝ) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      ENNReal.ofReal (Real.exp (-((((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 + η) * t))) ≤
        P {ω | |Real.log (vecDot e (matVecMul (gramRate t (brownianSL hG t ω)) e)) - x * t| <
          w * t} := by
  have : NeZero d := ⟨by omega⟩
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have he₀ : Book.Ch02.vecNorm (Pi.single (0 : Fin d) (1 : ℝ) : Vec d) = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin d => ℝ) 0 (1 : ℝ)).trans (by simp)
  let X (t : ℝ≥0) (ω : Ω) : ℝ := Real.log (vecDot (Pi.single 0 1)
    (matVecMul (gramRate t (brownianSL hG t ω)) (Pi.single 0 1)))
  have hX (t : ℝ≥0) : HasLaw (X t) (gaussianReal (-(2 / ((d : ℝ) + 2)) * t)
      (4 * (t : ℝ) / ((d : ℝ) + 2)).toNNReal) P := hasLaw_log_vecDot_gram hd hG he₀ t
  set D := (d : ℝ) + 2 with hDdef
  set xs := -(2 / D) with hxs
  set s := D / 4 * (x - xs) with hs
  set w' := min w (η / 2 / (|s| + 1)) with hw'
  have hw'0 : 0 < w' := lt_min hw (by positivity)
  have hsw : |s| * w' ≤ η / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right w (η / 2 / (|s| + 1)))
    linarith
  have hmom (r : ℝ) (t : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * X t ω)) ∂P =
      ENNReal.ofReal (Real.exp ((xs * r + 2 / D * r ^ 2) * t)) := by
    rw [lintegral_exp_mul_of_hasLaw_gaussianReal (hX t) r, Real.coe_toNNReal _ (by positivity)]
    congr 2
    field_simp
    ring
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have h := measurable_trace_mul_gramRate t
      (Matrix.vecMulVec (Pi.single (0 : Fin d) (1 : ℝ)) (Pi.single 0 1))
    simp only [trace_vecMulVec_mul_eq] at h
    exact Real.measurable_log.comp (h.comp (brownianSL hG t).measurable)
  set κ := xs * s + 2 / D * s ^ 2 with hκ
  have hhalf (σ : ℝ) (hσ : σ ^ 2 = 1) (t : ℝ≥0) :
      ∫⁻ ω in {ω | (σ * x + w') * t ≤ σ * X t ω}, ENNReal.ofReal (Real.exp (s * X t ω)) ∂P ≤
        ENNReal.ofReal (Real.exp ((κ - w' ^ 2 * D / 8) * t)) := by
    refine (setLIntegral_exp_le (Λ' := fun ω => (s + σ * (w' * D / 4)) * X t ω)
      (b := w' * D / 4 * ((σ * x + w') * t))
      (measurableSet_le measurable_const ((hXm t).const_mul σ)) fun ω hω => ?_).trans ?_
    · have h := mul_le_mul_of_nonneg_left (show _ ≤ _ from hω) (show 0 ≤ w' * D / 4 by positivity)
      linarith
    · rw [hmom, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))
      have h1 : 2 / D * (s + σ * (w' * D / 4)) ^ 2 =
          2 / D * s ^ 2 + σ * (w' * D / 4) * (x - xs) + σ ^ 2 * (w' ^ 2 * D / 8) := by
        rw [hs]
        field_simp
        ring
      rw [h1, hσ, hκ]
      ring
  have hmain := eventually_le_measure_of_tilt (P := P) (Λ := fun t ω => s * X t ω)
    (E := fun t => {ω | |X t ω - x * t| < w' * t}) (κ := κ) (a := s * x + |s| * w') (C := 2)
    (δ := w' ^ 2 * D / 8) (η := η / 2) zero_le_two (by positivity) (half_pos hη)
    (fun t => measurableSet_lt (continuous_abs.measurable.comp ((hXm t).sub_const _))
      measurable_const) (fun t => hmom s t) (fun t ω hω => ?_) (Eventually.of_forall fun t => ?_)
  · filter_upwards [hmain] with t ht e he
    have hlaw := hasLaw_log_vecDot_gram hd hG he t
    have hid : IdentDistrib (X t) (fun ω => Real.log (vecDot e
        (matVecMul (gramRate t (brownianSL hG t ω)) e))) P P :=
      ⟨(hXm t).aemeasurable, hlaw.aemeasurable, (hX t).map_eq.trans hlaw.map_eq.symm⟩
    have hmeas : MeasurableSet {y : ℝ | |y - x * t| < w * t} :=
      measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub_const _)) measurable_const
    refine le_trans ?_ (hid.measure_mem_eq hmeas).le
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (ht.trans (measure_mono
      fun ω hω => (show |X t ω - x * t| < w' * t from hω).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) t.coe_nonneg)))
    refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ t.coe_nonneg)
    have h1 : s * x - κ = D / 8 * (x - xs) ^ 2 := by
      rw [hκ, hs]
      field_simp
      ring
    linarith
  · have h : s * (X t ω - x * t) ≤ |s| * (w' * t) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (show |X t ω - x * t| < w' * t from hω).le (abs_nonneg s)))
    linarith
  · have hsub : {ω | |X t ω - x * t| < w' * t}ᶜ ⊆ {ω | (1 * x + w') * t ≤ 1 * X t ω} ∪
        {ω | (-1 * x + w') * t ≤ -1 * X t ω} := by
      intro ω hω
      have hω' : w' * t ≤ |X t ω - x * t| := not_lt.1 hω
      rcases le_abs.1 hω' with h | h
      · exact Or.inl (show (1 * x + w') * t ≤ 1 * X t ω by linarith)
      · exact Or.inr (show (-1 * x + w') * t ≤ -1 * X t ω by linarith)
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add (hhalf 1 (by norm_num) t) (hhalf (-1) (by norm_num) t)).trans_eq ?_))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Lemma 9.4 (c) for `D₁ = e eᵗ`, at one point `x` and with a constant `c > J_e(x)`: a
deterministic bound `B_L` of the trace may be included, uniformly in the unit vector `e`. -/
theorem exists_eventually_le_measure_band_vecMulVec (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {x θ c : ℝ} (hθ : 0 < θ)
    (hc : ((d : ℝ) + 2) / 8 * (x - -(2 / ((d : ℝ) + 2))) ^ 2 < c) :
    ∃ B : ℝ → ℝ, ∀ᶠ L : ℝ in atTop, ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      ENNReal.ofReal (Real.exp (-(c * L))) ≤
        P ({ω | Real.exp ((x - θ / 2) * L) < trace (Matrix.vecMulVec e e * gramRate L.toNNReal
            (brownianSL hG L.toNNReal ω)) ∧
          trace (Matrix.vecMulVec e e * gramRate L.toNNReal (brownianSL hG L.toNNReal ω)) <
            Real.exp ((x + θ / 2) * L)} ∩
          {ω | trace (gramRate L.toNNReal (brownianSL hG L.toNNReal ω)) ≤ B L}) := by
  have : NeZero d := ⟨by omega⟩
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  obtain ⟨V, -, -, hdet, hFV⟩ := exists_transpose_version hd hG
  set xs := -(2 / ((d : ℝ) + 2)) with hxs
  set J := ((d : ℝ) + 2) / 8 * (x - xs) ^ 2 with hJ
  have hJ0 : 0 ≤ J := by positivity
  set ε := (c - J) / 2 with hε
  have hε0 : 0 < ε := by linarith
  -- a level whose Gaussian rate exceeds `c + 1`
  obtain ⟨y, hy, hyc⟩ : ∃ y, xs ≤ y ∧ c + 1 ≤ ((d : ℝ) + 2) / 8 * (y - xs) ^ 2 := by
    have hq : 0 ≤ 8 * (c + 1) / ((d : ℝ) + 2) := by
      have : 0 < c := hJ0.trans_lt hc
      positivity
    refine ⟨xs + (1 + 8 * (c + 1) / ((d : ℝ) + 2)), by linarith, ?_⟩
    rw [add_sub_cancel_left]
    calc c + 1 = ((d : ℝ) + 2) / 8 * (8 * (c + 1) / ((d : ℝ) + 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_measure_le_normRate_le hd hG hy
  refine ⟨fun L => d * Real.exp (y * L), ?_⟩
  have hlow := eventually_le_measure_log_vecDot hd hG x (half_pos hθ) hε0
  have hexp {a : ℝ} (ha : 0 < a) : Tendsto (fun L : ℝ => Real.exp (-(a * L))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have hsmall : ∀ᶠ L : ℝ in atTop, Real.exp (-(ε * L)) + C * Real.exp (-(1 * L)) < 1 := by
    have h := (hexp hε0).add ((hexp one_pos).const_mul C)
    rw [mul_zero, add_zero] at h
    exact h.eventually_lt_const one_pos
  filter_upwards [tendsto_real_toNNReal_atTop.eventually hlow, eventually_gt_atTop 0, hsmall]
    with L hL hL0 hLs e he
  have hLc : ((L.toNNReal : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL0.le
  set t := L.toNNReal with ht
  have ht0 : 0 < t := Real.toNNReal_pos.2 hL0
  have hLe := hL e he
  have hCt := hC t ht0
  rw [hLc] at hLe hCt
  set S := {ω | Real.exp ((x - θ / 2) * L) < trace (Matrix.vecMulVec e e *
      gramRate t (brownianSL hG t ω)) ∧
    trace (Matrix.vecMulVec e e * gramRate t (brownianSL hG t ω)) < Real.exp ((x + θ / 2) * L)} ∩
    {ω | trace (gramRate t (brownianSL hG t ω)) ≤ d * Real.exp (y * L)}
  have hcover : P {ω |
      |Real.log (vecDot e (matVecMul (gramRate t (brownianSL hG t ω)) e)) - x * L| <
      θ / 2 * L} ≤ P S + P {ω | y ≤ normRate t (brownianSL hG t ω)} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hFV t] with ω hω
      (h : |Real.log (vecDot e (matVecMul (gramRate t (brownianSL hG t ω)) e)) - x * L| < θ / 2 * L)
    by_cases hZ : y ≤ normRate t (brownianSL hG t ω)
    · exact Or.inr hZ
    refine Or.inl ⟨?_, ?_⟩
    · have hpos : 0 < vecDot e (matVecMul (gramRate t (brownianSL hG t ω)) e) := by
        have hF : (brownianSL hG t ω).det ≠ 0 := by
          rw [hω, det_transpose, hdet]
          exact one_ne_zero
        exact vecDot_gram_pos hF he
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      change _ < _ ∧ _ < _
      rw [trace_vecMulVec_mul_eq]
      exact ⟨(Real.lt_log_iff_exp_lt hpos).1 (by linarith),
        (Real.log_lt_iff_lt_exp hpos).1 (by linarith)⟩
    · have hX := (sup_qrLog_le_log_matrixOpNorm (X := V t ω)
        (by rw [hdet]; exact one_ne_zero)).1
      have h3 := (trace_gramRate_bounds ht0 hX).2
      rw [← hω, hLc] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (not_le.1 hZ).le hL0.le)) (Nat.cast_nonneg d))
  have hfin := hLe.trans (hcover.trans (add_le_add_right hCt _))
  rw [← ofReal_measureReal (s := S), ← ENNReal.ofReal_add measureReal_nonneg (by positivity)]
    at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : C * Real.exp (-(((d : ℝ) + 2) / 8 * (y - xs) ^ 2) * L) ≤
      Real.exp (-((J + ε) * L)) * (C * Real.exp (-(1 * L))) := by
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    have h2 := mul_le_mul_of_nonneg_right (show J + ε + 1 ≤ _ from
      (show J + ε + 1 ≤ c + 1 by linarith).trans hyc) hL0.le
    linarith
  have h2 : Real.exp (-(c * L)) = Real.exp (-((J + ε) * L)) * Real.exp (-(ε * L)) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination (2 * L) * hε
  have h3 := mul_le_mul_of_nonneg_left hLs.le (Real.exp_pos (-((J + ε) * L))).le
  rw [h2]
  linarith

end ScalarMultifractal.SigmaOne.Law
