module

public import AnomalousScaling.Model.Core.Rotation
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
import ScalarMultifractal.SigmaOne.Law.Bands
import ScalarMultifractal.SigmaOne.Law.Lower
import ScalarMultifractal.SigmaOne.Law.Upper
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # Rates and bands for the largest singular value (Lemma 9.4)

Source: `sections/09-thin.tex:45-57`. The statement, from the real estimates of `Law.Lower` (open
sets), `Law.Upper` (closed sets and the one-vector law) and `Law.Bands`. The two bounds of clause
(a) are converted to `EReal` here. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

private theorem log_ofReal_mul_exp_mul_inv {K a : ℝ} (hK : 0 < K) {t : ℝ≥0} (ht : 0 < t) :
    ENNReal.log (ENNReal.ofReal (K * Real.exp (a * t))) * (((t : ℝ)⁻¹ : ℝ) : EReal) =
      ((Real.log K * (t : ℝ)⁻¹ + a : ℝ) : EReal) := by
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  rw [ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_mul,
    Real.log_mul hK.ne' (Real.exp_ne_zero _), Real.log_exp]
  congr 1
  field_simp

/-- An exponential upper bound, in the form of a large deviation upper bound. -/
private theorem limsup_log_le {p : ℝ≥0 → ℝ≥0∞} {c K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ≥0, 0 < t → p t ≤ ENNReal.ofReal (K * Real.exp (-c * t))) :
    limsup (fun t : ℝ≥0 ↦ ENNReal.log (p t) * (((t : ℝ)⁻¹ : ℝ) : EReal)) atTop ≤
      ((-c : ℝ) : EReal) := by
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ((Real.log (K + 1) * (t : ℝ)⁻¹ + -c : ℝ) : EReal)) atTop
      (𝓝 ((-c : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
    simpa using (h1.const_mul (Real.log (K + 1))).add_const (-c)
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← log_ofReal_mul_exp_mul_inv (a := -c) (by positivity : 0 < K + 1) ht]
  refine mul_le_mul_of_nonneg_right (ENNReal.log_monotone ((h t ht).trans
    (ENNReal.ofReal_le_ofReal ?_))) (EReal.coe_nonneg.2 (inv_nonneg.2 t.coe_nonneg))
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Exponential lower bounds, in the form of a large deviation lower bound. -/
private theorem le_liminf_log {p : ℝ≥0 → ℝ≥0∞} {a : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ t : ℝ≥0 in atTop, ENNReal.ofReal (Real.exp (-((a + η) * t))) ≤ p t) :
    ((-a : ℝ) : EReal) ≤
      liminf (fun t : ℝ≥0 ↦ ENNReal.log (p t) * (((t : ℝ)⁻¹ : ℝ) : EReal)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hz' : z < -a := EReal.coe_lt_coe_iff.1 hz
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h (-a - z) (by linarith), eventually_gt_atTop 0] with t ht ht0
  have h1 := log_ofReal_mul_exp_mul_inv (a := z) one_pos ht0
  rw [Real.log_one, zero_mul, zero_add, one_mul] at h1
  rw [← h1]
  refine mul_le_mul_of_nonneg_right (ENNReal.log_monotone (le_trans (le_of_eq ?_) ht))
    (EReal.coe_nonneg.2 (inv_nonneg.2 t.coe_nonneg))
  congr 2
  ring

/-- Lemma 9.4 (rates and bands, `09-thin.tex:45–57`), for the Brownian motion `F_t` on `SL(d)` of
*The intermittent field*, Definition 2.5 (`brownianSL hG₀ t`), `Z_t = t⁻¹ log(e^{−t} σ₁(F_t)²)`
(`σ₁` the Euclidean operator norm) and `Y_t = e^{−t} F_tᵗ F_t`. (a) `Z_t ≥ −1` almost surely; for
closed `C`, `limsup_t t⁻¹ log ℙ[Z_t ∈ C] ≤ −inf_{C ∩ [−1, ∞)} J`, and for open `O`,
`liminf_t t⁻¹ log ℙ[Z_t ∈ O] ≥ −inf_{O ∩ [−1, ∞)} J` (in `EReal`, `log 0 = −∞`, `inf ∅ = +∞`).
(b) For every unit `e` and `t > 0`, `log(e·Y_t e)` is Gaussian with mean `x_* t` and variance
`4t/(d + 2)`. (c) For `x₀ > −1`, `v₀ > 0`, `θ > 0` with `x_± = x₀ ± 4θ > −1` and
`J(x_±) < J(x₀) + v₀/8`, `B_L = e^{(x₀+5θ)L}`: for all large `L`, each sign and every symmetric
nonnegative `D₁` of trace one, `ℙ[e^{(x_±−θ/2)L} < tr(D₁Y_L) < e^{(x_±+θ/2)L}, tr Y_L ≤ B_L] ≥
e^{−(J(x₀)+v₀/4)L}`; the same for every `x₀ ∈ ℝ` with `J_e`, without `x_± > −1`, for the `D₁ = eeᵗ`,
`e` a unit vector, and some deterministic `B_L`. -/
theorem sigmaOne_rates (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    let xs : ℝ := -(2 / ((d : ℝ) + 2))
    let Je : ℝ → ℝ := fun x ↦ ((d : ℝ) + 2) / 8 * (x - xs) ^ 2
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    let F : ℝ≥0 → Ω₀ → Mat d := fun t ↦ MatrixChaos.brownianSL hG₀ t
    let Z : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦
      (t : ℝ)⁻¹ * Real.log (Real.exp (-(t : ℝ)) * Book.Ch02.matrixOperatorNorm (F t ω) ^ 2)
    let Y : ℝ≥0 → Ω₀ → Mat d := fun t ω ↦ Real.exp (-(t : ℝ)) • ((F t ω).transpose * F t ω)
    let band : ℝ → ℝ → ℝ → Mat d → Set Ω₀ := fun L x θ D1 ↦
      {ω | Real.exp ((x - θ / 2) * L) < Matrix.trace (D1 * Y L.toNNReal ω) ∧
        Matrix.trace (D1 * Y L.toNNReal ω) < Real.exp ((x + θ / 2) * L)}
    (∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P₀, -1 ≤ Z t ω) ∧
    (∀ C : Set ℝ, IsClosed C →
      limsup (fun t : ℝ≥0 ↦ ENNReal.log (P₀ {ω | Z t ω ∈ C}) * (((t : ℝ)⁻¹ : ℝ) : EReal)) atTop ≤
        -⨅ (x : ℝ) (hx : -1 ≤ x) (_ : x ∈ C), ((sigmaOneRate (d := d) hd x hx : ℝ) : EReal)) ∧
    (∀ O : Set ℝ, IsOpen O →
      -⨅ (x : ℝ) (hx : -1 ≤ x) (_ : x ∈ O), ((sigmaOneRate (d := d) hd x hx : ℝ) : EReal) ≤
        liminf (fun t : ℝ≥0 ↦ ENNReal.log (P₀ {ω | Z t ω ∈ O}) * (((t : ℝ)⁻¹ : ℝ) : EReal))
          atTop) ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ t : ℝ≥0, 0 < t →
      P₀.map (fun ω ↦ Real.log (vecDot e (matVecMul (Y t ω) e))) =
        gaussianReal (xs * t) (4 * (t : ℝ) / ((d : ℝ) + 2)).toNNReal) ∧
    (∀ x0 v0 θ : ℝ, 0 < v0 → 0 < θ → ∀ (hm : -1 ≤ x0 - 4 * θ) (hx0 : -1 ≤ x0)
      (hp : -1 ≤ x0 + 4 * θ), -1 < x0 - 4 * θ →
      sigmaOneRate (d := d) hd (x0 - 4 * θ) hm < sigmaOneRate (d := d) hd x0 hx0 + v0 / 8 →
      sigmaOneRate (d := d) hd (x0 + 4 * θ) hp < sigmaOneRate (d := d) hd x0 hx0 + v0 / 8 →
      ∀ᶠ L : ℝ in atTop, ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ D1 : Mat d, D1.PosSemidef →
        Matrix.trace D1 = 1 →
        ENNReal.ofReal (Real.exp (-((sigmaOneRate (d := d) hd x0 hx0 + v0 / 4) * L))) ≤
          P₀ (band L (x0 + σ * (4 * θ)) θ D1 ∩
            {ω | Matrix.trace (Y L.toNNReal ω) ≤ Real.exp ((x0 + 5 * θ) * L)})) ∧
    ∀ x0 v0 θ : ℝ, 0 < v0 → 0 < θ →
      Je (x0 - 4 * θ) < Je x0 + v0 / 8 → Je (x0 + 4 * θ) < Je x0 + v0 / 8 →
      ∃ B : ℝ → ℝ, ∀ᶠ L : ℝ in atTop, ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ e : Vec d,
        Book.Ch02.vecNorm e = 1 →
        ENNReal.ofReal (Real.exp (-((Je x0 + v0 / 4) * L))) ≤
          P₀ (band L (x0 + σ * (4 * θ)) θ (Matrix.vecMulVec e e) ∩
            {ω | Matrix.trace (Y L.toNNReal ω) ≤ B L}) := by
  have : NeZero d := ⟨by omega⟩
  intro xs Je Ω₀ _ P₀ _ G₀ hG₀ F Z Y band
  refine ⟨fun t ht ↦ ?_, fun C hC ↦ ?_, fun O hO ↦ ?_, fun e he t _ ↦ ?_, ?_, ?_⟩
  · obtain ⟨V, -, -, hdet, hFV⟩ := SigmaOne.Law.exists_transpose_version hd hG₀
    filter_upwards [hFV t] with ω hω
    change -1 ≤ SigmaOne.Law.normRate t (brownianSL hG₀ t ω)
    rw [hω]
    exact SigmaOne.Law.neg_one_le_normRate_transpose ht (hdet t ω)
  · refine EReal.le_neg_of_le_neg (EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ ?_)
    obtain ⟨K, hK, h⟩ := SigmaOne.Law.exists_measure_normRate_mem_le hd hG₀ hC (c := c)
      fun x hx hxC ↦ EReal.coe_le_coe_iff.1 (hc.le.trans
        ((iInf_le _ x).trans ((iInf_le _ hx).trans (iInf_le _ hxC))))
    refine EReal.le_neg_of_le_neg ?_
    rw [← EReal.coe_neg]
    exact limsup_log_le hK h
  · refine EReal.neg_le_of_neg_le (le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun hxO ↦
      EReal.neg_le_of_neg_le ?_)
    rw [← EReal.coe_neg]
    refine le_liminf_log fun η hη ↦ ?_
    obtain ⟨z, hz, hzx, hJ⟩ := SigmaOne.Rate.exists_sigmaOneRate_eq hd hx
    obtain ⟨w, hw, hwO⟩ := Metric.isOpen_iff.1 hO x hxO
    have h := SigmaOne.Law.eventually_le_measure_normRate hd hG₀ hz hw hη
    rw [← hJ, hzx] at h
    filter_upwards [h] with t ht
    refine ht.trans (measure_mono fun ω hω ↦ hwO ?_)
    rw [Metric.mem_ball, Real.dist_eq]
    exact hω
  · exact (SigmaOne.Law.hasLaw_log_vecDot_gram hd hG₀ he t).map_eq
  · intro x0 v0 θ hv hθ hm hx0 hp _ hJm hJp
    filter_upwards [SigmaOne.Law.eventually_le_measure_band hd hG₀ hm hθ hJm,
      SigmaOne.Law.eventually_le_measure_band hd hG₀ hp hθ hJp, eventually_gt_atTop 0]
      with L h1 h2 hL σ hσ D1 hD htr
    have hexp : ENNReal.ofReal (Real.exp (-((sigmaOneRate hd x0 hx0 + v0 / 4) * L))) ≤
        ENNReal.ofReal (Real.exp (-((sigmaOneRate hd x0 hx0 + v0 / 8) * L))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (by linarith) hL.le)))
    have hB {x : ℝ} (hx : x + θ ≤ x0 + 5 * θ) :
        {ω | Matrix.trace (Y L.toNNReal ω) ≤ Real.exp ((x + θ) * L)} ⊆
          {ω | Matrix.trace (Y L.toNNReal ω) ≤ Real.exp ((x0 + 5 * θ) * L)} := fun ω hω ↦
      le_trans hω (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx hL.le))
    rcases hσ with rfl | rfl
    · rw [neg_one_mul, ← sub_eq_add_neg]
      exact hexp.trans ((h1 D1 hD htr).trans
        (measure_mono (Set.inter_subset_inter_right _ (hB (by linarith)))))
    · rw [one_mul]
      exact hexp.trans ((h2 D1 hD htr).trans
        (measure_mono (Set.inter_subset_inter_right _ (hB (by linarith)))))
  · intro x0 v0 θ hv hθ hJm hJp
    obtain ⟨B₁, h1⟩ := SigmaOne.Law.exists_eventually_le_measure_band_vecMulVec hd hG₀ hθ hJm
    obtain ⟨B₂, h2⟩ := SigmaOne.Law.exists_eventually_le_measure_band_vecMulVec hd hG₀ hθ hJp
    refine ⟨fun L ↦ max (B₁ L) (B₂ L), ?_⟩
    filter_upwards [h1, h2, eventually_gt_atTop 0] with L h1 h2 hL σ hσ e he
    have hexp : ENNReal.ofReal (Real.exp (-((Je x0 + v0 / 4) * L))) ≤
        ENNReal.ofReal (Real.exp (-((Je x0 + v0 / 8) * L))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (by linarith) hL.le)))
    rcases hσ with rfl | rfl
    · rw [neg_one_mul, ← sub_eq_add_neg]
      exact hexp.trans ((h1 e he).trans (measure_mono (Set.inter_subset_inter_right _
        fun ω hω ↦ (show Matrix.trace (Y L.toNNReal ω) ≤ B₁ L from hω).trans (le_max_left _ _))))
    · rw [one_mul]
      exact hexp.trans ((h2 e he).trans (measure_mono (Set.inter_subset_inter_right _
        fun ω hω ↦ (show Matrix.trace (Y L.toNNReal ω) ≤ B₂ L from hω).trans (le_max_right _ _))))

end

end ScalarMultifractal
