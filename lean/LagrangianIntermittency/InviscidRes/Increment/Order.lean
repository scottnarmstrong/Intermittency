module

public import AnomalousScaling.Model.Core.Rotation
public import LagrangianIntermittency.Frozen.Defs.incrementStructureFn
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import LagrangianIntermittency.InviscidRes.Increment.Plancherel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Step 1 of the proof of `inviscidResolvent_noSaturation`: the increment at order two

`lrinc_order_two` (06:91–95): if `χ u ∈ H^s` and `χ = 1` near the ball `B`, then
`I_{B,v}(r, 2; u) ≤ K r^{2s}` for small `r`. The Plancherel estimate lives on `EuclideanSpace`
(`lrinc_translate_lintegral_le`); here it is transferred along `WithLp.ofLp`.
-/

public section

open MeasureTheory Homogenization SpontaneousStochasticity
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private lemma lrinc_vecNorm_toLp (x : Vec d) :
    Book.Ch02.vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := rfl

/-- The `vecNorm` ball is measurable with finite positive volume. -/
private lemma lrinc_ball_volume (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasurableSet {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ∧
    0 < volume {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ∧
      volume {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} < ∞ := by
  have hset : {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} =
      (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) ⁻¹' Metric.ball (WithLp.toLp 2 c) ρ := by
    ext x
    simp [lrinc_vecNorm_toLp, dist_eq_norm, ← WithLp.toLp_sub]
  rw [hset]
  refine ⟨Metric.isOpen_ball.measurableSet.preimage (PiLp.volume_preserving_toLp (Fin d)).measurable,
    ?_⟩
  rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact ⟨Metric.measure_ball_pos _ _ hρ, measure_ball_lt_top⟩

private lemma lrinc_vecNorm_add_le (x y : Vec d) :
    Book.Ch02.vecNorm (x + y) ≤ Book.Ch02.vecNorm x + Book.Ch02.vecNorm y := by
  simp only [lrinc_vecNorm_toLp, WithLp.toLp_add]; exact norm_add_le _ _

private lemma lrinc_vecNorm_smul (r : ℝ) (x : Vec d) :
    Book.Ch02.vecNorm (r • x) = |r| * Book.Ch02.vecNorm x := by
  simp only [lrinc_vecNorm_toLp, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- **Step 1** (06:91–95): the increment at order two is at most `K r^{2s}`. -/
theorem lrinc_order_two (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) {u : Vec d → ℝ}
    {χ : Vec d → ℝ} {C : ℝ} (hχ : HasSobolevNormLE s (fun x ↦ χ x * u x) C)
    {c : Vec d} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hχ1 : ∀ x, Book.Ch02.vecNorm (x - c) < ρ' → χ x = 1)
    {v : Vec d} (hv : Book.Ch02.vecNorm v = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → r < ρ' - ρ →
      incrementStructureFn {x | Book.Ch02.vecNorm (x - c) < ρ} v r 2 u ≤
        ENNReal.ofReal (K * r ^ (2 * s)) := by
  obtain ⟨u₀, v₀, ha, hb, hC⟩ := hχ
  obtain ⟨hBm, hBpos, hBfin⟩ := lrinc_ball_volume c hρ
  set B : Set (Vec d) := {x | Book.Ch02.vecNorm (x - c) < ρ} with hBdef
  set g : Vec d → ℝ := fun x => χ x * u x with hg
  set cst : ℝ := 4 * (2 * Real.pi) ^ 2 with hcst
  set mt : ℝ := (volume B).toReal with hmt
  have hmt0 : 0 < mt := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hC0' : 0 ≤ C := (norm_nonneg _).trans hC
  refine ⟨1 + cst * C ^ 2 / mt, by positivity, fun r hr hrρ => ?_⟩
  set h' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (r • v) with hh'def
  have hh' : ‖h'‖ = r := by
    rw [← lrinc_vecNorm_toLp, lrinc_vecNorm_smul, hv, mul_one, abs_of_pos hr]
  have hA : ∫⁻ x : Vec d, ENNReal.ofReal (|g (x + r • v) - g x| ^ 2) ≤
      ENNReal.ofReal (cst * r ^ (2 * s)) * ENNReal.ofReal C ^ 2 := by
    refine le_trans (le_of_eq ?_) (hh' ▸ lrinc_translate_lintegral_le hs0 hs1.le u₀ ⟨v₀, hb, hC⟩ h')
    rw [← ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)
      (fun x => ENNReal.ofReal (|g (x + r • v) - g x| ^ 2)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ha, (measurePreserving_add_right volume h').quasiMeasurePreserving.ae ha]
      with y h1 h2
    have e : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y = y.ofLp := rfl
    rw [h1, h2, e, WithLp.ofLp_add, hh'def, WithLp.ofLp_toLp, ← Complex.ofReal_sub,
      ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
  have hI : ∫⁻ x in B, ENNReal.ofReal (|u (x + r • v) - u x| ^ (2 : ℝ)) ≤
      ENNReal.ofReal (cst * r ^ (2 * s)) * ENNReal.ofReal C ^ 2 := by
    refine le_trans ?_ hA
    calc _ = ∫⁻ x in B, ENNReal.ofReal (|g (x + r • v) - g x| ^ 2) := by
          refine setLIntegral_congr_fun hBm fun x hx => ?_
          have h1 : χ x = 1 := hχ1 x (hρρ'.trans' hx)
          have h2 : χ (x + r • v) = 1 := by
            refine hχ1 _ ?_
            have := lrinc_vecNorm_add_le (x - c) (r • v)
            rw [lrinc_vecNorm_smul, hv, mul_one, abs_of_pos hr, ← add_sub_right_comm] at this
            linarith [(show Book.Ch02.vecNorm (x - c) < ρ from hx)]
          simp only [hg, h1, h2, one_mul, Real.rpow_two]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  unfold incrementStructureFn
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul (hI.trans ?_)
  rw [← ENNReal.ofReal_pow hC0', ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal hBfin.ne, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : (1 + cst * C ^ 2 / mt) * mt = mt + cst * C ^ 2 := by field_simp
  have := Real.rpow_nonneg hr.le (2 * s)
  nlinarith [mul_nonneg this hmt0.le, sq_nonneg C]

end LagrangianIntermittency
