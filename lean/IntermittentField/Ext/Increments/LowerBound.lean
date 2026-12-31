module

public import IntermittentField.Frozen.Defs.incrementMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.IncRate.AnnealedLower
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Second.Pass2.Integrate

/-! The annealed face-gradient lower estimate in terms of the selected increment. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Lemma 11.7 for the jointly measurable representative of the selected field, with the
fine-cell error expressed through the inviscid structure function. -/
theorem inc_projected_moment_le (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d)
      (U : (ℤ → ShellField d) → Vec d → Vec d → ℝ),
      Measurable (fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d, inviscidSolution 0 e ω =
        fun x ↦ ∑ i, e i * inviscidSolution 0 (Pi.single i 1) ω x) →
      ∀ p : ℝ, ∀ hp : 2 ≤ p, ∀ e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ e' : Vec d,
      (∀ (L : ℤ) (hL : 2 ≤ L),
        (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-L) (-2)) fun y ↦
          vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-L) y) (-L) ω) (WithLp.ofLp e.val)) ^ p)
          ∂M.P.toMeasure) ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p L hL) →
      ∀ (N k : ℤ), ∀ (_hN : 4 ≤ N), 3 ≤ k → k ≤ N - 1 →
      ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))),
        (3 : ℝ) ^ (-N - 1) ≤ r → r < (3 : ℝ) ^ (-N) →
      let L := -N - 1 + k
      let F (ω : ℤ → ShellField d) := ENNReal.ofReal (cellAvg (cellIndex d L (-2)) fun y ↦
        |vecDot (WithLp.ofLp v.val)
          (matVecMul (inviscidCellMatrix 0 (latticePt L y) L ω) (WithLp.ofLp e.val))| ^ p)
      (∫⁻ ω, F ω ∂M.P.toMeasure) ^ (1 / p : ℝ) ≤
        ENNReal.ofReal r⁻¹ * incrementMoment M p hp r hr e v ^ (1 / p : ℝ) +
        ENNReal.ofReal (C * Real.sqrt d * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
          ∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ))) *
            inviscidStructureFn M e' p (N + s) (by omega) ^ (1 / p : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := incrate_annealed_faceGrad_le_increment d hd
  refine ⟨C, hC, ?_⟩
  intro M U hU hEq hlin p hp e v e' Hvec N k hN hk hkN r hr hrlo hrhi L F
  let μ := M.P.toMeasure
  let e₀ : Vec d := WithLp.ofLp e.val
  let v₀ : Vec d := WithLp.ofLp v.val
  let u (ω : ℤ → ShellField d) := U ω e₀
  have hmu : Measurable (fun z : (ℤ → ShellField d) × Vec d ↦ u z.1 z.2) :=
    hU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hcu : ∀ᵐ ω ∂μ, ContinuousOn (u ω) (closure (cube 0 0)) := by
    filter_upwards [hEq] with ω hω
    change ContinuousOn (U ω e₀) _
    rw [hω e₀]
    exact (continuous_inviscidSolution 0 e₀ ω).continuousOn
  have hface : ∀ᵐ ω ∂μ, ∀ c l, cubeFaceGrad c l (u ω) =
      matVecMul (inviscidCellMatrix 0 c l ω) e₀ := by
    filter_upwards [hEq, hlin] with ω he hl c l
    change cubeFaceGrad c l (U ω e₀) = _
    rw [he e₀]
    exact exosc_faceGrad_inviscid _ (hl e₀) c l
  have h := HC μ u hmu hcu (-N - 1) k hk (by omega) r hrlo
    (by simpa only [sub_add_cancel] using hrhi) v₀ (extwo_vecNorm_sphere v) p hp
  have hleft : (∫⁻ ω, F ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (cellAvg
      (cellIndex d L (-2)) fun y ↦ |vecDot v₀ (cubeFaceGrad (latticePt L y) L (u ω))| ^ p) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hface] with ω hω
    simp only [F, hω, v₀, e₀]
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hq : 0 ≤ (1 / p : ℝ) := (one_div_pos.2 hp0).le
  have hx : (∫⁻ ω, ENNReal.ofReal (volumeAverage (cube 0 (-2)) fun x ↦
      |(u ω (x + r • v₀) - u ω x) / r| ^ p) ∂μ) =
      ENNReal.ofReal (r⁻¹ ^ p) * incrementMoment M p hp r hr e v := by
    unfold incrementMoment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω hω
    have hz : WithLp.ofLp (radialDisplacement r hr v).val = r • v₀ := rfl
    simp only [inviscidIncrement, hz, u, hω e₀, e₀]
    simp only [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.1.le),
      Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hr.1.le), volumeAverage]
    rw [integral_mul_const, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.1.le) _)]
    congr 1
    ring
  rw [hleft]
  refine h.trans ?_
  rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg
    (Real.rpow_nonneg (inv_nonneg.mpr hr.1.le) _) hq, ← Real.rpow_mul (inv_nonneg.mpr hr.1.le),
    mul_one_div_cancel hp0.ne', Real.rpow_one]
  apply add_le_add_right
  have htail (s : ℕ) : (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N - 1 + 1 - s) (-2)) fun y ↦
      vecNorm (cubeFaceGrad (latticePt (-N - 1 + 1 - s) y) (-N - 1 + 1 - s) (u ω)) ^ p) ∂μ) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (N + s) (by omega) := by
    rw [show -N - 1 + 1 - (s : ℤ) = -(N + s) by ring]
    refine le_of_eq_of_le (lintegral_congr_ae (hface.mono fun ω hω ↦ ?_)) (Hvec _ (by omega))
    simp only [hω, e₀]
  have hmul := ENNReal.tsum_le_tsum (fun s : ℕ ↦ mul_le_mul_right (ENNReal.rpow_le_rpow (htail s) hq)
    (ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)))))
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq] at hmul
  let a := (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))
  change ENNReal.ofReal (C * a) * _ ≤ ENNReal.ofReal (C * Real.sqrt d * a) * _
  refine (mul_le_mul_right hmul _).trans_eq ?_
  simp_rw [mul_left_comm (ENNReal.ofReal _ : ℝ≥0∞) (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) ^ (1 / p : ℝ))]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg d) _) hq, ← Real.rpow_mul (Nat.cast_nonneg d),
    show (p / 2) * (1 / p) = (1 / 2 : ℝ) by field_simp,
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))]
  congr 1
  dsimp [a]
  ring

end IntermittentField
