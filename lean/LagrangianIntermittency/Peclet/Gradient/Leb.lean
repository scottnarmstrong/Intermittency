module

public import AnomalousScaling.Exports.LagrangianP2Reg

/-!
# Lebesgue points along Euclidean balls (the last step of Lemma 5.1, `05-peclet.tex:18`)

Mathlib's differentiation theorem is stated for sup-norm balls of `Vec d`; since a sup-ball of radius
`t/(2√d)` lies inside the Euclidean ball of radius `t` and the ratio of the two volumes is a constant
`κ_d` independent of `t`, a nonnegative integrable `f` satisfies `κ_d f(x) ≤ K` at almost every `x`
whenever its averages over some sequence of Euclidean balls `B_{t_l}(x)`, `t_l ↓ 0`, are at most `K`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace LagrangianIntermittency

variable {d : ℕ}

/-- **Lebesgue points along Euclidean balls**: for a nonnegative integrable `f`, almost every `x`
has `κ f(x) ≤ K` whenever the Euclidean-ball averages at radii `t_l ↓ 0` are at most `K`. -/
theorem ligrad_lebesgue (d : ℕ) [NeZero d] : ∃ κ : ℝ, 0 < κ ∧ ∀ {f : Vec d → ℝ}, Integrable f →
    (∀ x, 0 ≤ f x) → ∀ᵐ x ∂volume, ∀ (t : ℕ → ℝ) (K : ℝ), (∀ l, 0 < t l) →
      Tendsto t atTop (𝓝 0) →
      (∀ l, (volume (euclideanBall x (t l))).toReal⁻¹ * ∫ y in euclideanBall x (t l), f y ≤ K) →
      κ * f x ≤ K := by
  set V : ℝ := (volume (Metric.ball (0 : Vec d) 1)).toReal with hV
  set ω : ℝ := (volume (smallContrastUnitBall d)).toReal with hω
  have hVpos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hωpos : 0 < ω := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero (0 : Vec d) one_pos))
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨((2 * Real.sqrt d)⁻¹) ^ d * V / ω, by positivity, fun {f} hf hf0 ↦ ?_⟩
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (Vec d))).ae_tendsto_average
    hf.locallyIntegrable] with x hx t K ht ht0 hK
  set s : ℕ → ℝ := fun l ↦ t l / (2 * Real.sqrt d) with hs
  have hspos : ∀ l, 0 < s l := fun l ↦ div_pos (ht l) (by positivity)
  have hs0 : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hs] using ht0.div_const (2 * Real.sqrt d))
      (Eventually.of_forall hspos)
  have hlim := (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Vec d)) x)).comp hs0
  refine le_of_tendsto ((hlim.const_mul _)) (Eventually.of_forall fun l ↦ ?_)
  simp only [Function.comp]
  set I := ∫ y in euclideanBall x (t l), f y with hI
  have hsub : Metric.closedBall x (s l) ⊆ euclideanBall x (t l) := fun y hy ↦ by
    have h1 : ∀ i, (y i - x i) ^ 2 ≤ s l ^ 2 := fun i ↦ by
      have : |y i - x i| ≤ s l := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (y - x) i).trans (mem_closedBall_iff_norm.1 hy)
      exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
    have h2 : euclideanSqDist y x ≤ d * s l ^ 2 := by
      simp only [euclideanSqDist, vecNormSq, vecDot]
      calc ∑ i, (y - x) i * (y - x) i ≤ ∑ _i : Fin d, s l ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by simpa [sq] using h1 i
        _ = d * s l ^ 2 := by simp
    have h3 : (d : ℝ) * s l ^ 2 = t l ^ 2 / 4 := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
      simp only [hs, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      field_simp
      norm_num
    show euclideanSqDist y x < t l ^ 2
    nlinarith [ht l]
  have hvolC : volume.real (Metric.closedBall x (s l)) = s l ^ d * V := by
    rw [Measure.real, Measure.addHaar_closedBall volume x (hspos l).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by have := hspos l; positivity), Module.finrank_fin_fun]
  have hvolE := volume_euclideanBall_toReal_eq_unit_mul_pow x (ht l)
  have hmono : ∫ y in Metric.closedBall x (s l), f y ≤ I :=
    setIntegral_mono_set hf.integrableOn (Eventually.of_forall hf0) (Eventually.of_forall hsub)
  have key : ((2 * Real.sqrt d)⁻¹) ^ d * V / ω * (s l ^ d * V)⁻¹ = (ω * t l ^ d)⁻¹ := by
    have := ht l
    have h2d : (2 * Real.sqrt d) ≠ 0 := by positivity
    simp only [hs, div_pow, inv_pow]
    field_simp
  have hKl := hK l
  rw [hvolE] at hKl
  rw [setAverage_eq, hvolC, smul_eq_mul, ← mul_assoc, key]
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (mul_nonneg hωpos.le (pow_nonneg (ht l).le _)))).trans hKl

end LagrangianIntermittency
