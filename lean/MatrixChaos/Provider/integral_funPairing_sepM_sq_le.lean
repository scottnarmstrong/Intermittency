module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Kernel.Density
import MatrixChaos.Noise.Var.FunPairing
import MatrixChaos.Noise.Var.Pairing
import Mathlib.Algebra.Order.Chebyshev

/-! Proof of `MatrixChaos.integral_funPairing_sepM_sq_le`: Lemma 10.1, `L²` bound:
`E⟨Φ, M_t⟩² ≤ C (1 + |D|) ρ_t² ‖Φ‖²_{L²}` for `Φ` supported in a ball `D`. -/

/-! Lemma 10.1, the `L²` bound (`sections/10-pf-noise.tex:31`): the second moment of
`⟨Φ, E_t - Id⟩` against the mass bound of the measures `ν_t`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- `‖Φ‖²_{L¹} ≤ d² |D| ‖Φ‖²_{L²}` for the entrywise `ℓ¹` norm, `Φ` vanishing outside `D`. -/
private theorem noiseVar_sq_integral_l1_le
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦ2 : ∀ i j, MemLp (fun x => Φ x i j) 2) {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hΦs : ∀ x, x ∉ Metric.ball c r → Φ x = 0) :
    (∫ x, ∑ i, ∑ j, |Φ x i j|) ^ 2 ≤
      d ^ 2 * (volume (Metric.ball c r)).toReal * ∫ x, frobNorm (Φ x) ^ 2 := by
  set D := Metric.ball c r with hD
  set f := fun x => ∑ i, ∑ j, |Φ x i j| with hf
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hfm : MemLp f 2 := memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hΦ2 i j).abs
  have hfD : MemLp f 2 (volume.restrict D) := hfm.restrict _
  have hf0 : ∀ x, x ∉ D → f x = 0 := fun x hx => by simp [hf, hΦs x hx]
  have hsqi : Integrable fun x => frobNorm (Φ x) ^ 2 := by
    simp only [frobNorm_sq_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hΦ2 i j).integrable_sq
  have hpt : ∀ x, f x ^ 2 ≤ d ^ 2 * frobNorm (Φ x) ^ 2 := fun x => by
    rw [frobNorm_sq_eq_sum_entries, pow_two (d : ℝ), mul_assoc]
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs]
  set m := (volume D).toReal with hm
  set I := ∫ x in D, f x with hI
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmr : (volume.restrict D).real Set.univ = m := by
    rw [measureReal_restrict_apply_univ, hm, measureReal_def]
  have hCS : I ^ 2 ≤ m * ∫ x in D, f x ^ 2 := by
    rcases hm0.eq_or_lt with h0 | h0
    · have : volume.restrict D = 0 := by
        rw [Measure.restrict_eq_zero]
        exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right measure_ball_lt_top.ne
      simp [hI, this]
    have hfi := hfD.integrable one_le_two
    have h : 0 ≤ ∫ x in D, (f x - I / m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e : (fun x => (f x - I / m) ^ 2) =
        fun x => f x ^ 2 - 2 * (I / m) * f x + (I / m) ^ 2 := by
      funext x
      ring
    have hmid : Integrable (fun x => 2 * (I / m) * f x) (volume.restrict D) := hfi.const_mul _
    rw [e, integral_add (hfD.integrable_sq.sub' hmid) (integrable_const _),
      integral_sub hfD.integrable_sq hmid, integral_const_mul, integral_const, hmr, ← hI,
      smul_eq_mul] at h
    have h' := mul_nonneg hm0 h
    have e' : m * ((∫ x in D, f x ^ 2) - 2 * (I / m) * I + m * (I / m) ^ 2) =
        m * (∫ x in D, f x ^ 2) - I ^ 2 := by
      field_simp
      ring
    rw [e'] at h'
    linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, ← hI]
  refine hCS.trans ?_
  have h : ∫ x in D, f x ^ 2 ≤ d ^ 2 * ∫ x, frobNorm (Φ x) ^ 2 := by
    rw [← integral_const_mul]
    exact (integral_mono hfD.integrable_sq (hsqi.const_mul _).restrict hpt).trans
      (setIntegral_le_integral (hsqi.const_mul _) (.of_forall fun x => by positivity))
  exact (mul_le_mul_of_nonneg_left h hm0).trans_eq (by ring)

/-- Lemma 10.1, second sentence: there is `C`, depending only on `(d, γ, k₀)`, such that for
every Borel `Φ : ℝ^d → ℝ^{d×d}` in `L²` which vanishes outside a ball `D`,
`E[⟨Φ, M_t⟩²] ≤ C (1 + |D|) ρ_t² ‖Φ‖²_{L²}` for `t ≥ 1` (setting of Section 10; `M_t` formed from
any jointly measurable version). -/
theorem integral_funPairing_sepM_sq_le (hd : 2 ≤ d) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ → IsRadial φ →
      ∀ β : ℝ, β ^ 2 = γ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsJointVersion hX β E' →
      ∀ (Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
        (r : ℝ), Measurable Φ → MemLp (fun x => frobNorm (Φ x)) 2 →
        (∀ x, x ∉ Metric.ball c r → Φ x = 0) → ∀ t : ℝ≥0, 1 ≤ t →
        Integrable (fun ω => funPairing Φ (E' t ω) ^ 2) P ∧
        ∫ ω, funPairing Φ (E' t ω) ^ 2 ∂P ≤
          C * (1 + (volume (Metric.ball c r)).toReal) * noiseRho d γ t ^ 2 *
            ∫ x, frobNorm (Φ x) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := Noise.exists_integral_noiseDensity_le (d := d) (γ := γ) (by omega) hγ
  refine ⟨2 * max C₀ 0 + 4 * d ^ 2, ?_⟩
  intro φ hk _ β hβ Ω _ P _ X hX E' hE' Φ c r hΦm hΦ hΦs t ht
  have hm : ∀ i j, Measurable fun x => Φ x i j := fun i j => (hΦm.eval (a := i)).eval
  have h2 : ∀ i j, MemLp (fun x => Φ x i j) 2 := fun i j =>
    hΦ.mono (hm i j).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact abs_apply_le_frobNorm _ i j)
  obtain ⟨-, hmem, hle⟩ := Noise.noiseVar_funPairing hd hk hE' t hm h2 hΦs
  refine ⟨hmem.integrable_sq, hle.trans ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hmain := (Noise.noiseVar_pairing hd hk hE' t one_pos hm h2 hΦs).2.2 ht0
  simp only [one_smul, one_pow, mul_one, inv_one, hβ] at hmain
  set S := ∫ x, frobNorm (Φ x) ^ 2 with hS
  set I := ∫ x, ∑ i, ∑ j, |Φ x i j| with hI
  set m := (volume (Metric.ball c r)).toReal with hmdef
  set ρ := noiseRho d γ t with hρ
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hIS : I ^ 2 ≤ d ^ 2 * m * S := noiseVar_sq_integral_l1_le h2 hΦs
  have hρ1 : 1 ≤ ρ := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    rw [hρ, noiseRho]
    split_ifs
    · exact Real.one_le_sqrt.2 ht1
    · exact Real.one_le_exp (div_nonneg (mul_nonneg (sub_nonneg.2 hγ) t.coe_nonneg) zero_le_two)
  have hfrob : ∀ x, frob (Φ x) (Φ x) = frobNorm (Φ x) ^ 2 := fun x => by
    rw [frobNorm_sq_eq_sum_entries, frob_eq_sum_entries]
    simp only [pow_two]
  have hcorr : |∫ w, Noise.noiseCorr Φ w * Noise.noiseDensity k₀ γ t w| ≤ max C₀ 0 * S := by
    obtain ⟨hνi, hνle⟩ := hC₀ k₀ φ hk t ht
    have hψ : ∀ w, |Noise.noiseCorr Φ w| ≤ S := fun w => by
      simpa only [hfrob] using Noise.abs_noiseCorr_le h2 w
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hνi.const_mul S) (.of_forall fun w => ?_)).trans ?_
    · have hν := Noise.noiseDensity_nonneg hk ((Nat.cast_nonneg d).trans hγ) t w
      rw [norm_mul, Real.norm_of_nonneg hν]
      exact mul_le_mul_of_nonneg_right (hψ w) hν
    · rw [integral_const_mul, mul_comm (max C₀ 0)]
      exact mul_le_mul_of_nonneg_left (hνle.trans (le_max_left _ _)) hS0
  have hZ : ∫ ω, (∫ x, frob (Φ x) (E' t ω x - 1)) ^ 2 ∂P ≤ ρ ^ 2 * (max C₀ 0 * S) + I ^ 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h := (abs_le.1 hmain).2
    rw [sub_le_iff_le_add'] at h
    refine h.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcorr)
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d))).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) hd1)
      (mul_nonneg (le_max_right _ _) hS0)
  have hT : (∫ x, frob (Φ x) 1) ^ 2 ≤ I ^ 2 := by
    have hΦi := Noise.integrable_entry_of_memLp_ball h2 hΦs
    have h : ‖∫ x, frob (Φ x) 1‖ ≤ I := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hΦi i j).abs) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, frob_eq_sum_entries]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [one_apply]
      split_ifs <;> simp
    exact sq_le_sq.2 (h.trans (le_abs_self I))
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
  have hI2 : I ^ 2 ≤ d ^ 2 * m * S * ρ ^ 2 :=
    hIS.trans (le_mul_of_one_le_right (by positivity) hρ2)
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hextra : 0 ≤ 2 * max C₀ 0 * m * ρ ^ 2 * S + 4 * d ^ 2 * ρ ^ 2 * S := by positivity
  linarith

end MatrixChaos.Provider
