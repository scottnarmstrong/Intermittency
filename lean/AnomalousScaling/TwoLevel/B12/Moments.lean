module

public import AnomalousScaling.TwoLevel.B12.SlopeEntryMoments
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The operator-norm moment bound for the linear slope

Sum the entry bounds and use the range condition in AZ Theorem 9.2(b).
For orders below two the probability-space moment comparison applies.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Real Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem matrixOperatorNorm_eLpNorm'_le_of_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Mat d} {q : ℝ} (hq : 1 ≤ q)
    (hA : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ) {K : ℝ≥0∞}
    (h : ∀ i j, eLpNorm' (fun ω ↦ A ω i j) q μ ≤ K) :
    AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (A ω)) μ ∧
      eLpNorm' (fun ω ↦ matrixOperatorNorm (A ω)) q μ ≤ (d : ℝ≥0∞) ^ 2 * K := by
  classical
  have he : A = fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (A ω i j) • Matrix.single i j (1 : ℝ) := by
    funext ω
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
  have hm : AEStronglyMeasurable A μ := by
    conv_lhs => rw [he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hA i j).smul_const _
  refine ⟨ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hm, ?_⟩
  let f (z : Fin d × Fin d) (ω : Ω) := |A ω z.1 z.2|
  have hf (z : Fin d × Fin d) : eLpNorm' (f z) q μ ≤ K := by
    have hh := eLpNorm'_norm_rpow (μ := μ) (fun ω ↦ A ω z.1 z.2) q 1 one_pos
    simp only [Real.rpow_one, mul_one, ENNReal.rpow_one, Real.norm_eq_abs] at hh
    exact hh.le.trans (h z.1 z.2)
  have hnorm (ω : Ω) : ‖matrixOperatorNorm (A ω)‖ ≤ ‖(∑ z, f z) ω‖ := by
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Finset.sum_apply]
    have hn : 0 ≤ ∑ z : Fin d × Fin d, f z ω :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry (A ω)
  refine ((eLpNorm'_mono_ae (zero_le_one.trans hq) (.of_forall hnorm)).trans
    (eLpNorm'_sum_le (μ := μ) (s := Finset.univ) (f := f)
      (fun z _ ↦ (hA z.1 z.2).norm) hq)).trans ?_
  exact (Finset.sum_le_sum fun z _ ↦ hf z).trans_eq (by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, pow_two])

/-- The linear-slope estimate of AZ Theorem 9.2(b), including moment finiteness. -/
theorem exists_eLpNorm'_twoLinearSlope_le (d J0 N : ℕ) [NeZero d] {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (h h₃ : ℕ), 3 ≤ h →
      ∀ {n L' L m : ℤ} (hs : IsTwoScales n h J0 N h₃ L' L m) (i : pairIndex d n L' L m)
        (q : ℝ), 1 ≤ q → q * γ * (h : ℝ) ^ 4 ≤ 1 →
      let X (ω : ℤ → ShellField d) := matrixOperatorNorm (twoLinearSlope M hs.order (L' - h₃) i ω)
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm' X q M.P.toMeasure ≤ ENNReal.ofReal (C * √(q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := exists_eLpNorm'_twoLinearSlope_entry_le d J0 N hcstar
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨4 * (d : ℝ) ^ 2 * C, γ₀, by positivity, hγ₀, ?_⟩
  intro M γ hM hγ h' h₃ hh n L' L m hs i q hq hsmall X
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hh1 : (1 : ℝ) ≤ h' := by exact_mod_cast (show 1 ≤ h' by omega)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hgamh : γ * h' ≤ 1 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul (le_mul_of_one_le_left hγp.le hq) (le_self_pow₀ hh1 (by norm_num)) (by positivity)
      (by positivity)
  let q₀ := max q 2
  have hq₀ : 2 ≤ q₀ := le_max_right _ _
  have hqle : q ≤ q₀ := le_max_left _ _
  have hq₂ : q₀ ≤ 2 * q := max_le (by linarith) (by linarith)
  have he (r s : Fin d) := h M γ hM hγ h' h₃ hh hgamh hs i r s q₀ hq₀
  obtain ⟨hm, hnorm⟩ := matrixOperatorNorm_eLpNorm'_le_of_entries (by linarith)
    (fun r s ↦ (he r s).1) (fun r s ↦ (he r s).2)
  have hnormq : eLpNorm' X q M.P.toMeasure ≤ eLpNorm' X q₀ M.P.toMeasure := by
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
      eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (f := X) (μ := M.P.toMeasure) hq0 hqle hm
  have hsqrt : √(q₀ * γ) ≤ 2 * √(q * γ) := by
    have ht := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hq₂ hγp.le)
    rw [mul_assoc, Real.sqrt_mul zero_le_two] at ht
    have hsqrt₂ : √(2 : ℝ) ≤ 2 := Real.sqrt_le_self_iff.2 (Or.inr (by norm_num))
    exact ht.trans (mul_le_mul_of_nonneg_right hsqrt₂ (Real.sqrt_nonneg _))
  have hsquare : q * γ * (h' : ℝ) ^ 2 ≤ √(q * γ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ = (q * γ) * (q * γ * (h' : ℝ) ^ 4) := by ring
      _ ≤ q * γ * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := mul_one _
  have hmixed : q₀ * γ * (h' : ℝ) ^ 2 ≤ 2 * √(q * γ) := by
    have hqA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq₂ hγp.le) (sq_nonneg (h' : ℝ))
    exact hqA.trans (by nlinarith only [hsquare])
  have hp : eLpNorm' X q M.P.toMeasure ≤ ENNReal.ofReal (4 * (d : ℝ) ^ 2 * C * √(q * γ)) := by
    refine (hnormq.trans hnorm).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (d : ℝ) ^ 2 * (C * (2 * √(q * γ) + 2 * √(q * γ))) := by gcongr
      _ = _ := by ring
  have hi : MemLp X (ENNReal.ofReal q) M.P.toMeasure := by
    apply memLp_iff.2
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq0.le]
    exact hp.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hi, hp⟩

end AnomalousScaling.TwoLevel
