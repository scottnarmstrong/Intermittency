module

public import IntermittentField.Inviscid.Measure.Interior.Quad
import IntermittentField.Inviscid.Measure.Assembly.Polar

/-!
# The pre-limit bound of Step 5 (Theorem 3.1(d), 07:281)

If `|h| ≤ δ + K 1_N` on `D`, then `‖(ν/σ̄_0(ν)) ∫_D h JᵗJ‖_op ≤ d² (δ τ^ν(D̄) + K τ^ν(N))`, since
`(ν/σ̄)|(JᵗJ)_{ab}| ≤ ½(f_a + f_b) ≤ tr` and `τ^ν = tr Mg^ν`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ivmex_abs_vecDot_le (u v : Vec d) : |vecDot u v| ≤ (vecNormSq u + vecNormSq v) / 2 := by
  unfold vecNormSq vecDot
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i), abs_nonneg (u i), abs_nonneg (v i)]

omit [NeZero d] in
/-- The operator norm is at most the sum of the entries' absolute values. -/
theorem ivmex_ofReal_op_le (A : Mat d) :
    ENNReal.ofReal (matrixOperatorNorm A) ≤ ∑ a, ∑ b, ‖A a b‖ₑ := by
  refine (ENNReal.ofReal_le_ofReal ((matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    (matrixFrobeniusNorm_le_sum_abs_entries A))).trans (le_of_eq ?_)
  exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (A a b)).trans
    (Finset.sum_congr rfl fun a _ ↦ (ENNReal.ofReal_sum_of_nonneg fun b _ ↦ abs_nonneg (A a b)).trans
      (Finset.sum_congr rfl fun b _ ↦ (Real.enorm_eq_ofReal_abs _).symm))

/-- **The pre-limit bound** `ofReal ‖∫ h dMg^ν‖_op ≤ d² (δ τ^ν(D̄) + K τ^ν(N))` when `|h| ≤ δ + K 1_N` on `D`. -/
theorem ivmex_pre_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {h : Vec d → ℝ}
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) {N : Set (Vec d)} (hN : MeasurableSet N)
    (hh : ∀ x ∈ ball (0 : Vec d) (1 / 2), |h x| ≤ δ + K * N.indicator 1 x) :
    ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω h)) ≤ (d : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal δ * ivmeasA_tau M ν ω Set.univ + ENNReal.ofReal K * ivmeasA_tau M ν ω N) := by
  set c := ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hc
  have hc0 : 0 ≤ c := div_nonneg ν.2.le (Annealed.sigmaBar _ _).2.le
  set dens := ivmeasA_dens M ν ω with hdens
  have hdae : AEMeasurable dens (volume.restrict (ball (0 : Vec d) (1 / 2))) :=
    ivmeasA_aemeasurable_dens M ν ω
  -- the bound for one entry
  have hentry (a b : Fin d) : ‖ivmeasC_A M ν ω h a b‖ₑ ≤
      ENNReal.ofReal δ * ivmeasA_tau M ν ω Set.univ + ENNReal.ofReal K * ivmeasA_tau M ν ω N := by
    have e1 : ivmeasC_A M ν ω h a b = ∫ y in ball (0 : Vec d) (1 / 2),
        c * (h y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b) := by
      rw [ivmeasC_A_apply, integral_const_mul, ivmeasA_cube_zero]
    have e2 : ∀ᵐ y ∂volume.restrict (ball (0 : Vec d) (1 / 2)),
        ‖c * (h y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)‖ₑ ≤
          (ENNReal.ofReal δ + ENNReal.ofReal K * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) * dens y := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hfa := ivmeasB_f_nonneg M ν ω (Pi.single a 1) y
      have hfb := ivmeasB_f_nonneg M ν ω (Pi.single b 1) y
      have hsum : ivmeasB_f M ν ω (Pi.single a 1) y + ivmeasB_f M ν ω (Pi.single b 1) y ≤
          2 * ∑ e, ivmeasB_f M ν ω (Pi.single e 1) y := by
        have h1 : ivmeasB_f M ν ω (Pi.single a 1) y ≤ ∑ e, ivmeasB_f M ν ω (Pi.single e 1) y :=
          Finset.single_le_sum (f := fun e ↦ ivmeasB_f M ν ω (Pi.single e 1) y)
            (fun e _ ↦ ivmeasB_f_nonneg M ν ω _ y) (Finset.mem_univ a)
        have h2 : ivmeasB_f M ν ω (Pi.single b 1) y ≤ ∑ e, ivmeasB_f M ν ω (Pi.single e 1) y :=
          Finset.single_le_sum (f := fun e ↦ ivmeasB_f M ν ω (Pi.single e 1) y)
            (fun e _ ↦ ivmeasB_f_nonneg M ν ω _ y) (Finset.mem_univ b)
        linarith
      have hJJ : c * |((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b| ≤
          ∑ e, ivmeasB_f M ν ω (Pi.single e 1) y := by
        rw [ivmeasB_entry]
        have := mul_le_mul_of_nonneg_left (ivmex_abs_vecDot_le (ivbalGrad ν ω (Pi.single a 1) y)
          (ivbalGrad ν ω (Pi.single b 1) y)) hc0
        have ea : ivmeasB_f M ν ω (Pi.single a 1) y = c * vecNormSq (ivbalGrad ν ω (Pi.single a 1) y) := rfl
        have eb : ivmeasB_f M ν ω (Pi.single b 1) y = c * vecNormSq (ivbalGrad ν ω (Pi.single b 1) y) := rfl
        nlinarith [this]
      set ind : ℝ := N.indicator 1 y with hind
      have hind0 : 0 ≤ ind := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have hreal : |c * (h y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)| ≤
          (δ + K * ind) * ∑ e, ivmeasB_f M ν ω (Pi.single e 1) y := by
        rw [abs_mul, abs_of_nonneg hc0, abs_mul, ← mul_assoc, mul_comm c, mul_assoc]
        refine mul_le_mul (hh y hy) hJJ (by positivity) (by nlinarith [hh y hy, abs_nonneg (h y)])
      rw [Real.enorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hδ (mul_nonneg hK hind0),
        ENNReal.ofReal_mul hK, hdens, ivmeasA_dens, ENNReal.ofReal_sum_of_nonneg fun e _ ↦ ivmeasB_f_nonneg M ν ω _ y]
      gcongr
      · by_cases hy' : y ∈ N <;> simp [hind, hy']
      · exact le_rfl
    calc ‖ivmeasC_A M ν ω h a b‖ₑ ≤ ∫⁻ y in ball (0 : Vec d) (1 / 2),
          ‖c * (h y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)‖ₑ := by
          rw [e1]; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y in ball (0 : Vec d) (1 / 2),
          (ENNReal.ofReal δ + ENNReal.ofReal K * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) * dens y :=
          lintegral_mono_ae e2
      _ = ENNReal.ofReal δ * (∫⁻ y in ball (0 : Vec d) (1 / 2), dens y) +
          ENNReal.ofReal K * (∫⁻ y in ball (0 : Vec d) (1 / 2), N.indicator dens y) := by
          have : ∀ y, (ENNReal.ofReal δ + ENNReal.ofReal K * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) * dens y =
              ENNReal.ofReal δ * dens y + ENNReal.ofReal K * N.indicator dens y := fun y ↦ by
            by_cases hy : y ∈ N <;> simp [hy, add_mul]
          simp_rw [this]
          rw [lintegral_add_left' (hdae.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by
          unfold ivmeasA_tau
          rw [Set.univ_inter, ivmeasA_cube_zero, lintegral_indicator hN, Measure.restrict_restrict hN]
  refine (ivmex_ofReal_op_le _).trans ?_
  calc ∑ a, ∑ b, ‖ivmeasC_A M ν ω h a b‖ₑ ≤ ∑ _a : Fin d, ∑ _b : Fin d, (ENNReal.ofReal δ * ivmeasA_tau M ν ω Set.univ +
          ENNReal.ofReal K * ivmeasA_tau M ν ω N) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b
    _ = _ := by simp [sq, mul_assoc, mul_add]

end IntermittentField
