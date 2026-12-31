module

public import MatrixChaos.Composition.Kunita.Forward.Position
public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Kunita.Forward.Adapted
import MatrixChaos.Composition.Kunita.Sum.Isometry
import MatrixChaos.Composition.Kunita.Sum.Cauchy

/-! # The Itô sums along the flow converge to `x - φ_{s,t}(x)`

The Euler positions satisfy the discrete equation exactly, `x - Y_N = ∑ c_j ΔW_j(Y_j)`, and converge
to `φ_{s,t}(x)` in `L²`. The sums along the flow itself differ from those along the Euler positions
by a martingale transform, whose second moment is at most `A B² ∑ δ E‖φ_{s,t_j}(x) - Y_j‖²`
(Kunita's isometry), and this tends to zero by the uniform convergence of positions
(`sections/01-statements.tex:235`, second clause of Proposition 3.3(i);
`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The discrete equation, exactly.** -/
theorem fieldStochSum_euler_eq {s t : ℝ≥0} {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    -(∑ k ∈ range N, Real.sqrt (g (kunitaGrid s t N k)) •
        ((W (kunitaGrid s t N (k + 1)) ω (flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
            (kunitaPartition s t N k) ω x) -
          W (kunitaGrid s t N k) ω (flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
            (kunitaPartition s t N k) ω x)))) =
      compEulerFlow W g s t N ω x - x := by
  set Y : ℕ → EuclideanSpace ℝ (Fin d) := fun k => flowEuler (fun u ω y => -W u ω y)
    (fun u _ => Real.sqrt (g u)) (kunitaPartition s t N k) ω x with hYdef
  have hY : ∀ k, Y (k + 1) - Y k = -(Real.sqrt (g (kunitaGrid s t N k)) •
      (W (kunitaGrid s t N (k + 1)) ω (Y k) - W (kunitaGrid s t N k) ω (Y k))) := fun k => by
    simp only [hYdef, flowEuler_kunitaPartition_succ, Function.comp_apply, flowStep, neg_sub_neg,
      add_sub_cancel_left, ← smul_neg, neg_sub]
  have e : compEulerFlow W g s t N ω x = Y N := by
    rw [compEulerFlow_eq_flowEuler _ _ _ _ _ hN]
    rfl
  have h0 : Y 0 = x := by simp [hYdef, flowEuler_kunitaPartition_zero]
  rw [e, ← h0, ← sum_range_sub Y N, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => (hY k).symm

/-- **The sums along the flow and along the Euler positions.** The difference is a martingale
transform of the position errors, of second moment at most `A ε²` if all position errors are at most
`ε` in `L²`. -/
theorem compFlow_exists_sum_sub_euler_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {ε : ℝ}, 0 ≤ ε →
      (∀ j ≤ 2 ^ n, eLpNorm (fun ω => flowEuler (fun u ω y => -W u ω y)
        (fun u _ => Real.sqrt (g u)) (kunitaPartition s t (2 ^ n) j) ω x -
          φ s (kunitaGrid s t (2 ^ n) j) ω x) 2 P ≤ ENNReal.ofReal ε) →
      MemLp (fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t
          (2 ^ n) ω - (x - compEulerFlow W g s t (2 ^ n) ω x)) 2 P ∧
        ∫ ω, ‖fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t (2 ^ n) ω -
          (x - compEulerFlow W g s t (2 ^ n) ω x)‖ ^ 2 ∂P ≤ A * ε ^ 2 := by
  have h := hW.isFlowDriver_forward hd hQ s t
  obtain ⟨A₀, hA₀, hA⟩ := h.exists_integral_norm_sum_increment_sub_sq_le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  refine ⟨A₀ * B ^ 2 * ((t - s : ℝ≥0) : ℝ), by positivity, fun {n ε} hε0 hY => ?_⟩
  set N : ℕ := 2 ^ n with hN
  have hN0 : 0 < N := by positivity
  set τ : ℕ → ℝ≥0 := kunitaGrid s t N with hτdef
  have hτ : ∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t := fun k hk =>
    ⟨le_kunitaGrid k, kunitaGrid_mono k.le_succ, kunitaGrid_le hst (Nat.succ_le_of_lt hk)⟩
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => flowEuler (fun u ω y => -W u ω y)
    (fun u _ => Real.sqrt (g u)) (kunitaPartition s t N k) ω x with hZ
  set Z' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => φ s (τ k) ω x with hZ'
  have hZm : ∀ k < N, Measurable[compSigma P W s (τ k)] (Z k) := fun k _ =>
    measurable_compSigma_flowEuler hd hQ hW (fun w hw => mem_Icc_of_mem_kunitaPartition hw) x
  have hZ'm : ∀ k < N, Measurable[compSigma P W s (τ k)] (Z' k) := fun k _ =>
    compFlow_measurable_compSigma hd hQ hW hφ (le_kunitaGrid k) x
  have hmem : ∀ k < N, MemLp (fun ω => Z k ω - Z' k ω) 2 P := fun k hk => by
    exact (hY k (Nat.le_of_lt hk)).trans_lt ENNReal.ofReal_lt_top
  have hint : ∀ k < N, Integrable (fun ω => ‖Z k ω - Z' k ω‖ ^ 2) P := fun k hk =>
    (memLp_two_iff_integrable_sq_norm (hmem k hk).aestronglyMeasurable).1 (hmem k hk)
  obtain ⟨hMem, hbound⟩ := hA hτ (fun k _ => Real.sqrt (g (τ k))) (fun _ => B) Z Z'
    (fun k _ => measurable_const) (fun k hk ω => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        hB (τ k) ⟨zero_le, (hτ k hk).2.1.trans (hτ k hk).2.2⟩) hZm hZ'm hint
  have hD : (fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t N ω -
      (x - compEulerFlow W g s t N ω x)) = fun ω => ∑ k ∈ range N, Real.sqrt (g (τ k)) •
        ((-W (τ (k + 1)) ω (Z k ω) - -W (τ k) ω (Z k ω)) -
          (-W (τ (k + 1)) ω (Z' k ω) - -W (τ k) ω (Z' k ω))) := funext fun ω => by
    have h1 := fieldStochSum_euler_eq (W := W) (g := g) (s := s) (t := t) hN0 x ω
    rw [fieldStochSum_zero]
    calc _ = (∑ k ∈ range N, Real.sqrt (g (τ k)) •
          (W (τ (k + 1)) ω (Z' k ω) - W (τ k) ω (Z' k ω))) +
        (compEulerFlow W g s t N ω x - x) := by abel
      _ = ∑ k ∈ range N, (Real.sqrt (g (τ k)) • (W (τ (k + 1)) ω (Z' k ω) - W (τ k) ω (Z' k ω)) -
          Real.sqrt (g (τ k)) • (W (τ (k + 1)) ω (Z k ω) - W (τ k) ω (Z k ω))) := by
        rw [← h1, ← sub_eq_add_neg, sum_sub_distrib]
      _ = _ := sum_congr rfl fun k _ => by
        simp only [neg_sub_neg, ← smul_sub]
        module
  have hD' := congrFun hD
  simp only [hD']
  refine ⟨hMem, hbound.trans ?_⟩
  have hk2 : ∀ k < N, ∫ ω, ‖Z k ω - Z' k ω‖ ^ 2 ∂P ≤ ε ^ 2 := fun k hk =>
    (integral_norm_sq_le_iff (hmem k hk) hε0).2 (hY k hk.le)
  have hδ : ∀ k, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) / N := fun k => by
    rw [hτdef, kunitaPartition_grid_succ_sub, NNReal.coe_div, NNReal.coe_natCast]
  have hNr : (N : ℝ) ≠ 0 := by positivity
  calc A₀ * ∑ k ∈ range N, B ^ 2 * (((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ∫ ω, ‖Z k ω - Z' k ω‖ ^ 2 ∂P)
      ≤ A₀ * ∑ k ∈ range N, B ^ 2 * (((t - s : ℝ≥0) : ℝ) / N * ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hA₀
        rw [hδ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk2 k (mem_range.1 hk))
          (by positivity)) (by positivity)
    _ = A₀ * B ^ 2 * ((t - s : ℝ≥0) : ℝ) * ε ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-- **Clause 2 of Proposition 3.3(i).** The Itô sums along the flow converge to `x - φ_{s,t}(x)`. -/
theorem compFlow_tendstoInMeasure_fieldStochSum (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInMeasure P (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W
      (fun u ω => φ s u ω x) s t (2 ^ n) ω) atTop (fun ω => x - φ s t ω x) := by
  obtain ⟨A, hA0, hA⟩ := compFlow_exists_sum_sub_euler_le hd hQ hW hg hφ hst x
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  obtain ⟨e, he, her⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hq : 0 < (e : ℝ) / 2 := by
    have : (0 : ℝ) < e := by exact_mod_cast he
    positivity
  set q : ℝ := (e : ℝ) / 2 with hqdef
  set a : ℝ := Real.sqrt A with hadef
  have hε : 0 < q / (a + 1) := by positivity
  obtain ⟨n₁, hn₁⟩ := compFlow_tendsto_position_uniform hd hQ hW hg hφ hst x hε
  have hE := ((hφ.tendsto_euler s t hst x).2.eventually_lt_const
    (ENNReal.ofReal_pos.2 hq))
  filter_upwards [eventually_ge_atTop n₁, hE] with n hn hnE
  obtain ⟨hMem, hbd⟩ := hA hε.le (hn₁ n hn)
  have hDq : eLpNorm (fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x)
      s t (2 ^ n) ω - (x - compEulerFlow W g s t (2 ^ n) ω x)) 2 P ≤ ENNReal.ofReal q := by
    refine (integral_norm_sq_le_iff hMem hq.le).1 (hbd.trans ?_)
    have : a * (q / (a + 1)) ≤ q := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg A]
    calc A * (q / (a + 1)) ^ 2 = (a * (q / (a + 1))) ^ 2 := by
          rw [mul_pow, hadef, Real.sq_sqrt hA0]
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  have hnE' : eLpNorm (fun ω => φ s t ω x - compEulerFlow W g s t (2 ^ n) ω x) 2 P <
      ENNReal.ofReal q :=
    (eLpNorm_sub_comm (fun ω => φ s t ω x) (fun ω => compEulerFlow W g s t (2 ^ n) ω x) 2 P).trans_lt
      hnE
  have e1 : (fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t
        (2 ^ n) ω - (x - φ s t ω x)) =
      (fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t (2 ^ n) ω -
        (x - compEulerFlow W g s t (2 ^ n) ω x)) +
        fun ω => φ s t ω x - compEulerFlow W g s t (2 ^ n) ω x := funext fun ω => by
    simp only [Pi.add_apply]
    abel
  have hfin := eLpNorm_add_le (p := 2) (μ := P) one_le_two
    (f := fun ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W (fun u ω => φ s u ω x) s t
      (2 ^ n) ω - (x - compEulerFlow W g s t (2 ^ n) ω x))
    (g := fun ω => φ s t ω x - compEulerFlow W g s t (2 ^ n) ω x)
  rw [← e1] at hfin
  refine hfin.trans ?_
  refine ((add_le_add hDq hnE'.le).trans_eq ?_).trans her.le
  rw [← ENNReal.ofReal_add hq.le hq.le, hqdef, ← two_mul, mul_div_cancel₀ _ two_ne_zero,
    ENNReal.ofReal_coe_nnreal]

end MatrixChaos
