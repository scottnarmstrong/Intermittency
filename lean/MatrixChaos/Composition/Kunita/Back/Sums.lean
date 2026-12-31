module

public import MatrixChaos.Composition.Kunita.Back.Position
public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Kunita.Sum.Cauchy
import MatrixChaos.Composition.Kunita.Sum.Isometry
import MatrixChaos.Frozen.measurable_compSigma_compE
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The backward Itô sums along `Y` converge to `Y_{s,t}(x) - x`

The backward Euler positions satisfy the discrete backward equation exactly,
`compEulerBack x - x = ∑_j c_j ΔV_j(Z_j)` for the reversed noise `V`. The sums along `Y` differ from
those along the Euler positions by a martingale transform of the reversed noise, whose second
moment is at most `A B² ∑ δ E‖Y_j - Z_j‖²` (Kunita's isometry), and this tends to zero by the uniform
convergence of positions (`sections/01-statements.tex:243-245`, first clause of Proposition 3.3(ii);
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

/-- **The discrete backward equation, exactly.** -/
theorem compEulerBack_sub_eq_sum {s t : ℝ≥0} {N : ℕ} (hst : s ≤ t) (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    compEulerBack W g s t N ω x - x =
      ∑ j ∈ range N, Real.sqrt (g (t - kunitaGrid 0 (t - s) N (j + 1))) •
        (revNoise W t (kunitaGrid 0 (t - s) N (j + 1)) ω
            (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
              (kunitaPartition 0 (t - s) N j) ω x) -
          revNoise W t (kunitaGrid 0 (t - s) N j) ω
            (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
              (kunitaPartition 0 (t - s) N j) ω x)) := by
  set Z : ℕ → EuclideanSpace ℝ (Fin d) := fun k => flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) N k) ω x with hZ
  have hstep : ∀ k, Z (k + 1) - Z k = Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1))) •
      (revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω (Z k) -
        revNoise W t (kunitaGrid 0 (t - s) N k) ω (Z k)) := fun k => by
    simp only [hZ, flowEuler_kunitaPartition_succ, Function.comp_apply, flowStep, add_sub_cancel_left]
  have e : compEulerBack W g s t N ω x = Z N := by
    rw [compEulerBack_eq_flowEuler W g hst N hN]
    rfl
  have h0 : Z 0 = x := by simp [hZ, flowEuler_kunitaPartition_zero]
  rw [e, ← h0, ← sum_range_sub Z N]
  exact sum_congr rfl fun k _ => hstep k

/-- **The sums along `Y` and along the backward Euler positions.** The difference is a martingale
transform of the position errors, of second moment at most `A ε²` if all position errors are at most
`ε` in `L²`. -/
theorem compFlow_exists_back_sum_sub_euler_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {ε : ℝ}, 0 ≤ ε →
      (∀ j ≤ 2 ^ n, eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) (2 ^ n) j) ω x -
          compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x) 2 P ≤ ENNReal.ofReal ε) →
      MemLp (fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
          (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω -
            (compEulerBack W g s t (2 ^ n) ω x - x)) 2 P ∧
        ∫ ω, ‖fieldStochSum 1 (fun u => Real.sqrt (g u)) W (fun u ω => compInvFlow φ u t ω x) s t
          (2 ^ n) ω - (compEulerBack W g s t (2 ^ n) ω x - x)‖ ^ 2 ∂P ≤ A * ε ^ 2 := by
  have h := hW.isFlowDriver_rev hd hQ t
  obtain ⟨A₀, hA₀, hA⟩ := h.exists_integral_norm_sum_increment_sub_sq_le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  refine ⟨A₀ * B ^ 2 * ((t - s : ℝ≥0) : ℝ), by positivity, fun {n ε} hε0 hY => ?_⟩
  set N : ℕ := 2 ^ n with hN
  have hN0 : 0 < N := by positivity
  set τ : ℕ → ℝ≥0 := kunitaGrid 0 (t - s) N with hτdef
  have hτ : ∀ k < N, 0 ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t := fun k hk =>
    ⟨zero_le, kunitaGrid_mono k.le_succ,
      (kunitaGrid_le zero_le (Nat.succ_le_of_lt hk)).trans tsub_le_self⟩
  have hτt : ∀ k ≤ N, t - τ k ≤ t := fun _ _ => tsub_le_self
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) N k) ω x with hZ
  set Z' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => compInvFlow φ (t - τ k) t ω x with hZ'
  have hZm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (Z k) := fun k hk =>
    (h.measurable_flowEuler_band (b := fun _ v => Real.sqrt (g (t - v)))
      ((hτ k hk).2.1.trans (hτ k hk).2.2) (fun u hu => mem_Icc_of_mem_kunitaPartition hu)).comp
      (measurable_id.prodMk measurable_const)
  have hZ'm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (Z' k) := fun k _ =>
    (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1
  have hmemY : ∀ k < N, MemLp (Z' k) 2 P := fun k _ =>
    (tendsto_compEulerBack hd hQ hW hg hφ (tsub_le_self : t - τ k ≤ t) x).1.1
  have hZZ : ∀ k < N, eLpNorm (fun ω => Z' k ω - Z k ω) 2 P ≤ ENNReal.ofReal ε := fun k hk =>
    (eLpNorm_sub_comm _ _ _ _).trans_le (hY k hk.le)
  have hmem : ∀ k < N, MemLp (fun ω => Z' k ω - Z k ω) 2 P := fun k hk =>
    (hZZ k hk).trans_lt ENNReal.ofReal_lt_top
  have hint : ∀ k < N, Integrable (fun ω => ‖Z' k ω - Z k ω‖ ^ 2) P := fun k hk =>
    (memLp_two_iff_integrable_sq_norm ((hmemY k hk).aestronglyMeasurable.sub
      (((hZm k hk).mono (h.le _) le_rfl).aestronglyMeasurable))).1 (hmem k hk)
  obtain ⟨hMem, hbound⟩ := hA hτ (fun k _ => Real.sqrt (g (t - τ (k + 1)))) (fun _ => B) Z' Z
    (fun k _ => measurable_const) (fun k hk ω => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        hB (t - τ (k + 1)) ⟨zero_le, tsub_le_self⟩) hZ'm hZm hint
  have hD : (fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W (fun u ω => compInvFlow φ u t ω x)
      s t N ω - (compEulerBack W g s t N ω x - x)) = fun ω => ∑ k ∈ range N,
        Real.sqrt (g (t - τ (k + 1))) • ((revNoise W t (τ (k + 1)) ω (Z' k ω) -
          revNoise W t (τ k) ω (Z' k ω)) - (revNoise W t (τ (k + 1)) ω (Z k ω) -
            revNoise W t (τ k) ω (Z k ω))) := funext fun ω => by
    rw [fieldStochSum_eq_rev hst hN0, show (1 : ℝ) - 1 = 0 by norm_num, fieldStochSum_zero,
      compEulerBack_sub_eq_sum hst hN0, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show kunitaGrid 0 (t - s) N k + (t - s) / N = kunitaGrid 0 (t - s) N (k + 1) by
      rw [kunitaBack_grid_succ, tsub_zero], ← smul_sub]
    rfl
  have hD' := congrFun hD
  simp only [hD']
  refine ⟨hMem, hbound.trans ?_⟩
  have hk2 : ∀ k < N, ∫ ω, ‖Z' k ω - Z k ω‖ ^ 2 ∂P ≤ ε ^ 2 := fun k hk =>
    (integral_norm_sq_le_iff (hmem k hk) hε0).2 (hZZ k hk)
  have hδ : ∀ k, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) / N := fun k => by
    rw [hτdef, kunitaPartition_grid_succ_sub, tsub_zero, NNReal.coe_div, NNReal.coe_natCast]
  have hNr : (N : ℝ) ≠ 0 := by positivity
  calc A₀ * ∑ k ∈ range N, B ^ 2 * (((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ∫ ω, ‖Z' k ω - Z k ω‖ ^ 2 ∂P)
      ≤ A₀ * ∑ k ∈ range N, B ^ 2 * (((t - s : ℝ≥0) : ℝ) / N * ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hA₀
        rw [hδ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk2 k (mem_range.1 hk))
          (by positivity)) (by positivity)
    _ = A₀ * B ^ 2 * ((t - s : ℝ≥0) : ℝ) * ε ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-- **Clause 1 of Proposition 3.3(ii), `θ = 1`.** The backward Itô sums along `Y` converge to
`Y_{s,t}(x) - x`. -/
theorem compFlow_tendstoInMeasure_back_fieldStochSum (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInMeasure P (fun n ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω) atTop
      (fun ω => compInvFlow φ s t ω x - x) := by
  obtain ⟨A, hA0, hA⟩ := compFlow_exists_back_sum_sub_euler_le hd hQ hW hg hφ hst x
  obtain ⟨-, hY⟩ := (tendsto_compEulerBack hd hQ hW hg hφ hst x).1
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
  obtain ⟨n₁, hn₁⟩ := compFlow_tendsto_back_position_uniform hd hQ hW hg hφ hst x hε
  have hE := (hY.eventually_lt_const (ENNReal.ofReal_pos.2 hq))
  filter_upwards [eventually_ge_atTop n₁, hE] with n hn hnE
  obtain ⟨hMem, hbd⟩ := hA hε.le fun j hj => by
    have := hn₁ n hn j hj
    rwa [← kunitaBack_sub_grid hst (by positivity) hj] at this
  have hDq : eLpNorm (fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω -
        (compEulerBack W g s t (2 ^ n) ω x - x)) 2 P ≤ ENNReal.ofReal q := by
    refine (integral_norm_sq_le_iff hMem hq.le).1 (hbd.trans ?_)
    have : a * (q / (a + 1)) ≤ q := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg A]
    calc A * (q / (a + 1)) ^ 2 = (a * (q / (a + 1))) ^ 2 := by
          rw [mul_pow, hadef, Real.sq_sqrt hA0]
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  have e1 : (fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
        (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω - (compInvFlow φ s t ω x - x)) =
      (fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W (fun u ω => compInvFlow φ u t ω x)
        s t (2 ^ n) ω - (compEulerBack W g s t (2 ^ n) ω x - x)) +
        fun ω => compEulerBack W g s t (2 ^ n) ω x - compInvFlow φ s t ω x := funext fun ω => by
    simp only [Pi.add_apply]
    abel
  have hfin := eLpNorm_add_le (p := 2) (μ := P) one_le_two
    (f := fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W (fun u ω => compInvFlow φ u t ω x)
      s t (2 ^ n) ω - (compEulerBack W g s t (2 ^ n) ω x - x))
    (g := fun ω => compEulerBack W g s t (2 ^ n) ω x - compInvFlow φ s t ω x)
  rw [← e1] at hfin
  refine hfin.trans ?_
  refine ((add_le_add hDq hnE.le).trans_eq ?_).trans her.le
  rw [← ENNReal.ofReal_add hq.le hq.le, hqdef, ← two_mul, mul_div_cancel₀ _ two_ne_zero,
    ENNReal.ofReal_coe_nnreal]

end MatrixChaos
