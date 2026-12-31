module

public import MatrixChaos.Composition.Kunita.Back.Jac.Fderiv
public import MatrixChaos.Composition.Kunita.Back.Jac.Rev
public import MatrixChaos.Composition.Kunita.Back.Jac.Euler
public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Frozen.measurable_compSigma_compE
import MatrixChaos.Composition.NvJacobian.Entry

/-! # The Jacobian sums along `Y` and along the backward Euler scheme

The entry `(i, j)` of `fieldStochSumMul 1` along `(E_{u,t}(x), Y_{u,t}(x))` differs from the entry of
`E^N - 1`, with `E^N` the transposed Jacobian of the backward Euler composition, by the sum of two
martingale transforms (`IsFlowDriver.exists_integral_norm_sum_fderiv_sq_le` and
`exists_integral_norm_sum_fderiv_sub_sq_le`): one with weights `E_{u,t} - E^k` and one with the
position errors `Y_{u,t}(x) - Z_k`. Its second moment is at most `A (ε + ρ)` if the row errors are at
most `ε` in `L²` and the weighted position errors at most `ρ` (`sections/01-statements.tex:243-245`,
second clause of Proposition 3.3(ii); `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The `θ = 1` Jacobian sum along `Y` against the Euler Jacobian.** -/
theorem compFlow_exists_back_jac_sum_sub_euler_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {ε ρ : ℝ}, 0 ≤ ε → 0 ≤ ρ →
      (∀ k < 2 ^ n, MemLp (fun ω => (WithLp.toLp 2
          (compE φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x i) : EuclideanSpace ℝ (Fin d)) -
        fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
          (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x (EuclideanSpace.single i 1)) 2 P) →
      (∀ k < 2 ^ n, ∫ ω, ‖(WithLp.toLp 2
          (compE φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x i) : EuclideanSpace ℝ (Fin d)) -
        fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
          (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x (EuclideanSpace.single i 1)‖ ^ 2 ∂P ≤ ε) →
      (∀ k < 2 ^ n, Integrable (fun ω => ‖fderiv ℝ (flowEuler (revNoise W t)
          (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x
            (EuclideanSpace.single i 1)‖ ^ 2 *
        ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x -
          flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
            (kunitaPartition 0 (t - s) (2 ^ n) k) ω x‖ ^ 2) P) →
      (∀ k < 2 ^ n, ∫ ω, ‖fderiv ℝ (flowEuler (revNoise W t)
          (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x
            (EuclideanSpace.single i 1)‖ ^ 2 *
        ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x -
          flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
            (kunitaPartition 0 (t - s) (2 ^ n) k) ω x‖ ^ 2 ∂P ≤ ρ) →
      MemLp (fun ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j -
        ((jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j)) 2 P ∧
      ∫ ω, |fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j -
        ((jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j)| ^ 2 ∂P ≤ A * (ε + ρ) := by
  have hV := hW.isFlowDriver_rev hd hQ t
  have hWd : ∀ u ω, Differentiable ℝ (W u ω) := fun u ω => (hW.smooth u ω).differentiable (by simp)
  have hVd : ∀ u ω, Differentiable ℝ (revNoise W t u ω) := fun u ω =>
    ((hW.smooth t ω).sub (hW.smooth (t - u) ω)).differentiable (by simp)
  obtain ⟨A₁, hA₁0, hA₁⟩ := hV.exists_integral_norm_sum_fderiv_sq_le
  obtain ⟨A₂, hA₂0, hA₂⟩ := hV.exists_integral_norm_sum_fderiv_sub_sq_le
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  refine ⟨2 * max A₁ A₂ * B ^ 2 * ((t - s : ℝ≥0) : ℝ), by positivity,
    fun {n ε ρ} hε hρ hMem hε' hint hρ' => ?_⟩
  set N : ℕ := 2 ^ n with hN
  have hN0 : 0 < N := by positivity
  set τ : ℕ → ℝ≥0 := kunitaGrid 0 (t - s) N with hτdef
  have hτ : ∀ k < N, 0 ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t := fun k hk =>
    ⟨zero_le, kunitaGrid_mono k.le_succ,
      (kunitaGrid_le zero_le (Nat.succ_le_of_lt hk)).trans tsub_le_self⟩
  set c : ℕ → ℝ := fun k => Real.sqrt (g (t - τ (k + 1))) with hcdef
  have hc : ∀ k, |c k| ≤ B := fun k => by
    simpa [hcdef, Real.norm_eq_abs] using hB (t - τ (k + 1)) ⟨zero_le, tsub_le_self⟩
  set Zp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) N k) ω x with hZp
  set Yp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => compInvFlow φ (t - τ k) t ω x with hYp
  set U : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => fderiv ℝ (flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) N k) ω) x
      (EuclideanSpace.single i 1) with hU
  set U' : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω =>
    (WithLp.toLp 2 (compE φ (t - τ k) t ω x i) : EuclideanSpace ℝ (Fin d)) with hU'
  set Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun k ω z =>
    revNoise W t (τ (k + 1)) ω z - revNoise W t (τ k) ω z with hΔ
  have hP : ∀ k, kunitaPartition 0 (t - s) N k = (List.range (k + 1)).map τ := fun k => rfl
  have hD : ∀ ω, fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t N ω i j -
        ((jacobian (fun y => (compEulerBack W g s t N ω y : Fin d → ℝ)) x)ᵀ i j -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      (∑ k ∈ range N, fderiv ℝ (Δ k ω) (Yp k ω) (c k • (U' k ω - U k ω)) +
        ∑ k ∈ range N, (fderiv ℝ (Δ k ω) (Yp k ω) - fderiv ℝ (Δ k ω) (Zp k ω)) (c k • U k ω)) j := by
    intro ω
    have hEN : (jacobian (fun y => (compEulerBack W g s t N ω y : Fin d → ℝ)) x)ᵀ i j =
        (fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
          ((List.range (N + 1)).map τ) ω) x (EuclideanSpace.single i 1)) j := by
      rw [compEulerBack_eq_flowEuler W g hst N hN0, nvJac_apply_fderiv]
      rfl
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) i j = (EuclideanSpace.single i (1 : ℝ)) j := by
      simp [Matrix.one_apply, eq_comm]
    have hE := fderiv_flowEuler_map_range_sub_eq_sum (b := fun _ v => Real.sqrt (g (t - v))) hVd τ ω x
      (EuclideanSpace.single i 1) N
    rw [fieldStochSumMul_one_apply_rev hst hN0 _ _ W hWd _ ω i j, hEN, h1, ← PiLp.sub_apply, hE]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_sub, map_smul, _root_.sub_apply, smul_eq_mul, PiLp.smul_apply,
      hcdef, hU', hU, hZp, hYp, hΔ, hP, ← hτdef, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    ring
  have hZm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (Zp k) := fun k hk =>
    hV.measurable_flowEuler_steps (b := fun _ v => Real.sqrt (g (t - v))) hτ x k hk.le
  have hUm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (U k) := fun k hk =>
    hV.measurable_fderiv_flowEuler_steps (b := fun _ v => Real.sqrt (g (t - v))) hτ x
      (EuclideanSpace.single i 1) k hk.le
  have hYm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (Yp k) := fun k _ =>
    (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1
  have hU'm : ∀ k < N, Measurable[compSigma P W (t - τ k) t] (U' k) := fun k _ =>
    (show Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
      (WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin d)) from
        (PiLp.continuous_toLp 2 _).comp (continuous_apply i)).measurable.comp
      (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).2
  have hδ : ∀ k, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) / N := fun k => by
    rw [hτdef, kunitaPartition_grid_succ_sub, tsub_zero, NNReal.coe_div, NNReal.coe_natCast]
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hsumδ : ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) := by
    simp only [hδ, sum_const, card_range, nsmul_eq_mul]
    field_simp
  obtain ⟨hT1, hb1⟩ := hA₁ hτ Yp (fun k ω => c k • (U' k ω - U k ω)) hYm
    (fun k hk => ((hU'm k hk).sub (hUm k hk)).const_smul (c k))
    (fun k hk => (hMem k hk).const_smul (c k))
  have hint₂ : ∀ k < N, Integrable (fun ω => ‖c k • U k ω‖ ^ 2 * ‖Yp k ω - Zp k ω‖ ^ 2) P :=
    fun k hk => by
    simp only [norm_smul, mul_pow, mul_assoc]
    exact (hint k hk).const_mul _
  obtain ⟨hT2, hb2⟩ := hA₂ hτ Yp Zp (fun k ω => c k • U k ω) hYm hZm
    (fun k hk => (hUm k hk).const_smul (c k)) hint₂
  have hcB : ∀ k, c k ^ 2 ≤ B ^ 2 := fun k => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (c k)) (hc k) 2
  have hk1 : ∀ k < N, ∫ ω, ‖c k • (U' k ω - U k ω)‖ ^ 2 ∂P ≤ B ^ 2 * ε := fun k hk => by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul]
    exact mul_le_mul (hcB k) (hε' k hk) (integral_nonneg fun ω => by positivity) (by positivity)
  have hk2 : ∀ k < N, ∫ ω, ‖c k • U k ω‖ ^ 2 * ‖Yp k ω - Zp k ω‖ ^ 2 ∂P ≤ B ^ 2 * ρ :=
    fun k hk => by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
    rw [integral_const_mul]
    exact mul_le_mul (hcB k) (hρ' k hk) (integral_nonneg fun ω => by positivity) (by positivity)
  have hsum : ∀ (m : ℝ) (f : ℕ → ℝ), (∀ k < N, f k ≤ m) →
      ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * f k ≤ ((t - s : ℝ≥0) : ℝ) * m := fun m f hf => by
    calc _ ≤ ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * m :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hf k (mem_range.1 hk))
            (NNReal.coe_nonneg _)
      _ = _ := by rw [← sum_mul, hsumδ]
  have e1 := hb1.trans (mul_le_mul_of_nonneg_left (hsum _ _ hk1) hA₁0)
  have e2 := hb2.trans (mul_le_mul_of_nonneg_left (hsum _ _ hk2) hA₂0)
  simp only [hD]
  set T1 : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ k ∈ range N,
    fderiv ℝ (Δ k ω) (Yp k ω) (c k • (U' k ω - U k ω)) with hT1def
  set T2 : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ k ∈ range N,
    (fderiv ℝ (Δ k ω) (Yp k ω) - fderiv ℝ (Δ k ω) (Zp k ω)) (c k • U k ω) with hT2def
  have hD2 : MemLp (fun ω => (T1 ω + T2 ω) j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hT1.add hT2)
  refine ⟨hD2, ?_⟩
  have i1 := (memLp_two_iff_integrable_sq_norm hT1.aestronglyMeasurable).1 hT1
  have i2 := (memLp_two_iff_integrable_sq_norm hT2.aestronglyMeasurable).1 hT2
  have i3 : Integrable (fun ω => |(T1 ω + T2 ω) j| ^ 2) P := by
    simpa only [sq_abs] using hD2.integrable_sq
  have hpt : ∀ ω, |(T1 ω + T2 ω) j| ^ 2 ≤ 2 * ‖T1 ω‖ ^ 2 + 2 * ‖T2 ω‖ ^ 2 := fun ω => by
    have a := norm_add_le (T1 ω) (T2 ω)
    have b : |(T1 ω + T2 ω) j| ≤ ‖T1 ω + T2 ω‖ := by
      simpa using PiLp.norm_apply_le (T1 ω + T2 ω) j
    calc |(T1 ω + T2 ω) j| ^ 2 ≤ (‖T1 ω‖ + ‖T2 ω‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (b.trans a) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖T1 ω‖ - ‖T2 ω‖)]
  calc ∫ ω, |(T1 ω + T2 ω) j| ^ 2 ∂P ≤ ∫ ω, (2 * ‖T1 ω‖ ^ 2 + 2 * ‖T2 ω‖ ^ 2) ∂P :=
        integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) hpt
    _ = 2 * ∫ ω, ‖T1 ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖T2 ω‖ ^ 2 ∂P := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (A₁ * (((t - s : ℝ≥0) : ℝ) * (B ^ 2 * ε))) +
          2 * (A₂ * (((t - s : ℝ≥0) : ℝ) * (B ^ 2 * ρ))) := by gcongr
    _ ≤ _ := by
        have h1 := le_max_left A₁ A₂
        have h2 := le_max_right A₁ A₂
        have hts : (0 : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        have : 0 ≤ B ^ 2 * ((t - s : ℝ≥0) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg this hε),
          mul_le_mul_of_nonneg_right h2 (mul_nonneg this hρ)]
