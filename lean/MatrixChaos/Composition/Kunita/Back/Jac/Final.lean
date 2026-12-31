module

public import MatrixChaos.Composition.Kunita.Back.Position
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Jacobian.Cauchy
import MatrixChaos.Composition.Jacobian.Difference
import MatrixChaos.Composition.Kunita.Back.Jac.Sum
import MatrixChaos.Composition.Moments.Jacobian
import MatrixChaos.Composition.Kunita.Sum.Cauchy
import MatrixChaos.Composition.NvJacobian.Entry
import MatrixChaos.Frozen.measurable_compSigma_compE
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The backward Jacobian sums along `Y` converge, `θ = 1`

Entry `(i, j)` of the sum `fieldStochSumMul 1` along `(E_{u,t}(x), Y_{u,t}(x))` differs from the
entry of `E^N - 1` by a term of second moment `≤ A (ε + ρ)`
(`compFlow_exists_back_jac_sum_sub_euler_le`), where `ε` bounds the row errors
`E_{u,t}(x) - D Z^k` (uniform Cauchy estimate for the Euler Jacobians, `flowDriver_jacobian_cauchy_uniform`,
and `tendsto_compEulerBack`) and `ρ` the weighted position errors (Hölder with the `L⁴` moments of
the Euler Jacobians and the `L⁴` rate `compFlow_exists_back_position_error_le`); `E^N → E_{s,t}(x)`
in `L²` (`sections/01-statements.tex:243-245`, second clause of Proposition 3.3(ii)).
-/

public section

open MeasureTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
private theorem back_jac_eLpNorm_le_sum (f : Ω → EuclideanSpace ℝ (Fin d)) (hf : AEStronglyMeasurable f P)
    (hj : ∀ j, AEStronglyMeasurable (fun ω => f ω j) P) :
    eLpNorm f 2 P ≤ ∑ j, eLpNorm (fun ω => f ω j) 2 P := by
  have hpt (ω : Ω) : ‖f ω‖ ≤ ‖(∑ j, fun ω => ‖f ω j‖) ω‖ := by
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (f ω)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp [norm_smul]
  refine (eLpNorm_mono hf hpt).trans ((eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun j _ => (eLpNorm_norm _ (hj j)).le))

/-- **The row of `E_{u,t}(x)` against the Euler Jacobian row, uniformly in `u`.** -/
theorem compFlow_exists_back_jac_row_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) {e : ℝ} (he : 0 < e) :
    ∃ δ > (0 : ℝ), ∀ u ≤ t, ∀ π : List ℝ≥0, IsFlowPartition 0 (t - u) π → (mesh π : ℝ) ≤ δ →
      eLpNorm (fun ω => (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) -
        fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) π ω) x
          (EuclideanSpace.single i 1)) 2 P ≤ ENNReal.ofReal e := by
  have hV := hW.isFlowDriver_rev hd hQ t
  have hκ : Continuous fun v : ℝ≥0 => Real.sqrt (g (t - v)) :=
    Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
      ∃ τ ∈ Set.Icc a a', (fun (_ : ℝ≥0) (v : ℝ≥0) => Real.sqrt (g (t - v))) a a' =
        Real.sqrt (g (t - τ)) := ⟨a', ⟨haa', le_rfl⟩, rfl⟩
  obtain ⟨δ, hδ, H⟩ := flowDriver_jacobian_cauchy_uniform hV hκ hb (q := 2) le_rfl he
  refine ⟨δ, hδ, fun u hu π hπ hπδ => ?_⟩
  have hpow : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hρ (m : ℕ) : IsFlowPartition 0 (t - u) (gridOn 0 (t - u) (2 ^ m)) :=
    isFlowPartition_gridOn zero_le (by positivity)
  have hJ (ν : List ℝ≥0) : Measurable fun ω => fderiv ℝ (flowEuler (revNoise W t)
      (fun _ v => Real.sqrt (g (t - v))) ν ω) x (EuclideanSpace.single i 1) :=
    ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.measurable.comp
      ((hV.measurable_fderiv_flowEuler (b := fun _ v => Real.sqrt (g (t - v))) ν).comp
        (measurable_id.prodMk measurable_const)))
  have hE : Measurable fun ω => (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d)) :=
    ((show Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
      (WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin d)) from
        (PiLp.continuous_toLp 2 _).comp (continuous_apply i)).measurable.comp
      ((measurable_compSigma_compE hd hQ hW hg hφ hu x).2.mono (by simpa only [tsub_tsub_cancel_of_le hu] using hV.le (t - u)) le_rfl))
  have hlim (j : Fin d) : Tendsto (fun m : ℕ => eLpNorm (fun ω =>
      (fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (gridOn 0 (t - u) (2 ^ m)) ω) x (EuclideanSpace.single i 1) -
          (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))) j) 2 P) atTop (𝓝 0) := by
    refine ((tendsto_compEulerBack hd hQ hW hg hφ hu x).2.2 i j).congr fun m => ?_
    simp only [compEulerBack_eq_flowEuler W g hu _ (pow_pos two_pos m), nvJac_apply_fderiv,
      PiLp.sub_apply]
  have hsum : Tendsto (fun m : ℕ => ∑ j, eLpNorm (fun ω =>
      (fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (gridOn 0 (t - u) (2 ^ m)) ω) x (EuclideanSpace.single i 1) -
          (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))) j) 2 P) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun j _ => hlim j
  have hmesh := tendsto_mesh_gridOn hpow 0 (t - u)
  have hsum' := hsum.add_const (ENNReal.ofReal e)
  rw [zero_add] at hsum'
  refine ge_of_tendsto hsum' ((hmesh.eventually_le_const hδ).mono fun m hm => ?_)
  set ρ := gridOn 0 (t - u) (2 ^ m)
  have hCa := H 0 (t - u) le_rfl zero_le tsub_le_self π ρ hπ (hρ m) hπδ hm x
  have h1 : eLpNorm (fun ω => fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
      ρ ω) x (EuclideanSpace.single i 1) - fderiv ℝ (flowEuler (revNoise W t)
        (fun _ v => Real.sqrt (g (t - v))) π ω) x (EuclideanSpace.single i 1)) 2 P ≤
      ENNReal.ofReal e := by
    refine (eLpNorm_sub_comm _ _ _ _).trans_le ((eLpNorm_mono ?_ fun ω => ?_).trans hCa)
    · exact ((hJ π).sub (hJ ρ)).aestronglyMeasurable
    · simpa using ContinuousLinearMap.le_opNorm
        (fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) π ω) x -
          fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) ρ ω) x)
        (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have h2 := back_jac_eLpNorm_le_sum (P := P) (fun ω => fderiv ℝ (flowEuler (revNoise W t)
      (fun _ v => Real.sqrt (g (t - v))) ρ ω) x (EuclideanSpace.single i 1) -
        (WithLp.toLp 2 (compE φ u t ω x i) : EuclideanSpace ℝ (Fin d))) ((hJ ρ).sub hE).aestronglyMeasurable
    fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      ((hJ ρ).sub hE)).aestronglyMeasurable
  have tri (a b c : Ω → EuclideanSpace ℝ (Fin d)) : eLpNorm (fun ω => a ω - c ω) 2 P ≤
      eLpNorm (fun ω => b ω - a ω) 2 P + eLpNorm (fun ω => b ω - c ω) 2 P := by
    have : (fun ω => a ω - c ω) = (fun ω => b ω - c ω) - (fun ω => b ω - a ω) := by
      funext ω; simp
    rw [this]
    exact (eLpNorm_sub_le one_le_two).trans_eq (add_comm _ _)
  exact (tri _ _ _).trans (add_le_add h2 h1)

omit [IsProbabilityMeasure P] in
private theorem back_jac_eLpNorm_four_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f 4 P) {C : ℝ} (h : ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ C) :
    eLpNorm f 4 P ≤ ENNReal.ofReal (C ^ ((4 : ℝ)⁻¹)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
    (by norm_num))

/-- **The weighted position errors.** -/
theorem compFlow_exists_back_jac_weight_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k < 2 ^ n,
      Integrable (fun ω => ‖fderiv ℝ (flowEuler (revNoise W t)
          (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x
            (EuclideanSpace.single i 1)‖ ^ 2 *
        ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x -
          flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
            (kunitaPartition 0 (t - s) (2 ^ n) k) ω x‖ ^ 2) P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler (revNoise W t)
          (fun _ v => Real.sqrt (g (t - v))) (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x
            (EuclideanSpace.single i 1)‖ ^ 2 *
        ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x -
          flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
            (kunitaPartition 0 (t - s) (2 ^ n) k) ω x‖ ^ 2 ∂P ≤ r ^ 2 := by
  have hV := hW.isFlowDriver_rev hd hQ t
  have hκ : Continuous fun v : ℝ≥0 => Real.sqrt (g (t - v)) :=
    Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
      ∃ τ ∈ Set.Icc a a', (fun (_ : ℝ≥0) (v : ℝ≥0) => Real.sqrt (g (t - v))) a a' =
        Real.sqrt (g (t - τ)) := ⟨a', ⟨haa', le_rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  obtain ⟨C, hC⟩ := hV.exists_moment_fderiv_flowEuler_le B (q := 4) (by norm_num)
  set M : ℝ := (max C 0) ^ ((4 : ℝ)⁻¹) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨n₀, hn₀⟩ := compFlow_tendsto_back_position_uniform_lp hd hQ hW hg hφ hst
    (q := 4) (by norm_num) x (show 0 < r / (M + 1) by positivity)
  refine ⟨n₀, fun n hn k hk => ?_⟩
  set N : ℕ := 2 ^ n with hN
  have hN0 : 0 < N := by positivity
  set τ : ℕ → ℝ≥0 := kunitaGrid 0 (t - s) N with hτdef
  have hτ : ∀ k < N, 0 ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t := fun k hk =>
    ⟨zero_le, kunitaGrid_mono k.le_succ,
      (kunitaGrid_le zero_le (Nat.succ_le_of_lt hk)).trans tsub_le_self⟩
  have hτk : τ k ≤ t := (hτ k hk).2.1.trans (hτ k hk).2.2
  set π := kunitaPartition 0 (t - s) N k with hπ
  have hπ' : IsFlowPartition 0 (τ k) π := isFlowPartition_kunitaPartition
  set Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω => flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) π ω x with hZ
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω => compInvFlow φ (t - τ k) t ω x with hY
  set U : Ω → EuclideanSpace ℝ (Fin d) := fun ω => fderiv ℝ (flowEuler (revNoise W t)
    (fun _ v => Real.sqrt (g (t - v))) π ω) x (EuclideanSpace.single i 1) with hU
  have hZm : AEStronglyMeasurable Z P :=
    ((hV.measurable_flowEuler_steps (b := fun _ v => Real.sqrt (g (t - v))) hτ x k hk.le).mono
      (hV.le _) le_rfl).aestronglyMeasurable
  have hYm : AEStronglyMeasurable Y P :=
    ((measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1.mono (hV.le _) le_rfl).aestronglyMeasurable
  have hUm : AEStronglyMeasurable U P :=
    ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.measurable.comp
      ((hV.measurable_fderiv_flowEuler (b := fun _ v => Real.sqrt (g (t - v))) π).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hJ : MemLp (fun ω => fderiv ℝ (flowEuler (revNoise W t)
      (fun _ v => Real.sqrt (g (t - v))) π ω) x) 4 P := by
    simpa using hV.memLp_fderiv_flowEuler hκ hb (s := 0) (t := τ k) le_rfl hτk hπ' (q := 4)
      (by norm_num) x
  obtain ⟨-, hJC⟩ := hC (fun _ v => Real.sqrt (g (t - v))) (fun a a' _ _ ha' => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        hB (t - a') ⟨zero_le, tsub_le_self⟩) π hπ'.2.2
    (fun u hu => ⟨(mem_Icc_of_mem_kunitaPartition hu).1,
      (mem_Icc_of_mem_kunitaPartition hu).2.trans hτk⟩) x
  have hUe : eLpNorm (fun ω => ‖U ω‖) 4 P ≤ ENNReal.ofReal M :=
    calc _ = eLpNorm U 4 P := eLpNorm_norm _ hUm
      _ ≤ eLpNorm (fun ω => fderiv ℝ (flowEuler (revNoise W t)
          (fun _ v => Real.sqrt (g (t - v))) π ω) x) 4 P := eLpNorm_mono hUm fun ω => by
        simpa [hU] using ContinuousLinearMap.le_opNorm _ (EuclideanSpace.single (𝕜 := ℝ) i 1)
      _ ≤ _ := back_jac_eLpNorm_four_le hJ (hJC.trans (le_max_left _ _))
  have hZY : eLpNorm (fun ω => Y ω - Z ω) 4 P ≤ ENNReal.ofReal (r / (M + 1)) := by
    have := hn₀ n hn k hk.le
    rw [← kunitaBack_sub_grid hst hN0 hk.le] at this
    exact (eLpNorm_sub_comm _ _ _ _).trans_le this
  have hD : AEStronglyMeasurable (fun ω => ‖Y ω - Z ω‖) P := (hYm.sub hZm).norm
  have hprod : eLpNorm (fun ω => ‖U ω‖ * ‖Y ω - Z ω‖) 2 P ≤ ENNReal.ofReal r := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
    calc _ ≤ eLpNorm (fun ω => ‖U ω‖) 4 P * eLpNorm (fun ω => ‖Y ω - Z ω‖) 4 P :=
          eLpNorm_smul_le_mul_eLpNorm hUm.norm hD
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (r / (M + 1)) := by
          gcongr
          exact (eLpNorm_norm _ (hYm.sub hZm)).trans_le hZY
      _ = ENNReal.ofReal (M * (r / (M + 1))) := (ENNReal.ofReal_mul hM0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith)
  have hfm : MemLp (fun ω => ‖U ω‖ * ‖Y ω - Z ω‖) 2 P :=
    hprod.trans_lt ENNReal.ofReal_lt_top
  have hfeq : (fun ω => ‖‖U ω‖ * ‖Y ω - Z ω‖‖ ^ 2) = fun ω => ‖U ω‖ ^ 2 * ‖Y ω - Z ω‖ ^ 2 := by
    funext ω; simp [mul_pow]
  exact ⟨hfeq ▸ (memLp_two_iff_integrable_sq_norm (hUm.norm.mul hD)).1 hfm,
    hfeq ▸ (integral_norm_sq_le_iff hfm hr.le).2 hprod⟩

/-- **Clause 2 of Proposition 3.3(ii), `θ = 1`.** The backward Jacobian sums along `(E, Y)` converge to
`E_{s,t}(x) - 1` entrywise (`sections/01-statements.tex:243-245`). -/
theorem compFlow_tendstoInMeasure_back_jac_fieldStochSum (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g)
    (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    TendstoInMeasure P (fun n ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u))
      (fun u ω => compE φ u t ω x) (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j) atTop
      (fun ω => (compE φ s t ω x - 1) i j) := by
  obtain ⟨A, hA0, hA⟩ := compFlow_exists_back_jac_sum_sub_euler_le hd hQ hW hg hφ hst x i j
  have hlimE := (tendsto_compEulerBack hd hQ hW hg hφ hst x).2.2 i j
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  obtain ⟨e, he, her⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hq : 0 < (e : ℝ) / 2 := by
    have : (0 : ℝ) < e := by exact_mod_cast he
    positivity
  set q : ℝ := (e : ℝ) / 2 with hqdef
  set a : ℝ := Real.sqrt (2 * A) with hadef
  have hρ0 : 0 < q / (a + 1) := by positivity
  set ρ0 : ℝ := q / (a + 1) with hρ0def
  obtain ⟨δ, hδ, hrow⟩ := compFlow_exists_back_jac_row_le hd hQ hW hg hφ t x i hρ0
  obtain ⟨n₁, hn₁⟩ := compFlow_exists_back_jac_weight_le hd hQ hW hg hφ hst x i hρ0
  have hpow : Tendsto (fun n : ℕ => (2 ^ n : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hδ0 : Tendsto (fun n : ℕ => ((t - s : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hpow
  filter_upwards [eventually_ge_atTop n₁, hδ0.eventually_le_const hδ,
    hlimE.eventually_lt_const (ENNReal.ofReal_pos.2 hq)] with n hn hnδ hnE
  have hN0 : 0 < 2 ^ n := by positivity
  have hrow' : ∀ k < 2 ^ n, eLpNorm (fun ω => (WithLp.toLp 2
      (compE φ (t - kunitaGrid 0 (t - s) (2 ^ n) k) t ω x i) : EuclideanSpace ℝ (Fin d)) -
        fderiv ℝ (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
          (kunitaPartition 0 (t - s) (2 ^ n) k) ω) x (EuclideanSpace.single i 1)) 2 P ≤
      ENNReal.ofReal ρ0 := fun k hk => by
    have hτk : kunitaGrid 0 (t - s) (2 ^ n) k ≤ t := (kunitaGrid_le zero_le hk.le).trans tsub_le_self
    refine hrow _ tsub_le_self _ (by rw [tsub_tsub_cancel_of_le hτk]; exact isFlowPartition_kunitaPartition)
      ?_
    have := mesh_kunitaPartition_le (a := 0) (b := t - s) (N := 2 ^ n) (j := k)
    exact (show ((mesh (kunitaPartition 0 (t - s) (2 ^ n) k) : ℝ≥0) : ℝ) ≤ _ by
      exact_mod_cast this.trans_eq (by norm_cast; simp)).trans hnδ
  have hmem := fun k hk => (hrow' k hk).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hMem, hbd⟩ := hA (sq_nonneg ρ0) (sq_nonneg ρ0) hmem
    (fun k hk => (integral_norm_sq_le_iff (hmem k hk) hρ0.le).2 (hrow' k hk))
    (fun k hk => (hn₁ n hn k hk).1) (fun k hk => (hn₁ n hn k hk).2)
  have hDq : eLpNorm (fun ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u))
      (fun u ω => compE φ u t ω x) (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j -
        ((jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j)) 2 P ≤ ENNReal.ofReal q := by
    refine (integral_norm_sq_le_iff hMem hq.le).1 ?_
    simp only [Real.norm_eq_abs]
    refine hbd.trans ?_
    have : a * ρ0 ≤ q := by
      rw [hρ0def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (2 * A)]
    calc A * (ρ0 ^ 2 + ρ0 ^ 2) = (a * ρ0) ^ 2 := by
          rw [mul_pow, hadef, Real.sq_sqrt (by positivity)]; ring
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  have e1 : (fun ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
        (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
        (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j - (compE φ s t ω x - 1) i j) =
      (fun ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
        (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
        (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω i j -
          ((jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j -
            (1 : Matrix (Fin d) (Fin d) ℝ) i j)) +
        fun ω => (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ i j -
          compE φ s t ω x i j := funext fun ω => by
    simp only [Pi.add_apply, Matrix.sub_apply]
    ring
  refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f 2 P) e1)) ?_
  refine ((eLpNorm_add_le one_le_two).trans ((add_le_add hDq hnE.le).trans_eq ?_)).trans her.le
  rw [← ENNReal.ofReal_add hq.le hq.le, hqdef, ← two_mul, mul_div_cancel₀ _ two_ne_zero,
    ENNReal.ofReal_coe_nnreal]

end MatrixChaos
