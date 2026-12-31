module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import IntermittentField.Inviscid.Limit.Linear
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Ext.Local.Tail
import IntermittentField.Inviscid.Derivative.Defs
import IntermittentField.Inviscid.Selection.Moment

/-!
# The global tests for one parent

Source: `sections/07-levels.tex:101` (proof of Proposition 7.5, Step 2). Two tests are required at every
parent of scale `-m`.

* The coefficient variables `1 + ℰ_{1/32}` of the field with the cutoff zero are at most
  `C (m+1)^{12}` on every cube in the family below. Its scales run from `n - C₀` to `0`, with
  `n = -m - L`, and its centres run over the grid `3^{n-C₀} ℤ^d` in `D`. For a parent
  cell `I` of the grid with `81 I ⊆ D` it contains the cubes used in Steps 3-6.
* The coordinate solutions have a `1/2`-Hölder representative in the closed unit cube with constant
  at most `3^{β₂ m}`.

Both tests hold outside an event of probability at most `C_A e^{-2Am}`, uniformly in the law and
the viscosity.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Levels.Parent

variable {d : ℕ} [NeZero d]

/-- **The coefficient test**: on every cube `y + □_i` with `n - C₀ ≤ i ≤ 0` and `y ∈ D` in the grid of
scale `n - C₀`, `1 + ℰ_{1/32}(y + □_i; a_0 - (k_0 - k_i)_{y+□_i}, σ̄_i) ≤ C (m+1)^{12}`. -/
@[expose] def CoefficientTest (M : ABKModel d) (C₀ : ℕ) (C : ℝ) (m : ℕ) (ω : ℤ → ShellField d) :
    Prop :=
  ∀ i ∈ Finset.Icc (childScale m - C₀) 0, ∀ z ∈ cellIndex d (childScale m - C₀) 0,
    1 + homogErrorS (1 / 32) 1 (latticePt (childScale m - C₀) z) i
        (fun y ↦ coeffField M.nu 0 ω y -
          volumeAverageMat (cube (latticePt (childScale m - C₀) z) i) (shellBand ω i 0))
        (sigmaBar M i) ≤ C * ((m : ℝ) + 1) ^ 12

/-- The Euclidean `1/2`-Hölder bound with constant `κ` between the points of a set. -/
@[expose] def HalfHolderOn (κ : ℝ) (v : Vec d → ℝ) (S : Set (Vec d)) : Prop :=
  ∀ p ∈ S ×ˢ S, |v p.1 - v p.2| ≤ κ * euclideanDist p.1 p.2 ^ (1 / 2 : ℝ)

/-- **The Hölder test**: every coordinate solution `u^ν[e_a]` has a continuous representative in the
closed unit cube with `[u^ν[e_a]]_{C^{0,1/2}} ≤ 3^{β₂ m}`. -/
@[expose] def HolderTest (M : ABKModel d) (β₂ : ℝ) (m : ℕ) (ω : ℤ → ShellField d) : Prop :=
  ∀ a : Fin d, ∃ v : Vec d → ℝ,
    v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ivlim_sol 0 (Pi.single a 1) ω ⟨M.nu, M.nu_pos⟩ ∧
      ContinuousOn v (closure (cube 0 0)) ∧
      HalfHolderOn ((3 : ℝ) ^ (β₂ * m)) v (closure (cube 0 0))

/-- The number of tested cubes, times the tail of one test. -/
private theorem exists_count_le (d C₀ : ℕ) {C A : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m N : ℕ), N ≤ 2 * m + C₀ →
      ((N : ℝ) + 1) * 3 ^ (d * N) * (C * Real.exp (-(1 * (m : ℝ) ^ 2))) ≤
        B * Real.exp (-(2 * A * m)) := by
  set q : ℝ := (d + 1) * Real.log 3 with hq
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ q := by positivity
  set r : ℝ := 2 * q + 2 * A with hr
  refine ⟨C * Real.exp (q * C₀ + r ^ 2 / 4), by positivity, fun m N hN ↦ ?_⟩
  have hN' : (N : ℝ) ≤ 2 * m + C₀ := by exact_mod_cast hN
  have h1 : (N : ℝ) + 1 ≤ 3 ^ N := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3))
  have h2 : ((N : ℝ) + 1) * 3 ^ (d * N) ≤ Real.exp (q * N) := by
    calc ((N : ℝ) + 1) * 3 ^ (d * N) ≤ 3 ^ N * 3 ^ (d * N) := by gcongr
      _ = Real.exp (q * N) := by
        rw [← pow_add, ← Real.exp_log (by positivity : (0 : ℝ) < 3 ^ (N + d * N)), Real.log_pow, hq]
        congr 1
        push_cast
        ring
  calc ((N : ℝ) + 1) * 3 ^ (d * N) * (C * Real.exp (-(1 * (m : ℝ) ^ 2)))
      ≤ Real.exp (q * N) * (C * Real.exp (-(1 * (m : ℝ) ^ 2))) := by gcongr
    _ = C * Real.exp (q * N - (m : ℝ) ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ C * Real.exp (q * C₀ + r ^ 2 / 4 + -(2 * A * m)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
        have h3 := mul_le_mul_of_nonneg_left hN' hq0
        have h4 := sq_nonneg ((m : ℝ) - r / 2)
        rw [hr] at h4 ⊢
        nlinarith
    _ = _ := by rw [Real.exp_add]; ring

theorem parentDepth_le (m : ℕ) : parentDepth m ≤ m := by
  rw [parentDepth, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact Nat.sqrt_le_self m

/-- The union bound over two finite families. -/
private theorem measure_le_card_mul {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (I : Finset κ) {bad : ι → κ → Set Ω} {E : Set Ω} {p : ℝ}
    (hE : E ⊆ ⋃ i ∈ S, ⋃ z ∈ I, bad i z)
    (hbad : ∀ i ∈ S, ∀ z, μ (bad i z) ≤ ENNReal.ofReal p) :
    μ E ≤ ENNReal.ofReal ((S.card : ℝ) * I.card * p) := by
  calc μ E ≤ ∑ i ∈ S, ∑ z ∈ I, μ (bad i z) :=
        (measure_mono hE).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _))
    _ ≤ ∑ _i ∈ S, ∑ _z ∈ I, ENNReal.ofReal p :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun z _ ↦ hbad i hi z
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The event that the variable of one cube is above the threshold. -/
private def badCube (M : ABKModel d) (N : ℕ) (T : ℝ) (i : ℤ) (z : Fin d → ℤ) :
    Set (ℤ → ShellField d) :=
  {ω | T < 1 + homogErrorS (1 / 32) 1 (latticePt (-(N : ℤ)) z) i
      (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt (-(N : ℤ)) z) i) (shellBand ω i 0)) (sigmaBar M i)}

private theorem not_coefficientTest_subset (M : ABKModel d) {C₀ m N : ℕ} {C : ℝ} (hC : 0 < C)
    (hn : childScale m - C₀ = -(N : ℤ)) :
    {ω | ¬ CoefficientTest M C₀ C m ω} ⊆ ⋃ i ∈ Finset.Icc (-(N : ℤ)) 0,
      ⋃ z ∈ (finite_cellIndex d (-(N : ℤ)) 0).toFinset,
        badCube M N (C * (1 + (m : ℝ) ^ 2) ^ 6) i z := fun ω hω ↦ by
  by_contra hnot
  refine hω fun i hi z hz ↦ ?_
  rw [hn] at hi hz ⊢
  simp only [Set.mem_iUnion, not_exists] at hnot
  refine (not_lt.1 (hnot i hi z ((Set.Finite.mem_toFinset _).2 hz))).trans ?_
  have h : 1 + (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith [add_sq (m : ℝ) 1]
  calc C * (1 + (m : ℝ) ^ 2) ^ 6 ≤ C * (((m : ℝ) + 1) ^ 2) ^ 6 := by gcongr
    _ = _ := by rw [← pow_mul]

/-- **The coefficient test fails with probability at most `C_A e^{-2Am}`.** -/
theorem exists_measure_not_coefficientTest_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ (A : ℝ) (C₀ : ℕ), ∃ B : ℝ, 0 < B ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ m : ℕ, 1 ≤ m → M.P.toMeasure {ω | ¬ CoefficientTest M C₀ C m ω} ≤
        ENNReal.ofReal (B * Real.exp (-(2 * A * m))) := by
  obtain ⟨γ₀, hγ₀, H⟩ := exlocal_tail_cube d hd hc
  obtain ⟨C, hC, H⟩ := H 1 le_rfl
  refine ⟨γ₀, C, hγ₀, hC, fun A C₀ ↦ ?_⟩
  obtain ⟨B, hB, hcount⟩ := exists_count_le d C₀ (A := A) hC
  refine ⟨B, hB, fun γ M hM hrot hγ m hm ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = m + parentDepth m + C₀ := ⟨_, rfl⟩
  have hn : childScale m - C₀ = -(N : ℤ) := by rw [childScale, hN]; push_cast; ring
  have hcard : ((finite_cellIndex d (-(N : ℤ)) 0).toFinset.card : ℝ) = 3 ^ (d * N) := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (-(N : ℤ)) 0),
      ncard_cellIndex_eq_pow (by lia)]
    simp
  have hcard' : ((Finset.Icc (-(N : ℤ)) 0).card : ℝ) = N + 1 := by
    rw [Int.card_Icc]
    norm_cast
    lia
  have h := measure_le_card_mul M.P.toMeasure (Finset.Icc (-(N : ℤ)) 0)
    (finite_cellIndex d (-(N : ℤ)) 0).toFinset (not_coefficientTest_subset M hC hn)
    (p := C * Real.exp (-(1 * (m : ℝ) ^ 2))) fun i hi z ↦
      H γ M hM hrot hγ (Finset.mem_Icc.1 hi).2 _ _ (one_le_pow₀ (by exact_mod_cast hm))
  rw [hcard, hcard'] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (hcount m N (by have := parentDepth_le m; lia)))

/-- **Markov's inequality** at the threshold `3^{(3A+1)m}` for a variable with a finite moment of an
order `q ≥ 1`. -/
private theorem measure_threshold_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Ω → ℝ}
    (hK : Measurable K) {q A : ℝ} (hq : 1 ≤ q) (hA : 0 < A) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∫⁻ ω, ENNReal.ofReal (K ω) ^ q ∂μ ≤ B) (m : ℕ) :
    μ {ω | (3 : ℝ) ^ ((3 * A + 1) * m) ≤ K ω} ≤
      ENNReal.ofReal ((B.toReal + 1) * Real.exp (-(3 * A * m))) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set T : ℝ := 3 ^ ((3 * A + 1) * m) with hT
  have hT0 : 0 < T := by positivity
  have hTq : Real.exp (3 * A * m) ≤ T ^ q := by
    have h1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : Real.exp (3 * A * m) ≤ T := by
      rw [hT, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      refine Real.exp_le_exp.2 ?_
      have h3 : 1 ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      calc 3 * A * m ≤ 1 * ((3 * A + 1) * m) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    calc Real.exp (3 * A * m) ≤ T ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ T ^ q := Real.rpow_le_rpow_of_exponent_le h1 hq
  have hsub : {ω | T ≤ K ω} ⊆ {ω | ENNReal.ofReal (T ^ q) ≤ ENNReal.ofReal (K ω) ^ q} :=
    fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos hT0]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hq0
  have hTq0 : 0 < T ^ q := Real.rpow_pos_of_pos hT0 _
  calc μ {ω | T ≤ K ω} ≤ (∫⁻ ω, ENNReal.ofReal (K ω) ^ q ∂μ) / ENNReal.ofReal (T ^ q) :=
        (measure_mono hsub).trans (meas_ge_le_lintegral_div
          (hK.ennreal_ofReal.pow_const _).aemeasurable (ENNReal.ofReal_pos.2 hTq0).ne'
          ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal B.toReal / ENNReal.ofReal (T ^ q) := by
        rw [ENNReal.ofReal_toReal hB.ne]
        exact ENNReal.div_le_div_right h _
    _ = ENNReal.ofReal (B.toReal / T ^ q) := (ENNReal.ofReal_div_of_pos hTq0).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div₀ (by positivity) (by linarith) (Real.exp_pos _) hTq

/-- **The Hölder test fails with probability at most `C_A e^{-3Am}`**, for `β₂` large: the moments of
the seminorm (*The intermittent field*, Lemma 10.1(ii)) and Markov's inequality. -/
theorem exists_measure_not_holderTest_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ A : ℝ, 0 < A → ∃ β₂ : ℝ, 0 < β₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ B : ℝ, 0 < B ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℕ, 1 ≤ m → M.P.toMeasure {ω | ¬ HolderTest M β₂ m ω} ≤
        ENNReal.ofReal (B * Real.exp (-(3 * A * m))) := by
  obtain ⟨CH, hCH, R, -, H⟩ := ivselA_holder_moment d hd cstar hc
  obtain ⟨γ₀, hγ₀, -, H⟩ := H R le_rfl
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt CH (by norm_num : (1 : ℝ) < 3)
  refine ⟨γ₀, hγ₀, fun A hA ↦ ⟨l + (3 * A + 1), by positivity, fun γ hγ hle ↦ ?_⟩⟩
  obtain ⟨-, B, hB, H⟩ := H γ hγ hle
  refine ⟨B.toReal + 1, by positivity, fun M hM hrot m hm ↦ ?_⟩
  obtain ⟨_, K, _, hK, _, hK1, _, hmom, hae⟩ := H M hM hrot ⟨M.nu, M.nu_pos⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (measure_mono_ae ?_)
    (measure_threshold_le hK (by linarith : (1 : ℝ) ≤ 16 * d) hA hB hmom m)
  filter_upwards [hae] with ω hω hbad
  by_contra hT
  refine hbad fun a ↦ ?_
  obtain ⟨-, v, hv1, hv2, hv3⟩ := hω (Pi.single a 1)
  have hsol : (fun x ↦ vecDot (Pi.single a (1 : ℝ)) x +
      DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (ivderiv_w (Pi.single a 1) ω M.nu) x) =
        ivlim_sol 0 (Pi.single a 1) ω ⟨M.nu, M.nu_pos⟩ := by
    rw [ivderiv_w, dite_eq_left M.nu_pos]
    rfl
  refine ⟨v, hv2.trans (Filter.EventuallyEq.of_eq hsol), hv1, fun p hp ↦
    (hv3 p.1 hp.1 p.2 hp.2).trans ?_⟩
  have h3 : Book.Ch02.vecNorm (Pi.single a (1 : ℝ) : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
  rw [h3, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have h4 : CH ≤ 3 ^ ((l : ℝ) * m) := by
    refine hl.le.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg l) hm')
  rw [add_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul h4 (not_le.1 hT).le (zero_le_one.trans (hK1 ω)) (by positivity)

/-- **The global tests**: outside an event of probability at most `C_A e^{-2Am}` both tests pass. The
constant `C_A` depends on `d`, `c_*`, `γ`, `A` and `C₀`, not on the law or the viscosity. -/
theorem exists_measure_not_globalTests_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ A : ℝ, 0 < A → ∃ β₂ : ℝ, 0 < β₂ ∧
      ∀ (C₀ : ℕ) (γ : ℝ), 0 < γ → γ ≤ γ₀ → ∃ B : ℝ, 0 < B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m : ℕ, 1 ≤ m →
        M.P.toMeasure {ω | ¬ (CoefficientTest M C₀ C m ω ∧ HolderTest M β₂ m ω)} ≤
          ENNReal.ofReal (B * Real.exp (-(2 * A * m))) := by
  obtain ⟨g₁, C, hg₁, hC, H₁⟩ := exists_measure_not_coefficientTest_le d hd hc
  obtain ⟨g₂, hg₂, H₂⟩ := exists_measure_not_holderTest_le d hd hc
  refine ⟨min g₁ g₂, C, lt_min hg₁ hg₂, hC, fun A hA ↦ ?_⟩
  obtain ⟨β₂, hβ, H₂⟩ := H₂ A hA
  refine ⟨β₂, hβ, fun C₀ γ hγ hle ↦ ?_⟩
  obtain ⟨B₁, hB₁, H₁⟩ := H₁ A C₀
  obtain ⟨B₂, hB₂, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _))
  refine ⟨B₁ + B₂, by positivity, fun M hM hrot m hm ↦ ?_⟩
  have h1 := H₁ γ M hM hrot (hle.trans (min_le_left _ _)) m hm
  have h2 := H₂ M hM hrot m hm
  have h3 : Real.exp (-(3 * A * m)) ≤ Real.exp (-(2 * A * m)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hA.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  calc M.P.toMeasure {ω | ¬ (CoefficientTest M C₀ C m ω ∧ HolderTest M β₂ m ω)}
      ≤ M.P.toMeasure ({ω | ¬ CoefficientTest M C₀ C m ω} ∪ {ω | ¬ HolderTest M β₂ m ω}) :=
        measure_mono fun ω hω ↦ not_and_or.1 hω
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 (h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h3 hB₂.le))))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

end ScalarMultifractal.Levels.Parent
