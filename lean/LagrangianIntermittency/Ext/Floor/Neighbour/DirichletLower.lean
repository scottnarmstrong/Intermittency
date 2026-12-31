module

public import SpontaneousStochasticity.Brown.Dirichlet
public import SpontaneousStochasticity.Cellpair.CubeSineDensity
import LagrangianIntermittency.Ext.Floor.Neighbour.SineResolvent
import LagrangianIntermittency.Ext.Floor.Neighbour.SineBasis
import LagrangianIntermittency.Ext.Floor.Neighbour.SineTail
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # A positive interior lower bound for cube Poisson solutions

For `sections/06-floor.tex:135`, powers of the positive discounted
resolvent give a lower comparison for the undiscounted Poisson solution.
In the spectral expansion of a sufficiently high power the first mode
dominates the higher modes uniformly on the interior cube. -/

public section

open MeasureTheory Set Filter Homogenization
open SpontaneousStochasticity SpontaneousStochasticity.Resolvent SpontaneousStochasticity.Cellpair
open DivergenceFormProcess.Form
open scoped ENNReal InnerProductSpace

namespace LagrangianIntermittency

private theorem floor_half_sin {x : ℝ} (hx : |x| ≤ 1 / 3) :
    1 / 2 ≤ Real.sin (Real.pi * (x + 1 / 2)) := by
  have hp := Real.pi_pos
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  nth_rw 1 [← Real.sin_pi_div_six]
  by_cases h : x ≤ 0
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by nlinarith only [hp, h])
    nlinarith only [hp, hl]
  · rw [← Real.sin_pi_sub (Real.pi * (x + 1 / 2))]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by nlinarith only [hp, le_of_not_ge h])
    nlinarith only [hp, hu]

private theorem floor_cube_sine_point_bounds {d : ℕ} (k : CellpairSineIndex d) :
    (∀ x, |cellpairDirichletSine 0 1 k.1 x| ≤ Real.sqrt 2 ^ d) ∧
      (k.1 = (fun _ ↦ 1) → ∀ x ∈ Metric.closedBall (0 : Vec d) (1 / 3),
        Real.sqrt 2 ^ d * (1 / 2 : ℝ) ^ d ≤ cellpairDirichletSine 0 1 k.1 x) := by
  simp only [cellpair_dirichlet_sine_apply, div_one, Pi.zero_apply, zero_sub, sub_neg_eq_add]
  constructor
  · intro x
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 ^ d), Finset.abs_prod]
    refine mul_le_of_le_one_right (by positivity) ?_
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sin_le_one _)
  · intro hk x hx
    have hcoord (i : Fin d) : |x i| ≤ 1 / 3 := by
      have h := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 3)).1 hx i
      simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (1 / 2 : ℝ) ^ d = ∏ _ : Fin d, (1 / 2 : ℝ) by simp]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
    intro i _
    rw [hk]
    simpa only [cellpairSineFrequency, Nat.cast_one, mul_one, div_one] using floor_half_sin (hcoord i)

private theorem floor_indicator_sine_bounds {d : ℕ} (k : CellpairSineIndex d)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hA' : A ⊆ Metric.closedBall (0 : Vec d) (1 / 3))
    (hfin : (volume.restrict (openCubeSet (originCube d 0))) A ≠ ∞) :
    let Q := originCube d 0
    let μ := volume.restrict (openCubeSet Q)
    let e := cellpairSineLp Q k
    let f := indicatorConstLp (μ := μ) 2 hA hfin (1 : ℝ)
    |inner ℝ e f| ≤ Real.sqrt 2 ^ d * μ.real A ∧
      (k.1 = (fun _ ↦ 1) →
        Real.sqrt 2 ^ d * (1 / 2 : ℝ) ^ d * μ.real A ≤ inner ℝ e f) := by
  classical
  intro Q μ e f
  have hr : cubeScaleFactor Q = 1 := by simp [Q]
  have hz : cubeCenter Q = 0 := by ext i; simp [Q, cubeCenter, originCube]
  have he : e =ᵐ[μ] cellpairDirichletSine 0 1 k.1 := by
    simpa only [hr, hz] using cellpairSineLp_ae_eq Q k
  have hinner : inner ℝ e f = ∫ x in A, e x ∂μ := by
    rw [L2.inner_def, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := hfin)
      (c := (1 : ℝ))] with x hx
    rw [Real.inner_apply, hx, indicator_apply, indicator_apply]
    split_ifs <;> simp
  have hfi : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  have hInt : Integrable e μ := (Lp.memLp e).integrable (by norm_num)
  obtain ⟨hupper, hlower⟩ := floor_cube_sine_point_bounds k
  refine ⟨?_, fun hk => ?_⟩
  · rw [hinner]
    refine (norm_integral_le_integral_norm e).trans ?_
    have h := integral_mono_ae hInt.norm.integrableOn
      (integrable_const (Real.sqrt 2 ^ d)) (ae_mono Measure.restrict_le_self (he.mono fun x hx => by
        rw [hx, Real.norm_eq_abs]
        exact hupper x) : ∀ᵐ x ∂μ.restrict A, ‖e x‖ ≤ Real.sqrt 2 ^ d)
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h
  · rw [hinner]
    have h := integral_mono_ae (integrable_const (Real.sqrt 2 ^ d * (1 / 2 : ℝ) ^ d))
      hInt.integrableOn (by
        filter_upwards [ae_mono Measure.restrict_le_self he, ae_restrict_mem hA] with x hx hxA
        rw [hx]
        exact hlower hk x (hA' hxA) :
        ∀ᵐ x ∂μ.restrict A, Real.sqrt 2 ^ d * (1 / 2 : ℝ) ^ d ≤ e x)
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h

/-- The unit-cube zero-Dirichlet Poisson solution of an indicator load
covering at least half the small tile is bounded below on the concentric
cube of radius one third, uniformly over all such measurable loads. -/
theorem floor_unitCube_indicator_poisson_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ β : ℝ, 0 < β ∧ ∀ E : Set (Vec d), MeasurableSet E →
      E ⊆ Metric.closedBall (0 : Vec d) (1 / 18) →
      volume (Metric.closedBall (0 : Vec d) (1 / 18)) ≤ 2 * volume E →
      ∀ w : H10Function (openCubeSet (originCube d 0)),
        IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCubeSet (originCube d 0))
          (E.indicator fun _ => 1) w.toH1Function →
        ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Vec d) (1 / 3)),
          β ≤ w.toH1Function x := by
  classical
  let : NeZero d := ⟨by omega⟩
  let Q := originCube d 0
  let U := openCubeSet Q
  let W := Metric.closedBall (0 : Vec d) (1 / 3)
  let μ : Measure (Vec d) := volume.restrict U
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  have hWU : W ⊆ U := by
    intro x hx
    rw [show U = openCubeSet (originCube d 0) from rfl, mem_openCubeSet_originCube_iff]
    intro i
    have h := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 3)).1 hx i
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    simp only [zpow_zero, mul_one]
    exact ⟨by linarith, by linarith⟩
  let hQ := isOpenBoundedConvexDomain_openCubeSet Q
  let hE := Brown.brownianScalar_elliptic hQ.isOpen.measurableSet (sigma := 1) zero_lt_one
  let R := killedResolventL2 hQ zero_lt_one (lam := 1) zero_le_one hE
  let S : ℝ := Real.sqrt 2 ^ d
  let P : ℝ := (1 / 2) ^ d
  let A : ℝ := 1 + Real.pi ^ 2 * d
  let D (k : CellpairSineIndex d) : ℝ := 1 + cellpairDirichletEigenvalue 1 k.1
  let e (k : CellpairSineIndex d) := cellpairSineLp Q k
  let k₀ : CellpairSineIndex d := ⟨fun _ => 1, fun _ => Nat.one_pos⟩
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨n, hn, hsum, htail⟩ := floor_discounted_sineTail d (ε := P ^ 2 / 2) (by positivity)
  have hn0 : 0 < n := by omega
  let b := (A ^ n)⁻¹ * ((S * P) ^ 2 / 2)
  let V := Metric.closedBall (0 : Vec d) (1 / 18)
  let v : ℝ := (1 / 9) ^ d
  have hv : 0 < v := by dsimp [v]; positivity
  have hvmeasure : volume V = ENNReal.ofReal v := by
    dsimp only [V]
    rw [volume_pi_closedBall _ (by norm_num : (0 : ℝ) ≤ 1 / 18)]
    simp only [Pi.zero_apply, Real.volume_closedBall, show (2 : ℝ) * (1 / 18) = 1 / 9 by norm_num,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 9)]
    rfl
  refine ⟨b * (v / 2), by positivity, ?_⟩
  intro E hEm hEV hhalf w hw
  have hEW : E ⊆ W := hEV.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hEU : E ⊆ U := hEW.trans hWU
  have hfinE : volume E ≠ ∞ :=
    ((measure_mono hEU).trans_lt (volume_openCubeSet_lt_top Q)).ne
  have hhalfReal : v / 2 ≤ volume.real E := by
    rw [hvmeasure] at hhalf
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfinE) hhalf
    rw [ENNReal.toReal_ofReal hv.le, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    change v / 2 ≤ (volume E).toReal
    linarith only [h]
  have hvolE : μ.real E = volume.real E := by
    change (volume.restrict U).real E = volume.real E
    rw [measureReal_restrict_apply hEm, inter_eq_left.mpr hEU]
  let F : ScalarL2 U := indicatorConstLp 2 hEm (measure_ne_top μ E) 1
  have hF : F =ᵐ[μ] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  have hf : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hF] with x hx
    rw [hx, indicator_apply]
    split_ifs <;> norm_num
  have hwF : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U F w.toH1Function :=
    ⟨hw.1.ae_eq hF.symm, fun φ => (hw.2 φ).trans
      (integral_congr_ae (hF.symm.mono fun x hx => congrArg (· * φ.toH1Function x) hx))⟩
  have hRle : ∀ᵐ x ∂μ, (R ^ n) F x ≤ w.toH1Function x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    rw [hm]
    exact floor_killedResolvent_iterate_le_poisson Q F hf w hwF m
  have heR (k : CellpairSineIndex d) (m : ℕ) : (R ^ m) (e k) = (D k)⁻¹ ^ m • e k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, mul_smul]
      congr 1
      simpa only [Q, cubeScaleFactor_originCube, zpow_zero] using floor_killedResolvent_sineMode Q k
  have horth := floor_orthonormal_cubeSine Q
  have hdense : ⊤ ≤ (Submodule.span ℝ (range e)).topologicalClosure :=
    (cellpair_sine_span_topologicalClosure Q).ge
  let B := HilbertBasis.mk horth hdense
  have hBe : ⇑B = e := HilbertBasis.coe_mk horth hdense
  suffices hh : ∀ᵐ x ∂volume.restrict W, b * volume.real E ≤ w.toH1Function x by
    filter_upwards [hh] with x hx
    exact (mul_le_mul_of_nonneg_left hhalfReal (by positivity : 0 ≤ b)).trans hx
  rw [← Measure.restrict_restrict_of_subset hWU]
  apply ae_le_of_forall_setIntegral_le (integrable_const _)
    ((w.toH1Function.memL2.integrable (by norm_num)).mono_measure Measure.restrict_le_self)
  intro Y hY _
  let Y' := Y ∩ W
  have hY'm : MeasurableSet Y' := hY.inter Metric.isClosed_closedBall.measurableSet
  have hY'W : Y' ⊆ W := inter_subset_right
  have hmeas : (μ.restrict W).restrict Y = μ.restrict Y' := by
    rw [Measure.restrict_restrict hY]
  rw [hmeas, setIntegral_const, smul_eq_mul]
  let G : ScalarL2 U := indicatorConstLp 2 hY'm (measure_ne_top μ Y') 1
  have hG : G =ᵐ[μ] Y'.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  let c (k : CellpairSineIndex d) := inner ℝ (e k) F
  let g (k : CellpairSineIndex d) := inner ℝ (e k) G
  let t (k : CellpairSineIndex d) := (A / D k) ^ n * (c k * g k)
  have hseries : HasSum t (A ^ n * inner ℝ G ((R ^ n) F)) := by
    have h := ((A ^ n) • ((innerSL ℝ G).comp (R ^ n))).hasSum (B.hasSum_repr F)
    have hm : (fun k : CellpairSineIndex d ↦
        ((A ^ n) • ((innerSL ℝ G).comp (R ^ n))) (B.repr F k • B k)) = t := by
      funext k
      simp only [t, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, map_smul,
        innerSL_apply_apply, HilbertBasis.repr_apply_apply, hBe, heR, c, g,
        real_inner_comm G (e k), inv_pow, div_eq_mul_inv]
      ring_nf
    rw [hm] at h
    exact h
  have hterm (k : CellpairSineIndex d) :
      |t k| ≤ (A / D k) ^ n * (S ^ 2 * μ.real E * μ.real Y') := by
    have hD : 0 < D k := by unfold D cellpairDirichletEigenvalue; positivity
    dsimp only [t]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hA.le hD.le) _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hA.le hD.le) _)
    calc
      _ ≤ (S * μ.real E) * (S * μ.real Y') :=
        mul_le_mul (floor_indicator_sine_bounds k hEm hEW _).1
          (floor_indicator_sine_bounds k hY'm hY'W _).1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hident (k : CellpairSineIndex d) : k = k₀ ↔ k.1 = fun _ ↦ 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hgnd : (S * P) ^ 2 * μ.real E * μ.real Y' ≤ t k₀ := by
    have h₁ : S * P * μ.real E ≤ c k₀ := (floor_indicator_sine_bounds k₀ hEm hEW _).2 rfl
    have h₂ : S * P * μ.real Y' ≤ g k₀ := (floor_indicator_sine_bounds k₀ hY'm hY'W _).2 rfl
    have hD : D k₀ = A := by simp [D, k₀, A, cellpairDirichletEigenvalue]
    dsimp only [t]
    rw [hD, div_self hA.ne', one_pow, one_mul]
    convert mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ S * P * μ.real E).trans h₁) using 1
    ring
  have hsplit : (∑' k, t k) = t k₀ + ∑' k : {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1}, t k.1 := by
    have h := hseries.summable.sum_add_tsum_compl (s := {k₀})
    have hset : ((↑({k₀} : Finset (CellpairSineIndex d)) : Set (CellpairSineIndex d))ᶜ) =
        {k | k.1 ≠ fun _ ↦ 1} := by
      ext k
      simp only [Finset.coe_singleton, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, hident]
    change (∑' k, t k) = t k₀ +
      ∑' k : ({k : CellpairSineIndex d | k.1 ≠ fun _ ↦ 1} : Set _), t k.1
    rw [← hset]
    simpa only [Finset.sum_singleton] using h.symm
  have htail' : -(P ^ 2 / 2 * (S ^ 2 * μ.real E * μ.real Y')) ≤
      ∑' k : {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1}, t k.1 := by
    let J := {k : CellpairSineIndex d // k.1 ≠ fun _ ↦ 1}
    let M := S ^ 2 * μ.real E * μ.real Y'
    have hM : 0 ≤ M := by positivity
    have hv : Summable (fun k : J => (A / D k.1) ^ n) := hsum.comp_injective Subtype.val_injective
    have ht : -(∑' k : J, (A / D k.1) ^ n * M) ≤ ∑' k : J, t k.1 := by
      rw [← tsum_neg]
      exact ((hv.mul_right M).neg).tsum_le_tsum (fun k => (abs_le.mp (hterm k.1)).1)
        (hseries.summable.comp_injective Subtype.val_injective)
    rw [tsum_mul_right] at ht
    exact (neg_le_neg (mul_le_mul_of_nonneg_right htail.le hM)).trans ht
  have hbound : ((S * P) ^ 2 / 2) * μ.real E * μ.real Y' ≤ A ^ n * inner ℝ G ((R ^ n) F) := by
    rw [← hseries.tsum_eq, hsplit]
    linarith only [hgnd, htail', show (S * P) ^ 2 * μ.real E * μ.real Y' -
        P ^ 2 / 2 * (S ^ 2 * μ.real E * μ.real Y') = ((S * P) ^ 2 / 2) * μ.real E * μ.real Y' by ring]
  have hread : inner ℝ G ((R ^ n) F) = ∫ x in Y', (R ^ n) F x ∂μ := by
    rw [L2.inner_def, ← integral_indicator hY'm]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [Real.inner_apply, hx, indicator_apply, indicator_apply]
    split_ifs <;> simp
  have hcomp : (∫ x in Y', (R ^ n) F x ∂μ) ≤ ∫ x in Y', w.toH1Function x ∂μ :=
    integral_mono_ae ((Lp.memLp ((R ^ n) F)).integrable (by norm_num)).integrableOn
      (w.toH1Function.memL2.integrable (by norm_num)).integrableOn
      (ae_mono Measure.restrict_le_self hRle)
  calc
    _ = (((S * P) ^ 2 / 2) * μ.real E * μ.real Y') / A ^ n := by
      rw [← hvolE]
      dsimp only [b]
      ring
    _ ≤ _ := ((div_le_iff₀ (pow_pos hA _)).2 (hbound.trans_eq (mul_comm _ _))).trans_eq hread
    _ ≤ _ := hcomp

end LagrangianIntermittency
