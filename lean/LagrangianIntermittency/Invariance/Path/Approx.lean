module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Invariance.Path.Interp
public import SpontaneousStochasticity.Brown.Path
public import Mathlib.Probability.Distributions.Gaussian.Real
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Dimension.Kernel
import LagrangianIntermittency.Brownian.Path.Moment
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Invariance.Path.Increments
import LagrangianIntermittency.Process.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Replacing a path by its piecewise affine interpolation

`sections/10-clt.tex:102-106` (`e.clt.three`). For a test function `Ψ` which is `1`-Lipschitz for
the uniform norm, `Ψ` of the path may be replaced by `Ψ` of the interpolation of its increments: for
the diffusion at the cost of the probability of a large oscillation on a step of the mesh, for
`√2 W` at the cost `C √s₊ N^{-1/4}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d N : ℕ} {sp : ℝ} {Ψ : C(Set.Icc (0 : ℝ) sp, Vec d) → ℝ}

/-- A bound for `Ψ φ − Ψ φ'` from a pointwise bound for `φ − φ'`. -/
theorem llclt3_test_le (hsp : 0 ≤ sp)
    (hΨ : ∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s))
    (φ φ' : C(Set.Icc (0 : ℝ) sp, Vec d)) {b : ℝ}
    (hb : ∀ s, Book.Ch02.vecNorm (φ s - φ' s) ≤ b) : |Ψ φ - Ψ φ'| ≤ b := by
  have : Nonempty (Set.Icc (0 : ℝ) sp) := ⟨⟨0, le_rfl, hsp⟩⟩
  exact (hΨ φ φ').trans (ciSup_le hb)

/-- Such a `Ψ` is continuous. -/
theorem llclt3_continuous_test (hsp : 0 ≤ sp)
    (hΨ : ∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) : Continuous Ψ := by
  refine (LipschitzWith.of_dist_le_mul (K := (Real.sqrt d).toNNReal) fun φ φ' ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq]
  refine llclt3_test_le hsp hΨ _ _ fun s ↦
    (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist s

/-- **The diffusion path and its interpolation.** If the rescaled path `a (X_{sτ} − x)` moves by
more than `a ρ` on a step of the mesh with probability at most `p`, then
`|E Ψ(path) − E Ψ(interpolation)| ≤ 2 a ρ + 2 p`. -/
theorem llclt3_path_approx (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (x : Vec d)
    {τ a ρ p : ℝ} (hsp : 0 < sp) (hτ : 0 < τ) (ha : 0 < a) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
    (hN : 0 < N) {h : ℝ≥0} (hh : (h : ℝ) = sp / N * τ)
    (hbad : (cutoffDiffusion hd hγ ν m ω x).toMeasure
        {w | ∃ j < N, ∃ r ≤ h,
          ρ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} ≤
      ENNReal.ofReal p)
    (hΨ1 : ∀ φ, |Ψ φ| ≤ 1)
    (hΨ : ∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) :
    |(∫ w, Ψ (windowOf 0 sp τ fun t ↦ a • (w t - x))
          ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure) -
        ∫ w, Ψ (llclt3_curve sp fun i : Fin N ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h)))
          ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure| ≤
      2 * (a * ρ) + 2 * p := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set P := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  set Φ : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) sp, Vec d) := fun w ↦
    ⟨fun s ↦ a • (w ((s : ℝ) * τ).toNNReal - x), by fun_prop⟩ with hΦ
  have hΦw (w : ContinuousPath (Vec d)) :
      (windowOf 0 sp τ fun t ↦ a • (w t - x)) = Φ w := by
    have hc : Continuous fun s : Set.Icc (0 : ℝ) sp ↦ a • (w ((s : ℝ) * τ).toNNReal - x) := by
      fun_prop
    exact ContinuousMap.ext fun s ↦ windowOf_apply (f := fun t ↦ a • (w t - x)) hc s
  have hΦc : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : ContinuousPath (Vec d) × Set.Icc (0 : ℝ) sp ↦
      a • (p.1 ((p.2 : ℝ) * τ).toNNReal - x)
    fun_prop
  set D : ContinuousPath (Vec d) → Fin N → Vec d :=
    fun w i ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h)) with hD
  have hDm : Measurable D := measurable_pi_iff.2 fun i ↦
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_smul a
  have htime (j : ℕ) : ((j : ℝ) * (sp / N) * τ).toNNReal = (j : ℝ≥0) * h := by
    rw [mul_assoc, Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast, ← hh,
      Real.toNNReal_coe]
  set Bad : Set (ContinuousPath (Vec d)) := {w | ∃ j < N, ∃ r ≤ h,
    ρ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} with hBad
  have hBadm : MeasurableSet Bad := by
    have e1 : Bad = ⋃ j ∈ Set.Iio N, ⋃ r ∈ Set.Iic h, {w |
        ρ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} := by
      ext w; simp [hBad]
    rw [e1]
    refine (isOpen_biUnion fun j _ ↦ isOpen_biUnion fun r _ ↦
      isOpen_lt continuous_const ?_).measurableSet
    exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).comp
      ((continuous_eval_const (F := ContinuousPath (Vec d)) _).sub (continuous_eval_const _))
  have hΨc := llclt3_continuous_test hsp.le hΨ
  have hi1 : Integrable (fun w ↦ Ψ (Φ w)) P :=
    .of_bound (hΨc.comp hΦc).measurable.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ hΨ1 _)
  have hi2 : Integrable (fun w ↦ Ψ (llclt3_curve sp (D w))) P :=
    .of_bound ((hΨc.comp (llclt3_continuous_curve sp)).measurable.comp hDm).aestronglyMeasurable
      1 (ae_of_all _ fun w ↦ hΨ1 _)
  have hi3 : Integrable (Bad.indicator fun _ ↦ (2 : ℝ)) P := (integrable_const _).indicator hBadm
  have haρ : 0 ≤ 2 * (a * ρ) := mul_nonneg zero_le_two (mul_nonneg ha.le hρ)
  have hpt : ∀ᵐ w ∂P, ‖Ψ (Φ w) - Ψ (llclt3_curve sp (D w))‖ ≤
      2 * (a * ρ) + Bad.indicator (fun _ ↦ (2 : ℝ)) w := by
    filter_upwards [Process.ljmartA_ae_start hd hγ ν m hω x] with w hw
    rw [Real.norm_eq_abs]
    by_cases hwB : w ∈ Bad
    · rw [Set.indicator_of_mem hwB]
      refine (abs_sub _ _).trans ?_
      linarith [hΨ1 (Φ w), hΨ1 (llclt3_curve sp (D w))]
    rw [Set.indicator_of_notMem hwB, add_zero]
    have hnode (i : ℕ) (hi : i ≤ N) :
        Φ w (llclt3_node hsp.le N i) = a • (w ((i : ℝ≥0) * h) - x) := by
      change a • (w ((llclt3_node hsp.le N i : ℝ) * τ).toNNReal - x) = _
      rw [llclt3_node_val hsp.le hi, htime]
    have hDnode : (fun i : Fin N ↦ Φ w (llclt3_node hsp.le N (i + 1)) -
        Φ w (llclt3_node hsp.le N i)) = D w := by
      funext i
      rw [hnode ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2), hnode _ i.2.le, ← smul_sub, sub_sub_sub_cancel_right,
        Nat.cast_add, Nat.cast_one, add_one_mul]
    have h0 : Φ w (llclt3_node hsp.le N 0) = 0 := by
      rw [hnode 0 (Nat.zero_le _), Nat.cast_zero, zero_mul, hw, sub_self, smul_zero]
    have hosc : ∀ j < N, ∀ s : Set.Icc (0 : ℝ) sp, (j : ℝ) * (sp / N) ≤ s →
        (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (sp / N) →
        Book.Ch02.vecNorm (Φ w s - Φ w (llclt3_node hsp.le N j)) ≤ a * ρ := by
      intro j hj s hs1 hs2
      set T : ℝ≥0 := ((s : ℝ) * τ).toNNReal with hT
      have hjT : (j : ℝ≥0) * h ≤ T := by
        rw [← htime]
        exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hs1 hτ.le)
      have hTj : T ≤ (j : ℝ≥0) * h + h := by
        rw [← add_one_mul, ← Nat.cast_one, ← Nat.cast_add, ← htime]
        exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hs2 hτ.le)
      have hosc' : Book.Ch02.vecNorm (w T - w ((j : ℝ≥0) * h)) ≤ ρ := by
        refine not_lt.1 fun hlt ↦ hwB ⟨j, hj, T - (j : ℝ≥0) * h, tsub_le_iff_left.2 hTj, ?_⟩
        rwa [add_tsub_cancel_of_le hjT]
      rw [hnode j hj.le]
      change Book.Ch02.vecNorm (a • (w T - x) - a • (w ((j : ℝ≥0) * h) - x)) ≤ _
      rw [← smul_sub, sub_sub_sub_cancel_right, AnomalousScaling.TwoLevel.chain_vecNorm_smul,
        abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left hosc' ha.le
    have hcurve := llclt3_vecNorm_sub_curve_le hsp hN (Φ w) h0 hosc
    rw [hDnode] at hcurve
    exact llclt3_test_le hsp.le hΨ _ _ hcurve
  have hreal : P.real Bad ≤ p := ENNReal.toReal_le_of_le_ofReal hp hbad
  simp only [hΦw]
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add hi3) hpt).trans ?_
  rw [integral_add' (integrable_const _) hi3, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hBadm, smul_eq_mul, mul_comm _ (2 : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hreal zero_le_two)

/-- **`√2 W` and its interpolation** (`10:104`): `E Ψ(√2 W)` is within `C(d) √s₊ N^{-1/4}` of `Ψ`
of the interpolation of `N` independent Gaussian increments of variance `2 s₊/N`. -/
theorem llclt3_brownian_approx (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (sp : ℝ), 0 < sp → ∀ N : ℕ, 0 < N →
      ∀ Ψ : C(Set.Icc (0 : ℝ) sp, Vec d) → ℝ, (∀ φ, |Ψ φ| ≤ 1) →
      (∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) →
      |(∫ w, Ψ (windowOf 0 sp 1 fun t ↦ w t)
            ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure) -
          ∫ z, Ψ (llclt3_curve sp z) ∂Measure.pi fun _ : Fin N ↦
            Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * (sp.toNNReal / N))| ≤
        C * Real.sqrt sp * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨Cm, hCm, hmod⟩ := Brownian.llbm_modulus d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h2d : 0 < 2 * Real.sqrt d := mul_pos two_pos (Real.sqrt_pos.2 hd0)
  refine ⟨2 * Real.sqrt d * Cm, mul_pos h2d hCm, fun sp hsp N hN Ψ hΨ1 hΨ ↦ ?_⟩
  set B : Measure (ContinuousPath (Vec d)) :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure with hBdef
  have : IsProbabilityMeasure B := (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  set h : ℝ≥0 := sp.toNNReal / N with hhdef
  have hh : (h : ℝ) = sp / N := by
    rw [hhdef, NNReal.coe_div, Real.coe_toNNReal _ hsp.le, NNReal.coe_natCast]
  set Φ : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) sp, Vec d) := fun w ↦
    ⟨fun s ↦ w ((s : ℝ) * 1).toNNReal, by fun_prop⟩ with hΦ
  have hΦw (w : ContinuousPath (Vec d)) : (windowOf 0 sp 1 fun t ↦ w t) = Φ w := by
    have hc : Continuous fun s : Set.Icc (0 : ℝ) sp ↦ w ((s : ℝ) * 1).toNNReal := by fun_prop
    exact ContinuousMap.ext fun s ↦ windowOf_apply (f := fun t ↦ w t) hc s
  have hΦc : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : ContinuousPath (Vec d) × Set.Icc (0 : ℝ) sp ↦
      p.1 ((p.2 : ℝ) * 1).toNNReal
    fun_prop
  set D : ContinuousPath (Vec d) → Fin N → Vec d :=
    fun w i ↦ w ((i : ℕ) * h + h) - w ((i : ℕ) * h) with hD
  have hDm : Measurable D := measurable_pi_iff.2 fun i ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hΨc := llclt3_continuous_test hsp.le hΨ
  have hGm : Measurable fun z : Fin N → Vec d ↦ Ψ (llclt3_curve sp z) :=
    (hΨc.comp (llclt3_continuous_curve sp)).measurable
  have hlaw : ∫ z, Ψ (llclt3_curve sp z) ∂(Measure.pi fun _ : Fin N ↦
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * h)) = ∫ w, Ψ (llclt3_curve sp (D w)) ∂B := by
    rw [← llclt3_map_increments h N, ← hBdef,
      integral_map hDm.aemeasurable hGm.aestronglyMeasurable]
  have hstart : ∀ᵐ w ∂B, w 0 = 0 := by
    have e1 : B.map (fun w ↦ w 0) = Measure.pi fun _ : Fin d ↦ Measure.dirac (0 : ℝ) := by
      rw [hBdef, Brown.brownianPathLaw_map_eval_pi]
      simp only [mul_zero, Pi.zero_apply, gaussianReal_zero_var]
    have e2 : ∀ᵐ v ∂B.map (fun w ↦ w 0), v = (0 : Vec d) := by
      rw [e1]
      exact Measure.ae_eq_pi (μ := fun _ : Fin d ↦ Measure.dirac (0 : ℝ))
        (f := fun _ (x : ℝ) ↦ x) (f' := fun _ _ ↦ (0 : ℝ)) fun _ ↦ by
          rw [ae_dirac_eq]
          rfl
    exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable e2
  set Mw : ContinuousPath (Vec d) → ℝ≥0∞ := fun w ↦ ⨆ i : Fin N, ⨆ r : Set.Iic h,
    ‖w ((i : ℕ) * h + r) - w ((i : ℕ) * h)‖ₑ with hMw
  have hpt : ∀ᵐ w ∂B, ENNReal.ofReal ‖Ψ (Φ w) - Ψ (llclt3_curve sp (D w))‖ ≤
      ENNReal.ofReal (2 * Real.sqrt d) * Mw w := by
    filter_upwards [hstart] with w hw
    by_cases htop : Mw w = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h2d).ne']
      exact le_top
    have htime (j : ℕ) : ((j : ℝ) * (sp / N)).toNNReal = (j : ℝ≥0) * h := by
      rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast, ← hh, Real.toNNReal_coe]
    have hnode (i : ℕ) (hi : i ≤ N) : Φ w (llclt3_node hsp.le N i) = w ((i : ℝ≥0) * h) := by
      change w ((llclt3_node hsp.le N i : ℝ) * 1).toNNReal = _
      rw [mul_one, llclt3_node_val hsp.le hi, htime]
    have hDnode : (fun i : Fin N ↦ Φ w (llclt3_node hsp.le N (i + 1)) -
        Φ w (llclt3_node hsp.le N i)) = D w := by
      funext i
      rw [hnode ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2), hnode _ i.2.le, Nat.cast_add, Nat.cast_one,
        add_one_mul]
    have h0 : Φ w (llclt3_node hsp.le N 0) = 0 := by
      rw [hnode 0 (Nat.zero_le _), Nat.cast_zero, zero_mul, hw]
    have hosc : ∀ j < N, ∀ s : Set.Icc (0 : ℝ) sp, (j : ℝ) * (sp / N) ≤ s →
        (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (sp / N) →
        Book.Ch02.vecNorm (Φ w s - Φ w (llclt3_node hsp.le N j)) ≤
          Real.sqrt d * (Mw w).toReal := by
      intro j hj s hs1 hs2
      set T : ℝ≥0 := ((s : ℝ) * 1).toNNReal with hT
      have hjT : (j : ℝ≥0) * h ≤ T := by
        rw [← htime, hT, mul_one]
        exact Real.toNNReal_le_toNNReal hs1
      have hTj : T ≤ (j : ℝ≥0) * h + h := by
        rw [← add_one_mul, ← Nat.cast_one, ← Nat.cast_add, ← htime, hT, mul_one]
        exact Real.toNNReal_le_toNNReal hs2
      have hosc' : ‖w T - w ((j : ℝ≥0) * h)‖ ≤ (Mw w).toReal := by
        have h1 : ‖w T - w ((j : ℝ≥0) * h)‖ₑ ≤ Mw w := by
          refine le_iSup_of_le (⟨j, hj⟩ : Fin N) (le_iSup_of_le
            (⟨T - (j : ℝ≥0) * h, tsub_le_iff_left.2 hTj⟩ : Set.Iic h) (le_of_eq ?_))
          simp only [add_tsub_cancel_of_le hjT]
        simpa using ENNReal.toReal_mono htop h1
      rw [hnode j hj.le]
      exact (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans
        (mul_le_mul_of_nonneg_left hosc' (Real.sqrt_nonneg _))
    have hcurve := llclt3_vecNorm_sub_curve_le hsp hN (Φ w) h0 hosc
    rw [hDnode] at hcurve
    refine (ENNReal.ofReal_le_ofReal (llclt3_test_le hsp.le hΨ _ _ hcurve)).trans_eq ?_
    rw [← mul_assoc, ENNReal.ofReal_mul h2d.le, ENNReal.ofReal_toReal htop]
  have hi1 : Integrable (fun w ↦ Ψ (Φ w)) B :=
    .of_bound (hΨc.comp hΦc).measurable.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ hΨ1 _)
  have hi2 : Integrable (fun w ↦ Ψ (llclt3_curve sp (D w))) B :=
    .of_bound (hGm.comp hDm).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ hΨ1 _)
  have hbm := hmod ⟨1, one_pos⟩ sp.toNNReal N
  rw [← hhdef, Real.coe_toNNReal _ hsp.le, one_mul] at hbm
  simp only [hΦw, hlaw]
  have hq0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (mul_pos h2d hCm).le (Real.sqrt_nonneg _)) hq0) ?_)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hbm _).trans_eq ?_
  rw [← ENNReal.ofReal_mul h2d.le]
  congr 1
  ring

end LagrangianIntermittency.Invariance
