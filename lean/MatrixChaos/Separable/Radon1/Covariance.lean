module

public import MatrixChaos.Separable.Restart.Chaos
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Separable.KernelEst.Integrability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.matrixIntegral_sepChaos_mul_transpose
import MatrixChaos.Frozen.matrixIntegral_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.sepChaos_spec
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Cutoff of the centered entry covariance

The two-point formula takes the time parameter only through the integrated
kernel. At separated points the centered covariance therefore stops evolving.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace Set Metric
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem radon_canonical_mean (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∫ ω, sepChaos hX β u x ω i j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  obtain ⟨hG, hG_eq⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk hk₁ hX β x
  rw [hG_eq]
  exact congrFun (congrFun (matrixIntegral_leftBrownian hd hS hΩ hne hG β u).2.1 i) j

private theorem radon_entry_mul_mean (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    {r t : ℝ≥0} {x y : EuclideanSpace ℝ (Fin d)} (hK : kernelK k₀ t x y = kernelK k₀ r x y)
    (i j k l : Fin d) :
    (∫ ω, sepChaos hX β t x ω i j * sepChaos hX β t y ω k l ∂P) =
      ∫ ω, sepChaos hX β r x ω i j * sepChaos hX β r y ω k l ∂P := by
  classical
  let B := Matrix.single j l (1 : ℝ)
  let A (u : ℝ≥0) := fun ω => sepChaos hX β u x ω * B * (sepChaos hX β u y ω)ᵀ
  have h (u : ℝ≥0) := (matrixIntegral_sepChaos_mul_transpose hd hS hΩ hne hk hk₁ hX β u x y B).2
  have he : matrixIntegral P (A t) = matrixIntegral P (A r) := by
    calc
      _ = _ := h t
      _ = _ := by
        rw [hK]
        exact (h r).symm
  have hentry (u : ℝ≥0) (ω : Ω) : A u ω i k =
      sepChaos hX β u x ω i j * sepChaos hX β u y ω k l := by
    simp only [A]
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne (hbj := hb), zero_mul]
    · simp
  have h' := congrFun (congrFun he i) k
  simpa only [matrixIntegral, Matrix.of_apply, hentry] using h'

private theorem radon_centered_entry_expand
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    (∫ ω, (sepChaos hX β t x ω - 1) i j * (sepChaos hX β t y ω - 1) k l ∂P) =
      (∫ ω, sepChaos hX β t x ω i j * sepChaos hX β t y ω k l ∂P) -
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
  let f := fun ω => sepChaos hX β t x ω i j
  let g := fun ω => sepChaos hX β t y ω k l
  let a := (1 : Matrix (Fin d) (Fin d) ℝ) i j
  let b := (1 : Matrix (Fin d) (Fin d) ℝ) k l
  have hf : MemLp f 2 P := (sepChaos_spec hX β t x).1.1 i j
  have hg : MemLp g 2 P := (sepChaos_spec hX β t y).1.1 k l
  have hfg : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have he (ω : Ω) : (f ω - a) * (g ω - b) =
      f ω * g ω - f ω * b - a * g ω + a * b := by ring
  change (∫ ω, (f ω - a) * (g ω - b) ∂P) = (∫ ω, f ω * g ω ∂P) - a * b
  simp_rw [he]
  have hfa := (hf.integrable one_le_two).mul_const b
  have hgb := (hg.integrable one_le_two).const_mul a
  rw [integral_add ((hfg.sub' hfa).sub' hgb) (integrable_const _),
    integral_sub (hfg.sub' hfa) hgb, integral_sub hfg hfa, integral_mul_const, integral_const_mul,
    show (∫ ω, f ω ∂P) = a from radon_canonical_mean hd hS hΩ hne hk hk₁ t x i j,
    show (∫ ω, g ω ∂P) = b from radon_canonical_mean hd hS hΩ hne hk hk₁ t y k l,
    integral_const, probReal_univ, one_smul]
  ring

/-- Beyond the separation time the covariance of every pair of centered entries is constant. -/
theorem integral_radonCentered_entry_mul_cutoff (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    {r t : ℝ≥0} (hrt : r ≤ t) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : Real.exp (-(r : ℝ)) ≤ ‖x - y‖) (i j k l : Fin d) :
    (∫ ω, (sepChaos hX β t x ω - 1) i j * (sepChaos hX β t y ω - 1) k l ∂P) =
      ∫ ω, (sepChaos hX β r x ω - 1) i j * (sepChaos hX β r y ω - 1) k l ∂P := by
  let hK := SatisfiesK2.satisfiesK1 hd hk
  rw [radon_centered_entry_expand hd hS hΩ hne hK hk₁ t,
    radon_centered_entry_expand hd hS hΩ hne hK hk₁ r,
    radon_entry_mul_mean hd hS hΩ hne hK hk₁ (kernelK_eq_of_satisfiesK2 hk hrt hxy)]

/-- The restarted centered entry covariance vanishes outside the unit range. -/
theorem integral_radonCentered_entry_mul_eq_zero (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    (t : ℝ≥0) {x y : EuclideanSpace ℝ (Fin d)} (hxy : 1 ≤ ‖x - y‖) (i j k l : Fin d) :
    (∫ ω, (sepChaos hX β t x ω - 1) i j * (sepChaos hX β t y ω - 1) k l ∂P) = 0 := by
  have hK := SatisfiesK2.satisfiesK1 hd hk
  have hzero (z : EuclideanSpace ℝ (Fin d)) :
      (fun ω => sepChaos hX β 0 z ω) =ᵐ[P] fun _ => 1 := by
    obtain ⟨hG, hG_eq⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hK hk₁ hX β z
    simp_rw [hG_eq]
    refine (leftBrownian_spec hG β 0).1.ae_eq ?_
    refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
    simp [eulerProduct_eq_eulerProd]
  rw [integral_radonCentered_entry_mul_cutoff hd hS hΩ hne hk hk₁ (r := 0)
    (zero_le : 0 ≤ t) (by simpa only [NNReal.coe_zero, neg_zero, Real.exp_zero] using hxy)]
  refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
  filter_upwards [hzero x] with ω hω
  simp only [hω, sub_self, Matrix.zero_apply, zero_mul]

/-- At each spatial point a centered entry has second moment at most
`exp (α_β t)`. -/
theorem integral_radonCentered_entry_sq_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun ω => (sepChaos hX β t x ω - 1) i j ^ 2) P ∧
      ∫ ω, (sepChaos hX β t x ω - 1) i j ^ 2 ∂P ≤
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t) := by
  have hLp (k : Fin d) : MemLp (fun ω => sepChaos hX β t x ω i k) 2 P :=
    (sepChaos_spec hX β t x).1.1 i k
  have hcenter : MemLp (fun ω => (sepChaos hX β t x ω - 1) i j) 2 P :=
    (hLp j).sub (memLp_const _)
  refine ⟨hcenter.integrable_sq, ?_⟩
  have hraw : ∑ k, ∫ ω, sepChaos hX β t x ω i k ^ 2 ∂P =
      Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t) := by
    obtain ⟨hG, hG_eq⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk hk₁ hX β x
    have h := (matrixIntegral_leftBrownian hd hS hΩ hne hG β t).2.2.2
    have hii := congrFun (congrFun h i) i
    simp only [matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
      mul_one, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at hii
    rw [← integral_finsetSum (f := fun k ω => sepChaos hX β t x ω i k ^ 2) _
      (fun k _ => (hLp k).integrable_sq)]
    simpa only [hG_eq] using hii
  simp only [sq]
  rw [radon_centered_entry_expand hd hS hΩ hne hk hk₁]
  simp only [← sq]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [← hraw]
  have hnn (k : Fin d) : 0 ≤ ∫ ω, sepChaos hX β t x ω i k ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)

/-- Off the diagonal the covariance of two centered entries is bounded by the
singular spatial power inside the unit range, and vanishes outside it. -/
theorem abs_integral_radonCentered_entry_mul_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (t : ℝ≥0)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (i j k l : Fin d) :
    |∫ ω, (sepChaos hX β t x ω - 1) i j * (sepChaos hX β t y ω - 1) k l ∂P| ≤
      if ‖x - y‖ < 1 then ‖x - y‖ ^ (-(β ^ 2 * tensorC σS2 σΩ2)) else 0 := by
  let a := β ^ 2 * tensorC σS2 σΩ2
  have ha : 0 ≤ a := by unfold a tensorC; positivity
  by_cases h : ‖x - y‖ < 1
  · rw [ite_eq_left h]
    have hρ : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    let r := Real.toNNReal (-Real.log ‖x - y‖)
    have hr : (r : ℝ) = -Real.log ‖x - y‖ :=
      Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos hρ.le h.le))
    have hrsep : Real.exp (-(r : ℝ)) ≤ ‖x - y‖ := by rw [hr, neg_neg, Real.exp_log hρ]
    have hb (u : ℝ≥0) :
        |∫ ω, (sepChaos hX β u x ω - 1) i j * (sepChaos hX β u y ω - 1) k l ∂P| ≤
          Real.exp (a * u) := by
      let f := fun ω => (sepChaos hX β u x ω - 1) i j
      let g := fun ω => (sepChaos hX β u y ω - 1) k l
      have hf : MemLp (fun ω => sepChaos hX β u x ω i j) 2 P := (sepChaos_spec hX β u x).1.1 i j
      have hg : MemLp (fun ω => sepChaos hX β u y ω k l) 2 P := (sepChaos_spec hX β u y).1.1 k l
      have hfg : Integrable (fun ω => f ω * g ω) P :=
        (hf.sub (memLp_const _)).integrable_mul (hg.sub (memLp_const _))
      have hK := SatisfiesK2.satisfiesK1 hd hk
      have hfs := integral_radonCentered_entry_sq_le (hX := hX) (β := β) hd hS hΩ hne hK hk₁ u x i j
      have hgs := integral_radonCentered_entry_sq_le (hX := hX) (β := β) hd hS hΩ hne hK hk₁ u y k l
      change |∫ ω, f ω * g ω ∂P| ≤ _
      calc
        _ ≤ ∫ ω, |f ω * g ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (f ω ^ 2 + g ω ^ 2) / 2 ∂P :=
          integral_mono hfg.abs ((hfs.1.add hgs.1).div_const 2) fun ω => by
            rw [abs_mul]
            nlinarith only [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
        _ ≤ _ := by
          rw [integral_div, integral_add hfs.1 hgs.1]
          exact (div_le_iff₀ zero_lt_two).mpr (by linarith only [hfs.2, hgs.2])
    have heq : Real.exp (a * (r : ℝ)) = ‖x - y‖ ^ (-a) := by
      rw [hr, Real.rpow_def_of_pos hρ]
      congr 1
      ring
    rcases le_total t r with htr | hrt
    · exact (hb t).trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr ha)).trans_eq heq)
    · rw [integral_radonCentered_entry_mul_cutoff hd hS hΩ hne hk hk₁ hrt hrsep]
      exact (hb r).trans_eq heq
  · rw [ite_eq_right h, integral_radonCentered_entry_mul_eq_zero hd hS hΩ hne hk hk₁ t (le_of_not_gt h),
      abs_zero]

/-- The covariance of two entries of a band factors against any integrable
coefficient measurable at the starting scale. -/
theorem integral_radonCentered_band_mul_coefficient (hk : SatisfiesK1 k₀)
    (hk₁ : k₀ 0 = 1) (s u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d)
    {C : Ω → ℝ} (hC : Measurable[augmentedFiltration P X
      (fun t => Measurable.of_eval (hX.measurable t)) s] C)
    (hCi : Integrable C P) :
    let hR := isSepNoise_restart hX s hk.1
    let W := fun z ω => sepChaos hR β u (Real.exp (s : ℝ) • z) ω - 1
    Integrable (fun ω => C ω * (W x ω i j * W y ω k l)) P ∧
      ∫ ω, C ω * (W x ω i j * W y ω k l) ∂P =
        (∫ ω, C ω ∂P) * ∫ ω, W x ω i j * W y ω k l ∂P := by
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let hR := isSepNoise_restart hX s hk.1
  let z := fun a : Bool => if a then y else x
  let W := fun ω a => sepChaos hR β u (Real.exp (s : ℝ) • z a) ω
  let q := fun ω => (W ω false - 1) i j * (W ω true - 1) k l
  let ℱ := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))
  have hind : Indep (MeasurableSpace.comap W inferInstance) (ℱ s) P := by
    have hh := indep_sepChaos_band_past hX hk hk₁ β (t := s + u) le_self_add z
    simpa only [add_tsub_cancel_left] using hh
  have hq : Measurable[MeasurableSpace.comap W inferInstance] q := by
    let m := MeasurableSpace.comap W inferInstance
    let _ : MeasurableSpace Ω := m
    have hW : Measurable W := Measurable.of_comap_le le_rfl
    simp only [q, Matrix.sub_apply]
    exact (((hW.eval (a := false)).eval_matrix (i := i) (j := j)).sub measurable_const).mul
      (((hW.eval (a := true)).eval_matrix (i := k) (j := l)).sub measurable_const)
  have hInd : IndepFun C q P := (indep_of_indep_of_le hind hq.comap_le hC.comap_le).symm
  have hqI : Integrable q P :=
    (((sepChaos_spec hR β u (Real.exp (s : ℝ) • x)).1.1 i j).sub (memLp_const _)).integrable_mul
      (((sepChaos_spec hR β u (Real.exp (s : ℝ) • y)).1.1 k l).sub (memLp_const _))
  exact ⟨hInd.integrable_mul hCi hqI,
    hInd.integral_fun_mul_eq_mul_integral hCi.aestronglyMeasurable hqI.aestronglyMeasurable⟩

/-- The spatial covariance majorant at scale `s` integrates to the unit-scale
integral times the volume scaling factor `exp (-d s)`. -/
theorem integral_radonCentered_kernel (hd : 1 ≤ d) {α : ℝ} (hα : α < d)
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let F := fun y : EuclideanSpace ℝ (Fin d) =>
      if Real.exp (s : ℝ) * ‖x - y‖ < 1 then (Real.exp (s : ℝ) * ‖x - y‖) ^ (-α) else 0
    Integrable F ∧
      ∫ y, F y = Real.exp (-(d : ℝ) * s) *
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖z‖ ^ (-α) := by
  let f := (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun z => ‖z‖ ^ (-α))
  have hf : Integrable f := integrable_indicator_iff measurableSet_ball |>.2
    ((integrableOn_ball_norm_rpow_neg_iff hd zero_lt_one α).2 hα)
  let c := Real.exp (s : ℝ)
  let g := fun z => f (c • z)
  have hg : Integrable g := hf.comp_smul (Real.exp_ne_zero _)
  let hpres := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left x
  have he (y : EuclideanSpace ℝ (Fin d)) : g (x - y) =
      if c * ‖x - y‖ < 1 then (c * ‖x - y‖) ^ (-α) else 0 := by
    simp only [g, f, indicator, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ c from (Real.exp_pos _).le)]
  change Integrable (fun y => if c * ‖x - y‖ < 1 then (c * ‖x - y‖) ^ (-α) else 0) ∧
    (∫ y, if c * ‖x - y‖ < 1 then (c * ‖x - y‖) ^ (-α) else 0) = _
  simp_rw [← he]
  refine ⟨hpres.integrable_comp_of_integrable hg, ?_⟩
  have hgm : AEStronglyMeasurable g (Measure.map (fun y => x - y) volume) :=
    hpres.map_eq.symm ▸ hg.aestronglyMeasurable
  have hm := integral_map hpres.measurable.aemeasurable hgm
  rw [hpres.map_eq] at hm
  rw [← hm]
  change (∫ y, f (c • y)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume f c (hR := (Real.exp_pos _).le),
    finrank_euclideanSpace_fin, integral_indicator measurableSet_ball, smul_eq_mul]
  congr 1
  simp only [c, ← Real.exp_nat_mul, ← Real.exp_neg, neg_mul]

/-- The integrable weighted covariance of two entries of the ratio band is
controlled by the spatial kernel and the mean of the past coefficient. -/
theorem abs_integral_radonCentered_ratio_mul_coefficient_le (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) {s t : ℝ≥0} (hst : s ≤ t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (i j k l : Fin d)
    {C : Ω → ℝ} (hC : Measurable[augmentedFiltration P X
      (fun t => Measurable.of_eval (hX.measurable t)) s] C) (hCi : Integrable C P) :
    let W := fun z ω => E t ω z * (E s ω z)⁻¹ - 1
    let r := Real.exp (s : ℝ) * ‖x - y‖
    Integrable (fun ω => C ω * (W x ω i j * W y ω k l)) P ∧
      |∫ ω, C ω * (W x ω i j * W y ω k l) ∂P| ≤
        |∫ ω, C ω ∂P| * (if r < 1 then r ^ (-(β ^ 2 * tensorC σS2 σΩ2)) else 0) := by
  let hK := SatisfiesK2.satisfiesK1 hd hk
  let hR := isSepNoise_restart hX s hK.1
  let c := Real.exp (s : ℝ)
  let W := fun z ω => sepChaos hR β (t - s) (c • z) ω - 1
  obtain ⟨hI, heq⟩ :=
    integral_radonCentered_band_mul_coefficient (hX := hX) (β := β) hK hk₁ s (t - s) x y i j k l hC hCi
  have he : (fun ω => C ω * ((E t ω x * (E s ω x)⁻¹ - 1) i j *
      (E t ω y * (E s ω y)⁻¹ - 1) k l)) =ᵐ[P]
      fun ω => C ω * (W x ω i j * W y ω k l) := by
    filter_upwards [sepChaos_band_eq_mul_inv_ae hd hX hK hk₁ β hE hst x,
      sepChaos_band_eq_mul_inv_ae hd hX hK hk₁ β hE hst y] with ω hx hy
    rw [hx, hy]
  have hne' : c • x ≠ c • y := by
    intro h
    exact hxy ((smul_right_injective _ (Real.exp_ne_zero _)) h)
  have hc := abs_integral_radonCentered_entry_mul_le (hX := hR) (β := β)
    hd hS hΩ hne hk hk₁ (t - s) hne' i j k l
  refine ⟨hI.congr he.symm, ?_⟩
  dsimp only
  rw [integral_congr_ae he, heq, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hn : ‖c • x - c • y‖ = Real.exp (s : ℝ) * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (show 0 ≤ c from (Real.exp_pos _).le)]
  rw [hn] at hc
  exact hc

end MatrixChaos.Separable
