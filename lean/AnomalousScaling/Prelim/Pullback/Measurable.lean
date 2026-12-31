module

public import AnomalousScaling.Prelim.Pullback.Field
public import AnomalousScaling.Model.Core.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import Homogenization.Ambient.CoefficientFieldHilbert

/-!
# Measurability of solutions and cell matrices

AZ §5.1, the measurability convention (`sections/05-preliminaries.tex:29`): solutions depend
continuously on the field in the uniform topology at fixed `ν > 0`. Hence the solution, the
averages of its gradient, the cell matrices and the inner matrix are measurable; the cell and
inner matrices of a cube `V` of scale `l` are `𝓕_{≤l}(closure V)`-measurable
(Lemma `l.pre.pullback`(c)).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Filter
open scoped Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem memLp_grad_coord {U : Set (Vec d)} (w : ZeroTraceSobolev U) (i : Fin d) :
    MemLp (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x i) 2
      (volume.restrict U) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)))

/-- The `H¹` norm of a zero-trace element is controlled by the `L²` norm of its gradient. -/
private theorem exists_norm_le_norm_gradient [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
    ∃ C : ℝ, ∀ w : ZeroTraceSobolev U, ‖w‖ ≤ C * ‖ZeroTraceSobolev.gradient w‖ := by
  obtain ⟨C, hC, hp⟩ := Model.exists_poincare_zeroTraceSobolev hU.1 hU.2.1
  refine ⟨Real.sqrt (C ^ 2 + 1), fun w ↦ (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_⟩
  have hv := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hp w)
  rw [mul_pow, Real.sq_sqrt (by positivity), ZeroTraceSobolev.norm_sq_eq]
  rw [mul_pow] at hv
  linarith only [hv]

/-- **Solutions depend continuously on the field** in the uniform topology at fixed `ν > 0`. -/
private theorem continuous_solutionZeroTrace_skewExt [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    [CompactSpace (closure U)]
    (ha : ∀ b : SkewField ν (closure U), IsUniformlyElliptic U (skewExt b))
    (ξ : Vec d) (g : VectorL2 U) :
    Continuous fun b : SkewField ν (closure U) ↦ solutionZeroTrace U hU (skewExt b) (ha b) ξ g := by
  obtain ⟨C, hP⟩ := exists_norm_le_norm_gradient hU
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  have hunif : TendstoUniformlyOn (fun c : SkewField ν (closure U) ↦ skewExt c) (skewExt b)
      (𝓝 b) U := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds b hε] with c hc x _
    rw [dist_comm]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i ↦
      (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_) (Metric.mem_ball.1 hc)
    exact abs_skewExt_sub_le c b x i j
  have h := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_solutionZeroTrace_gradient hU ha (ha b) hν
    (fun c ↦ ae_of_all _ fun x ζ ↦
      (vecDot_matVecMul_of_add_swap (skewExt_add_swap c x) ζ).ge) hunif ξ g)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun c ↦ (hP _).trans_eq (by rw [map_sub])) ?_)
  simpa only [mul_zero] using h.const_mul C

section Families

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ} {U : Set (Vec d)}
  {A : Ω → CoeffField d}

/-- The solution is measurable along a measurable family of continuous fields with symmetric part
`ν I`. -/
theorem stronglyMeasurable_solutionZeroTrace (hν : 0 < ν)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j)
    (ha : ∀ ω, IsUniformlyElliptic U (A ω)) (ξ : Vec d) (g : VectorL2 U) :
    StronglyMeasurable fun ω ↦ solutionZeroTrace U hU (A ω) (ha ω) ξ g := by
  classical
  let Φ : CoeffField d → ZeroTraceSobolev U := fun a ↦
    if h : IsUniformlyElliptic U a then solutionZeroTrace U hU a h ξ g else 0
  have hΦ : ∀ a (h : IsUniformlyElliptic U a), Φ a = solutionZeroTrace U hU a h ξ g :=
    fun a h ↦ dite_eq_left h
  have hcongr : ∀ a b : CoeffField d, Set.EqOn a b U →
      IsUniformlyElliptic U a → IsUniformlyElliptic U b := by
    intro a b hab h
    have hae : ∀ᵐ x ∂volume.restrict U, a x = b x :=
      ae_restrict_of_forall_mem hU.1.measurableSet hab
    refine ⟨fun i j ↦ (h.1 i j).ae_eq (hae.mono fun x hx ↦ by simp only [hx]), ?_⟩
    obtain ⟨lam, hlam, hco⟩ := h.2
    exact ⟨lam, hlam, by filter_upwards [hae, hco] with x hx h' ζ; exact hx ▸ h' ζ⟩
  have hlocal : ∀ a b : CoeffField d, Set.EqOn a b U → Φ a = Φ b := by
    intro a b hab
    by_cases h : IsUniformlyElliptic U a
    · have h' := hcongr a b hab h
      rw [hΦ a h, hΦ b h']
      refine (eq_solution_iff U hU b h' ξ g _).2 fun v ↦ ?_
      rw [← (eq_solution_iff U hU a h ξ g _).1 rfl v]
      exact setIntegral_congr_fun hU.1.measurableSet fun x hx ↦ by simp only [hab hx]
    · have h' : ¬IsUniformlyElliptic U b := fun h' ↦ h (hcongr b a hab.symm h')
      simp only [Φ, dite_eq_right h, dite_eq_right h']
  have hΦm := stronglyMeasurable_of_continuous_skew hU.2.1 hAc hAs hAm Φ hlocal (by
    intro
    have hb : ∀ b : SkewField ν (closure U), IsUniformlyElliptic U (skewExt b) := fun b ↦
      isUniformlyElliptic_skewExt hν isClosed_closure.measurableSet b hU.2.1
    exact (continuous_solutionZeroTrace_skewExt hν hU hb ξ g).congr fun b ↦ (hΦ _ (hb b)).symm)
  have h : (fun ω ↦ Φ (A ω)) = fun ω ↦ solutionZeroTrace U hU (A ω) (ha ω) ξ g :=
    funext fun ω ↦ hΦ _ (ha ω)
  exact h ▸ hΦm

/-- Averages of the gradient of the solution are measurable. -/
theorem measurable_volumeAverageVec_solutionGrad (hν : 0 < ν)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j)
    (ha : ∀ ω, IsUniformlyElliptic U (A ω)) (ξ : Vec d) (g : VectorL2 U) {S : Set (Vec d)}
    (hS : MeasurableSet S) (hSU : S ⊆ U) (i : Fin d) :
    Measurable fun ω ↦ volumeAverageVec S (solutionGrad U hU (A ω) (ha ω) ξ g) i := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hSfin : (volume.restrict U) S ≠ ⊤ := measure_ne_top _ _
  set χ : HilbertVectorL2 U :=
    indicatorConstLp 2 hS hSfin (HilbertVec.ofVec (basisVec i)) with hχ
  have hpair : ∀ w : ZeroTraceSobolev U,
      (∫ x in S, (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x) i) =
        (∫ _x in S, ξ i) + ⟪χ, ZeroTraceSobolev.gradient w⟫ := by
    intro w
    have hint : Integrable
        (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x i)
        (volume.restrict S) :=
      IntegrableOn.mono_set (s := S) (t := U) ((memLp_grad_coord w i).integrable one_le_two) hSU
    have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2
      ((measure_mono hSU).trans_lt hU.2.1.measure_lt_top).ne
    rw [hχ, L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ]
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hint]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU
      (coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))] with x hx
    rw [hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    simp [vecDot, basisVec_apply]
  have hw := stronglyMeasurable_solutionZeroTrace hν hU hAc hAs hAm ha ξ g
  have hcont : Continuous fun w : ZeroTraceSobolev U ↦
      (volume S).toReal⁻¹ * ((∫ _x in S, ξ i) + ⟪χ, ZeroTraceSobolev.gradient w⟫) := by
    fun_prop
  have h : (fun ω ↦ volumeAverageVec S (solutionGrad U hU (A ω) (ha ω) ξ g) i) =
      fun ω ↦ (volume S).toReal⁻¹ * ((∫ _x in S, ξ i) +
        ⟪χ, ZeroTraceSobolev.gradient (solutionZeroTrace U hU (A ω) (ha ω) ξ g)⟫) := by
    funext ω
    rw [← hpair]
    rfl
  rw [h]
  exact (hcont.comp_stronglyMeasurable hw).measurable

end Families

/-! ### Cell matrices and the inner matrix -/

/-- The average gradient over `S ⊆ x + □_l` of the solution in `x + □_l` is measurable for every
`σ`-algebra which makes `a_l(z)`, `z ∈ closure (x + □_l)`, measurable. -/
theorem measurable_cubeAverage_of [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ}
    (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (hm : ∀ z ∈ closure (cube x l), ∀ i j, Measurable fun ω ↦ coeffField ν l ω z i j)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSV : S ⊆ cube x l) (ξ : Vec d) (i : Fin d) :
    Measurable fun ω ↦ cubeAverage hν l x ω S ξ i :=
  measurable_volumeAverageVec_solutionGrad hν (cube_isDomain x l)
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem) (fun ω ↦ coeffField_add_swap ν l ω) hm
    (fun ω ↦ coeffField_isUniformlyElliptic hν l ω (cube_isDomain x l).2.1) ξ 0 hS hSV i

/-- Cell matrices are measurable for every `σ`-algebra which makes the field on the closed cube
measurable. -/
theorem measurable_cellMatrix_of [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ}
    (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l) {z z' : Fin d → ℤ}
    (hz : z' - z ∈ cellIndex d n (l - 2))
    (hm : ∀ w ∈ closure (cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) l), ∀ i j,
      Measurable fun ω ↦ coeffField ν l ω w i j) (i j : Fin d) :
    Measurable fun ω ↦ cellMatrix hν hl hz ω i j := by
  have h : (fun ω ↦ cellMatrix hν hl hz ω i j) = fun ω ↦
      cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω
        (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n) (basisVec j) i := by
    funext ω
    have h := (eq_cellMatrix_iff hν hl hz ω _).1 rfl (basisVec j)
    rw [← h]
    simp [matVecMul, basisVec_apply]
  rw [h]
  exact measurable_cubeAverage_of hν l _ hm (measurableSet_cube _ n) (cell_subset_cube hl hz) _ i

/-- The cell matrices are random variables. -/
theorem measurable_cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (i j : Fin d) :
    Measurable fun ω ↦ cellMatrix hν hl hz ω i j :=
  measurable_cellMatrix_of hν hl hz
    (fun w _ i j ↦ (measurable_apply_entry w i j).comp (measurable_coeffField ν l)) i j

/-- **`l.pre.pullback`(c)** for the cell matrices of `V`: they are
`𝓕_{≤l}(closure V)`-measurable. -/
theorem measurable_cellMatrix_sigmaLE [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν)
    {n l : ℤ} (hl : n + 2 ≤ l) {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2))
    (i j : Fin d) :
    Measurable[sigmaLE M l (closure (cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) l))]
      fun ω ↦ cellMatrix hν hl hz ω i j :=
  measurable_cellMatrix_of hν hl hz
    (fun _ hw i j ↦ measurable_coeffField_entry_sigmaLE M ν l hw i j) i j

/-- `Q_V` is measurable for any `σ`-algebra for which the field on `closure V` is. -/
theorem measurable_innerMatrix_of [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ}
    (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (hm : ∀ w ∈ closure (cube x l), ∀ i j, Measurable fun ω ↦ coeffField ν l ω w i j)
    (i j : Fin d) : Measurable fun ω ↦ innerMatrix hν l x ω i j := by
  have h : (fun ω ↦ innerMatrix hν l x ω i j) = fun ω ↦
      cubeAverage hν l x ω (cube x (l - 2)) (basisVec j) i := by
    funext ω
    have h := (eq_innerMatrix_iff hν l x ω _).1 rfl (basisVec j)
    rw [← h]
    simp [matVecMul, basisVec_apply]
  rw [h]
  exact measurable_cubeAverage_of hν l x hm (measurableSet_cube _ _) (cube_sub_two_subset x l) _ i

/-- The lattice cells of a cube are finitely many. -/
theorem finite_cellIndex (d : ℕ) (n k : ℤ) : (cellIndex d n k).Finite := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc
    (-⌈(3 : ℝ) ^ k / 3 ^ n⌉) ⌈(3 : ℝ) ^ k / 3 ^ n⌉).subset fun z hz i _ ↦ ?_
  have h := mem_openCubeSet_originCube_iff.1 hz i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hb : |(z i : ℝ)| ≤ (3 : ℝ) ^ k / 3 ^ n := by
    rw [le_div_iff₀ h3, ← abs_of_pos h3, ← abs_mul, mul_comm, abs_le]
    have h4 : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
    exact ⟨by linarith only [h.1, h4], by linarith only [h.2, h4]⟩
  have hc := abs_le.1 (hb.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩

end AnomalousScaling
