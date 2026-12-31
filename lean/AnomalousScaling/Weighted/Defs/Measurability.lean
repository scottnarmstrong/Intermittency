module

public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity

/-!
# Measurability of the affine observables

AZ `sections/08-weighted.tex:21`: the observables of a window are measurable by the convention of
§5.1 (`sections/05-preliminaries.tex:29`). They depend on the field only on `W_V`. In the uniform
topology on continuous fields with symmetric part `ν Id` the Dirichlet solutions are continuous,
so `S°`, `χ` and `S^rob` are lower semicontinuous; `𝖰_V` is a function of the cell matrices.

The statements hold for every `σ`-algebra which makes the field on `closure W_V` measurable.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-! ### Locality in the field -/

private theorem wtElliptic_congr {U : Set (Vec d)} (hU : MeasurableSet U) {a b : CoeffField d}
    (hab : Set.EqOn a b U) (h : IsUniformlyElliptic U a) : IsUniformlyElliptic U b := by
  have hae : ∀ᵐ x ∂volume.restrict U, a x = b x := ae_restrict_of_forall_mem hU hab
  refine ⟨fun i j ↦ (h.1 i j).ae_eq (hae.mono fun x hx ↦ by simp only [hx]), ?_⟩
  obtain ⟨lam, hlam, hco⟩ := h.2
  exact ⟨lam, hlam, by filter_upwards [hae, hco] with x hx h' ζ; exact hx ▸ h' ζ⟩

private theorem wtSolution_congr [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a b : CoeffField d}
    (hab : Set.EqOn a b U) (ha : IsUniformlyElliptic U a) (hb : IsUniformlyElliptic U b)
    (ξ : Vec d) (g : VectorL2 U) :
    solutionZeroTrace U hU a ha ξ g = solutionZeroTrace U hU b hb ξ g := by
  refine (eq_solution_iff U hU b hb ξ g _).2 fun v ↦ ?_
  rw [← (eq_solution_iff U hU a ha ξ g _).1 rfl v]
  exact setIntegral_congr_fun hU.1.measurableSet fun x hx ↦ by simp only [hab hx]

private theorem wtAffine_congr [NeZero d] (n : ℤ) (e' : Vec d) (p : ℝ) (V : Window d)
    {a b : CoeffField d} (hab : Set.EqOn a b V.carrier) :
    affineObservable n e' p V a = affineObservable n e' p V b := by
  have hU := isDomain_window V
  have hm : MeasurableSet V.carrier := hU.1.measurableSet
  refine iSup_congr_Prop ⟨wtElliptic_congr hm hab, wtElliptic_congr hm hab.symm⟩ fun hb ↦ ?_
  have ha := wtElliptic_congr hm hab.symm hb
  refine iSup_congr fun ξ ↦ iSup_congr fun _ ↦ ?_
  unfold solutionGrad
  rw [wtSolution_congr hU hab ha hb]

private theorem wtContinuous_gradient [NeZero d] {ν : ℝ} (hν : 0 < ν) {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) [CompactSpace (closure U)]
    (K : CoeffField d)
    (ha : ∀ b : SkewField ν (closure U), IsUniformlyElliptic U fun y ↦ skewExt b y + K y)
    (hell : ∀ b : SkewField ν (closure U), ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
      ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (skewExt b x + K x) ζ))
    (ξ : Vec d) :
    Continuous fun b : SkewField ν (closure U) ↦
      ZeroTraceSobolev.gradient (solutionZeroTrace U hU _ (ha b) ξ 0) := by
  refine continuous_iff_continuousAt.2 fun b ↦
    tendsto_solutionZeroTrace_gradient hU ha (ha b) hν hell ?_ ξ 0
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds b (half_pos hε)] with c hc x _
  rw [dist_add_right, dist_comm]
  refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i ↦
    (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_) ((Metric.mem_ball.1 hc).trans (half_lt_self hε))
  exact abs_skewExt_sub_le c b x i j

/-! ### The affine observable, the defect and the robust affine observable -/

/-- Adding a continuous skew field `K` to a field with symmetric part `ν Id`. -/
private theorem wtElliptic_add {ν : ℝ} (hν : 0 < ν) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) [CompactSpace (closure U)] {K : CoeffField d}
    (hKc : ∀ i j, ContinuousOn (fun y ↦ K y i j) (closure U))
    (hKs : ∀ y ∈ closure U, ∀ i j, K y i j + K y j i = 0) (b : SkewField ν (closure U)) :
    IsUniformlyElliptic U (fun y ↦ skewExt b y + K y) ∧
      ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (skewExt b x + K x) ζ) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hell : ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
      ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (skewExt b x + K x) ζ) := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx ζ
    refine (vecDot_matVecMul_of_add_swap (fun i j ↦ ?_) ζ).ge
    simp only [Matrix.add_apply]
    rw [add_add_add_comm, skewExt_add_swap, hKs x (subset_closure hx), add_zero]
  refine ⟨⟨fun i j ↦ ?_, ν, hν, hell⟩, hell⟩
  obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn (hKc i j)
  have hK : MemLp (fun y ↦ K y i j) ⊤ (volume.restrict U) :=
    MemLp.of_bound (((hKc i j).mono subset_closure).aestronglyMeasurable hUo.measurableSet) C
      (by filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
          exact hC y (subset_closure hy))
  exact ((isUniformlyElliptic_skewExt hν isClosed_closure.measurableSet b hUb).1 i j).add hK

private theorem wtLSC_affine [NeZero d] {ν : ℝ} (hν : 0 < ν) {n : ℤ} {e' : Vec d} {p : ℝ}
    {V : Window d} (hn : n + 2 ≤ V.scale) (hp : 0 ≤ p) [CompactSpace (closure V.carrier)]
    {K : CoeffField d} (hKc : ∀ i j, ContinuousOn (fun y ↦ K y i j) (closure V.carrier))
    (hKs : ∀ y ∈ closure V.carrier, ∀ i j, K y i j + K y j i = 0) :
    LowerSemicontinuous fun b : SkewField ν (closure V.carrier) ↦
      affineObservable n e' p V fun y ↦ skewExt b y + K y := by
  have hU := isDomain_window V
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have h := wtElliptic_add hν (U := V.carrier) hU.1 hU.2.1 hKc hKs
  simp only [fun b ↦ affineObservable_eq n e' p (h b).1]
  refine lowerSemicontinuous_iSup fun ξ ↦ lowerSemicontinuous_iSup fun _ ↦
    (ENNReal.continuous_ofReal.comp ?_).lowerSemicontinuous
  let X : HilbertVectorL2 V.carrier := Lp.const 2 _ (HilbertVec.ofVec ξ)
  have hG := (continuous_windowCellMoment hn e' hp).comp
    ((continuous_const (y := X)).add (wtContinuous_gradient hν hU K (fun b ↦ (h b).1)
      (fun b ↦ (h b).2) ξ))
  refine hG.congr fun b ↦ windowCellMoment_congr_ae hn e' p ?_
  set w := ZeroTraceSobolev.gradient (solutionZeroTrace V.carrier hU _ (h b).1 ξ 0) with hw
  filter_upwards [Lp.coeFn_add X w, Lp.coeFn_const (p := 2) (volume.restrict V.carrier)
    (HilbertVec.ofVec ξ), coeFn_hilbertVectorL2ToVectorL2 w] with x h1 h2 h3
  change ((X + w) x).toVec = ξ + hilbertVectorL2ToVectorL2 w x
  rw [h1, Pi.add_apply, h2, h3]
  rfl

/-- `S°_V` is measurable. -/
theorem measurable_affineObservable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ}
    (hν : 0 < ν) {n : ℤ} (e' : Vec d) {p : ℝ} {V : Window d} (hn : n + 2 ≤ V.scale) (hp : 0 ≤ p)
    {A : Ω → CoeffField d} (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure V.carrier, ∀ i j, Measurable fun ω ↦ A ω x i j) :
    Measurable fun ω ↦ affineObservable n e' p V (A ω) := by
  refine measurable_of_lowerSemicontinuous_skew (isDomain_window V).2.1 hAc hAs hAm _
    (fun a b hab ↦ wtAffine_congr n e' p V hab) ?_
  intro
  have h := wtLSC_affine (ν := ν) hν (e' := e') hn hp (K := 0)
    (fun i j ↦ continuousOn_const) fun y _ i j ↦ add_zero 0
  simpa only [Pi.zero_apply, add_zero] using h

/-- `S^rob_w` is measurable for every `σ`-algebra which makes `a_{l_w}` on `closure W_w`
measurable. -/
theorem measurable_robustObservable [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)}
    {ν : ℝ} (hν : 0 < ν) (γ θ₁ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} {w : Window d}
    (hn : n + 2 ≤ w.scale) (hp : 0 ≤ p)
    (hm : ∀ x ∈ closure w.carrier, ∀ i j, Measurable fun ω ↦ coeffField ν w.scale ω x i j) :
    Measurable fun ω ↦ robustObservable ν γ θ₁ n e' p w ω := by
  have hU := isDomain_window w
  have hsub : closure w.carrier ⊆ w.nbhd (rhoC d + 3) := by
    refine (closure_carrier_subset_nbhd_one w).trans fun x ⟨y, hy, h⟩ ↦ ⟨y, hy, h.trans_le ?_⟩
    have : (1 : ℝ) ≤ rhoC d + 3 := by
      have : (0 : ℝ) ≤ rhoC d := by unfold rhoC rho2; positivity
      linarith only [this]
    gcongr
  refine measurable_of_lowerSemicontinuous_skew hU.2.1 (A := fun ω ↦ coeffField ν w.scale ω)
    (fun ω ↦ (continuous_coeffField ν w.scale ω).matrix_elem)
    (fun ω ↦ coeffField_add_swap ν w.scale ω) hm
    (fun a ↦ ⨆ K ∈ w.perturbations γ (2 * θ₁), affineObservable n e' p w fun y ↦ a y + K y)
    (fun a b hab ↦ iSup_congr fun K ↦ iSup_congr fun _ ↦ wtAffine_congr n e' p w fun y hy ↦ by
      simp only [hab hy]) ?_
  intro
  refine lowerSemicontinuous_iSup fun K ↦ lowerSemicontinuous_iSup fun hK ↦
    wtLSC_affine hν hn hp (fun i j y hy ↦ ?_) fun y hy i j ↦ ?_
  · exact (((continuous_id.matrix_elem i j).continuousAt).comp
      (hK.1 y (hsub hy)).continuousAt).continuousWithinAt
  · have h : K y i j = -K y j i := congrFun (congrFun (hK.2.1 y (hsub hy)) j) i
    rw [h, neg_add_cancel]

/-- `S^{°♭}_w` is measurable. -/
theorem measurable_flatAffineObservable [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)}
    {ν : ℝ} (hν : 0 < ν) {n : ℤ} (e' : Vec d) {p : ℝ} {top : ℤ} {w : Window d}
    (hn : n + 2 ≤ w.scale) (hp : 0 ≤ p)
    (hm : ∀ l ∈ Finset.Icc w.scale top, ∀ x ∈ closure w.carrier, ∀ i j,
      Measurable fun ω ↦ coeffField ν l ω x i j) :
    Measurable fun ω ↦ flatAffineObservable ν n e' p top w ω := by
  simp only [flatAffineObservable, Finset.sup_eq_iSup]
  exact .iSup fun l ↦ .iSup fun hl ↦ measurable_affineObservable hν e' hn hp
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem)
    (fun ω ↦ coeffField_add_swap ν l ω) (hm l hl)

/-! ### The cell moment of the cell matrices -/

/-- `𝖰_V` is measurable for every `σ`-algebra which makes `a_l` on the closed cube measurable. -/
theorem measurable_windowCellMatrixMoment [NeZero d]
    {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    (z : Fin d → ℤ) (e' : Vec d) {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ x ∈ closure (cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) l), ∀ i j,
      Measurable fun ω ↦ coeffField ν l ω x i j) :
    Measurable fun ω ↦ windowCellMatrixMoment hν hl z e' p ω := by
  have hfin : {z' : Fin d → ℤ | z' - z ∈ cellIndex d n (l - 2)}.Finite :=
    (finite_cellIndex_window (d := d) (show n ≤ l - 2 by lia)).preimage
      (sub_left_injective.injOn)
  have := hfin.fintype
  simp only [windowCellMatrixMoment, finsum_eq_sum_of_fintype]
  refine (Finset.measurable_sum _ fun y _ ↦ ?_).div_const _
  refine (Real.continuous_rpow_const hp).measurable.comp ?_
  have hQ : Measurable fun ω ↦ matVecMul (matTranspose (cellMatrix hν hl y.2 ω)) e' :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_cellMatrix_of hν hl y.2 hm j i).mul_const _
  exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable.comp hQ

end AnomalousScaling.Weighted
