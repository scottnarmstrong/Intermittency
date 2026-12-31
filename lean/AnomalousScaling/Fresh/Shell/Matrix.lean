module

public import AnomalousScaling.Prelim.Shell.Solution
public import AnomalousScaling.Prelim.ShellLocal.Interior
public import Algsuperdiff.Assumptions.ShellField.Actions
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.Shell.PointValue
import Homogenization.Sobolev.Foundations.H10Graph
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The one-shell matrix

AZ, `06-fresh.tex:10–14`: for a shell field `j`, a nonempty bounded open set `U` and `x ∈ U`,
`Ψ_U(x) ξ = ∇F(U, 0, j ξ; I)(x)`. The matrix of shell `k` of the environment `ω` is
`oneShellMatrix hU (ω k)`. The pointwise values are those of the continuous representative of
the gradient, given by the interior estimate for `-Δu = ∇·(j ξ)`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.Prelim.ShellLocal
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} {U : Set (Vec d)}

/-- The identity coefficient is uniformly elliptic. -/
theorem isUniformlyElliptic_one (U : Set (Vec d)) : IsUniformlyElliptic U (fun _ ↦ 1) := by
  simpa only [one_smul] using AnomalousScaling.const_isUniformlyElliptic (σ := 1) one_pos U

/-- The forcing `x ↦ j(x) ξ` is continuous. -/
theorem continuous_oneShellForcing (j : ShellField d) (ξ : Vec d) :
    Continuous fun x ↦ matVecMul (j x) ξ := by
  refine continuous_pi fun i ↦ ?_
  unfold matVecMul
  exact continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp j.1.1.continuous)).mul continuous_const

theorem memVectorL2_oneShellForcing (hU : Bornology.IsBounded U) (j : ShellField d)
    (ξ : Vec d) : MemVectorL2 U (fun x ↦ matVecMul (j x) ξ) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hc := continuous_oneShellForcing j ξ
  obtain ⟨B, hB⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B
    (ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet hB))

/-- The forcing `j ξ` as an element of `L²(U)`. -/
@[expose] noncomputable def oneShellForcing (hU : Bornology.IsBounded U) (j : ShellField d)
    (ξ : Vec d) : HilbertVectorL2 U :=
  toHilbertVectorL2OfVecField (memVectorL2_oneShellForcing hU j ξ)

theorem coeFn_oneShellForcing (hU : Bornology.IsBounded U) (j : ShellField d) (ξ : Vec d) :
    oneShellForcing hU j ξ =ᵐ[volume.restrict U]
      fun x ↦ HilbertVec.ofVec (matVecMul (j x) ξ) :=
  coeFn_toHilbertVectorL2OfVecField _

variable [NeZero d]

/-- The gradient of `F(U, 0, j ξ; I)` in `L²(U)`. -/
@[expose] noncomputable def oneShellGrad (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) : HilbertVectorL2 U :=
  ZeroTraceSobolev.gradient (solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ)))

/-- `∇F(U, 0, j ξ; I)` is the `L²` gradient, for any representative of the forcing. -/
theorem solutionGrad_oneShell_ae (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (aId : IsUniformlyElliptic U (fun _ ↦ 1)) (j : ShellField d) (ξ : Vec d) (f : VectorL2 U)
    (hf : f =ᵐ[volume.restrict U] fun x ↦ matVecMul (j x) ξ) :
    solutionGrad U hU (fun _ ↦ 1) aId 0 f =ᵐ[volume.restrict U]
      fun x ↦ (oneShellGrad hU j ξ x).toVec := by
  have he : f = hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ) := by
    refine Lp.ext ?_
    filter_upwards [hf, coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ),
      coeFn_oneShellForcing hU.2.1 j ξ] with x h1 h2 h3
    rw [h1, h2, h3, HilbertVec.toVec_ofVec]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellGrad hU j ξ)] with x hx
  rw [← hx, he]
  exact zero_add _

/-- The gradient is a continuous linear function of the forcing, hence linear in `ξ`. -/
private theorem exists_oneShellGrad_linear (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) :
    ∃ L : Vec d →ₗ[ℝ] HilbertVectorL2 U, ∀ ξ, L ξ = oneShellGrad hU j ξ := by
  obtain ⟨T, _, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  have hadd (ξ η : Vec d) : oneShellForcing hU.2.1 j (ξ + η) =
      oneShellForcing hU.2.1 j ξ + oneShellForcing hU.2.1 j η := by
    refine Lp.ext ?_
    filter_upwards [coeFn_oneShellForcing hU.2.1 j (ξ + η), coeFn_oneShellForcing hU.2.1 j ξ,
      coeFn_oneShellForcing hU.2.1 j η,
      Lp.coeFn_add (oneShellForcing hU.2.1 j ξ) (oneShellForcing hU.2.1 j η)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    exact congrArg HilbertVec.ofVec (Matrix.mulVec_add (j x) ξ η)
  have hsmul (c : ℝ) (ξ : Vec d) : oneShellForcing hU.2.1 j (c • ξ) =
      c • oneShellForcing hU.2.1 j ξ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_oneShellForcing hU.2.1 j (c • ξ), coeFn_oneShellForcing hU.2.1 j ξ,
      Lp.coeFn_smul c (oneShellForcing hU.2.1 j ξ)] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2]
    exact congrArg HilbertVec.ofVec (Matrix.mulVec_smul (j x) c ξ)
  have he (ξ : Vec d) : oneShellGrad hU j ξ = T (oneShellForcing hU.2.1 j ξ) := (hT _).symm
  refine ⟨{ toFun := oneShellGrad hU j, map_add' := fun ξ η ↦ ?_, map_smul' := fun c ξ ↦ ?_ },
    fun _ ↦ rfl⟩
  · simp only [he, hadd, map_add]
  · simp only [he, hsmul, map_smul, RingHom.id_apply]

/-- `∇·(j ξ)`, extended by zero outside `U`. -/
@[expose] noncomputable def oneShellDiv (U : Set (Vec d)) (j : ShellField d) (ξ : Vec d) :
    Vec d → ℝ :=
  U.indicator fun x ↦ ∑ i, fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i)

omit [NeZero d] in
theorem contDiff_oneShellForcing_apply (j : ShellField d) (ξ : Vec d) (i : Fin d) :
    ContDiff ℝ 2 fun x ↦ matVecMul (j x) ξ i := by
  have h (k : Fin d) : ContDiff ℝ 2 fun x ↦ j x i k := by
    let L : Mat d →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i k
    exact L.toContinuousLinearMap.contDiff.comp j.contDiff_two
  unfold matVecMul
  exact ContDiff.sum fun k _ ↦ (h k).mul contDiff_const

/-- The `H¹(U)` representative of `F(U, 0, j ξ; I)` and its weak Poisson equation. -/
theorem exists_oneShell_poisson (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) :
    ∃ (u : H1Function U) (B : ℝ),
      (u.grad =ᵐ[volume.restrict U] fun x ↦ (oneShellGrad hU j ξ x).toVec) ∧
      WeakPoissonEquationOn U u (oneShellDiv U j ξ) ∧
      Measurable (oneShellDiv U j ξ) ∧ ∀ x, |oneShellDiv U j ξ x| ≤ B := by
  set w := solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ)) with hw
  have hmem : (ZeroTraceSobolev.toL2 w, ZeroTraceSobolev.gradient w) ∈
      h1GraphClosedSubmodule (U := U) :=
    h10GraphClosedSubmodule_le_h1GraphClosedSubmodule (U := U) w.2
  have hv : MemLp (⇑(ZeroTraceSobolev.toL2 w)) 2 (volume.restrict U) := Lp.memLp _
  have hG : MemVectorL2 U fun x ↦ (ZeroTraceSobolev.gradient w x).toVec :=
    (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))).ae_eq
      (coeFn_hilbertVectorL2ToVectorL2 _)
  have h1 : toScalarL2 hv = ZeroTraceSobolev.toL2 w := Lp.toLp_coeFn _ hv
  have h2 : toHilbertVectorL2OfVecField hG = ZeroTraceSobolev.gradient w :=
    Lp.ext ((coeFn_toHilbertVectorL2OfVecField hG).trans
      (.of_forall fun x ↦ HilbertVec.ofVec_toVec _))
  obtain ⟨u, _, hug⟩ :=
    exists_h1Function_of_toScalarL2_toHilbertVectorL2OfVecField_mem_h1GraphClosedSubmodule
      hv hG (by rw [h1, h2]; exact hmem)
  have hc : Continuous fun x ↦ ∑ i, fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i) :=
    continuous_finsetSum _ fun i _ ↦
      ((contDiff_oneShellForcing_apply j ξ i).continuous_fderiv two_ne_zero).clm_apply
        continuous_const
  obtain ⟨B, hB⟩ := hU.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨u, max B 0, by rw [hug]; exact .rfl, ?_, hc.measurable.indicator hU.1.measurableSet,
    fun x ↦ ?_⟩
  swap
  · by_cases hx : x ∈ U
    · rw [oneShellDiv, Set.indicator_of_mem hx]
      exact (hB x (subset_closure hx)).trans (le_max_left _ _)
    · rw [oneShellDiv, Set.indicator_of_notMem hx, abs_zero]
      exact le_max_right _ _
  intro φ hφ hcomp hsub
  let ψ : H10Function U := H10Function.ofContDiff hU.1 hφ hcomp hsub
  have htest := (eq_solution_iff U hU _ (isUniformlyElliptic_one U) 0 _ w).1 hw
    (ZeroTraceSobolev.ofH10Function ψ)
  have hψ : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (ZeroTraceSobolev.ofH10Function ψ)) =ᵐ[volume.restrict U] euclideanGradient φ := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 ψ.toH1Function.gradToHilbertVectorL2,
      ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h3 h4
    rw [h3, h4]
    rfl
  have hl : ∫ x in U, vecDot (u.grad x) (euclideanGradient φ x) =
      -∫ x in U, vecDot (matVecMul (j x) ξ) (euclideanGradient φ x) := by
    refine (Eq.trans ?_ htest).trans (congrArg Neg.neg ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hψ, coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)]
        with x h3 h4
      rw [h3, h4, hug, zero_add]
      exact congrArg (fun v ↦ vecDot v _) (Matrix.one_mulVec _).symm
    · refine integral_congr_ae ?_
      filter_upwards [hψ, coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j ξ),
        coeFn_oneShellForcing hU.2.1 j ξ] with x h3 h4 h5
      rw [h3, h4, h5, HilbertVec.toVec_ofVec]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ (i : Fin d) : Continuous fun x ↦ fderiv ℝ φ x (basisVec i) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF (i : Fin d) := contDiff_oneShellForcing_apply j ξ i
  have hdF (i : Fin d) : Continuous fun x ↦
      fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i) :=
    ((hF i).continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hi1 (i : Fin d) : Integrable fun x ↦ matVecMul (j x) ξ i * fderiv ℝ φ x (basisVec i) :=
    ((hF i).continuous.mul (hdφ i)).integrable_of_hasCompactSupport
      ((hcomp.fderiv_apply ℝ (basisVec i)).mul_left)
  have hi2 (i : Fin d) : Integrable fun x ↦
      fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i) * φ x :=
    ((hdF i).mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left
  have hibp (i : Fin d) : ∫ x, matVecMul (j x) ξ i * fderiv ℝ φ x (basisVec i) =
      -∫ x, fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i) * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi2 i) (hi1 i)
      (((hF i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left)
      (fun x _ ↦ (hF i).differentiable two_ne_zero x) (fun x _ ↦ hφ1.differentiable one_ne_zero x)
  have hz (x : Vec d) (hx : x ∉ U) : φ x = 0 ∧ euclideanGradient φ x = 0 := by
    have hx' : x ∉ tsupport φ := fun h ↦ hx (hsub h)
    refine ⟨image_eq_zero_of_notMem_tsupport hx', funext fun i ↦ ?_⟩
    change fderiv ℝ φ x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx']
    rfl
  rw [hl, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [(hz x hx).2]; simp [vecDot]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [(hz x hx).1, mul_zero])]
  have e1 : (∫ x, vecDot (matVecMul (j x) ξ) (euclideanGradient φ x)) =
      ∑ i, ∫ x, matVecMul (j x) ξ i * fderiv ℝ φ x (basisVec i) :=
    integral_finsetSum _ fun i _ ↦ hi1 i
  have e2 : (∫ x, oneShellDiv U j ξ x * φ x) =
      ∑ i, ∫ x, fderiv ℝ (fun y ↦ matVecMul (j y) ξ i) x (basisVec i) * φ x := by
    rw [← integral_finsetSum _ fun i _ ↦ hi2 i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    · simp only [oneShellDiv, Set.indicator_of_mem hx, Finset.sum_mul]
    · simp only [(hz x hx).1, mul_zero, Finset.sum_const_zero]
  rw [e1, e2, Finset.sum_congr rfl fun i _ ↦ hibp i, Finset.sum_neg_distrib, neg_neg]

/-- `∇F(U, 0, j ξ; I)` has a representative which is continuous on `U`. -/
private theorem exists_oneShell_continuousGrad
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (j : ShellField d) (ξ : Vec d) :
    ∃ G : Vec d → Vec d, ContinuousOn G U ∧
      G =ᵐ[volume.restrict U] fun x ↦ (oneShellGrad hU j ξ x).toVec := by
  obtain ⟨u, B, hu, heq, hg, hB⟩ := exists_oneShell_poisson hU j ξ
  have hne : Uᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hU.2.1)
  let r (x : Vec d) := Metric.infDist x Uᶜ / 2
  have hr (x : Vec d) (hx : x ∈ U) : 0 < r x ∧ Metric.closedBall x (r x) ⊆ U := by
    have hp : 0 < Metric.infDist x Uᶜ :=
      (hU.1.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h ↦ h hx)
    refine ⟨half_pos hp, fun y hy ↦ by_contra fun h ↦ ?_⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := x) (show y ∈ Uᶜ from h)
    rw [Metric.mem_closedBall, dist_comm] at hy
    change dist x y ≤ Metric.infDist x Uᶜ / 2 at hy
    linarith only [h1, hy, hp]
  refine ⟨fun x ↦ shellRep u (oneShellDiv U j ξ) (r x) x, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨h0, hb⟩ := hr x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_shellRep hU.1 u hg hB (half_pos h0)).continuousAt.congr ?_
    have hrc : Continuous r := (Metric.continuous_infDist_pt _).div_const 2
    filter_upwards [hrc.continuousAt.eventually (lt_mem_nhds (half_lt_self h0)),
      hU.1.mem_nhds hx] with y hy hyU
    exact (shellRep_eq_of_le hU.1 heq hg hB (half_pos h0) hy.le (hr y hyU).2).symm
  · have hae (n : ℕ) := ae_shellRep_eq_grad hU.1 heq hg hB
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hgu := (ae_restrict_iff' hU.1.measurableSet).1 hu
    refine (ae_restrict_iff' hU.1.measurableSet).2 ?_
    filter_upwards [ae_all_iff.2 hae, hgu] with x h hux hx
    obtain ⟨h0, hb⟩ := hr x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [shellRep_eq_of_le hU.1 heq hg hB hn0 hn.le hb,
      h n ((Metric.closedBall_subset_closedBall hn.le).trans hb), hux hx]

theorem existsUnique_oneShellMatrix (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) :
    ∃! G : Vec d → Mat d, (∀ x ∉ U, G x = 0) ∧
      ∀ ξ : Vec d, ContinuousOn (fun x ↦ matVecMul (G x) ξ) U ∧
        (fun x ↦ matVecMul (G x) ξ) =ᵐ[volume.restrict U]
          fun x ↦ (oneShellGrad hU j ξ x).toVec := by
  classical
  choose c hcc hce using fun k : Fin d ↦ exists_oneShell_continuousGrad hU j (basisVec k)
  let G (x : Vec d) : Mat d := if x ∈ U then Matrix.of (fun i k ↦ c k x i) else 0
  have hG (ξ : Vec d) (x : Vec d) (hx : x ∈ U) :
      matVecMul (G x) ξ = ∑ k, ξ k • c k x := by
    funext i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [G, ite_eq_left_of_eq_true _ _ (eq_true hx), Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul,
      mul_comm]
  obtain ⟨L, hL⟩ := exists_oneShellGrad_linear hU j
  have hGc (ξ : Vec d) : ContinuousOn (fun x ↦ matVecMul (G x) ξ) U :=
    (continuousOn_finsetSum Finset.univ fun k _ ↦ (hcc k).const_smul (ξ k)).congr (hG ξ)
  have hGae (ξ : Vec d) : (fun x ↦ matVecMul (G x) ξ) =ᵐ[volume.restrict U]
      fun x ↦ (oneShellGrad hU j ξ x).toVec := by
    have hξ : ξ = ∑ k, ξ k • basisVec k := by
      ext i
      simp [Finset.sum_apply, basisVec_apply]
    have hs : oneShellGrad hU j ξ = ∑ k, ξ k • oneShellGrad hU j (basisVec k) := by
      conv_lhs => rw [← hL, hξ, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hL]
    have h1 := coeFn_hilbertVectorL2ToVectorL2 (oneShellGrad hU j ξ)
    have h2 : hilbertVectorL2ToVectorL2 (oneShellGrad hU j ξ) =ᵐ[volume.restrict U]
        fun x ↦ ∑ k, ξ k • c k x := by
      rw [hs, map_sum]
      have h3 : ∀ᵐ x ∂volume.restrict U, ∀ k, hilbertVectorL2ToVectorL2
          (ξ k • oneShellGrad hU j (basisVec k)) x = ξ k • c k x := by
        refine ae_all_iff.2 fun k ↦ ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (ξ k)
          (hilbertVectorL2ToVectorL2 (oneShellGrad hU j (basisVec k))),
          coeFn_hilbertVectorL2ToVectorL2 (oneShellGrad hU j (basisVec k)), hce k] with x h4 h5 h6
        rw [h4, Pi.smul_apply, h5, h6]
      filter_upwards [h3, Lp.coeFn_finsetSum Finset.univ fun k ↦
        hilbertVectorL2ToVectorL2 (ξ k • oneShellGrad hU j (basisVec k))] with x h3 h4
      rw [h4, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ h3 k
    filter_upwards [h1, h2, ae_restrict_mem hU.1.measurableSet] with x h1 h2 hx
    rw [hG ξ x hx, ← h2, h1]
  refine ⟨G, ⟨fun x hx ↦ ite_eq_right_of_eq_false _ _ (eq_false hx), fun ξ ↦ ⟨hGc ξ, hGae ξ⟩⟩, ?_⟩
  rintro H ⟨h0, hH⟩
  funext x
  by_cases hx : x ∈ U
  · refine Matrix.ext_of_mulVec_single fun k ↦ ?_
    exact Measure.eqOn_open_of_ae_eq ((hH (Pi.single k 1)).2.trans (hGae (Pi.single k 1)).symm) hU.1
      (hH _).1 (hGc _) hx
  · rw [h0 x hx]
    exact (ite_eq_right_of_eq_false _ _ (eq_false hx)).symm

/-- AZ `06-fresh.tex:10–14`: the one-shell matrix `Ψ_U` of the shell field `j`
(zero outside `U`). -/
@[expose] noncomputable def oneShellMatrix (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) : Vec d → Mat d :=
  Classical.choose (existsUnique_oneShellMatrix hU j)

theorem continuousOn_oneShellMatrix_mulVec (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) :
    ContinuousOn (fun x ↦ matVecMul (oneShellMatrix hU j x) ξ) U :=
  ((Classical.choose_spec (existsUnique_oneShellMatrix hU j)).1.2 ξ).1

theorem oneShellMatrix_mulVec_ae (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) :
    (fun x ↦ matVecMul (oneShellMatrix hU j x) ξ) =ᵐ[volume.restrict U]
      fun x ↦ (oneShellGrad hU j ξ x).toVec :=
  ((Classical.choose_spec (existsUnique_oneShellMatrix hU j)).1.2 ξ).2

/-- The characterization of `Ψ_U ξ`: it is the continuous representative on `U` of
`∇F(U, 0, j ξ; I)`. -/
theorem oneShellMatrix_mulVec_eqOn (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (ξ : Vec d) {G : Vec d → Vec d} (hG : ContinuousOn G U)
    (hGe : G =ᵐ[volume.restrict U] fun x ↦ (oneShellGrad hU j ξ x).toVec) :
    Set.EqOn (fun x ↦ matVecMul (oneShellMatrix hU j x) ξ) G U :=
  Measure.eqOn_open_of_ae_eq ((oneShellMatrix_mulVec_ae hU j ξ).trans hGe.symm) hU.1
    (continuousOn_oneShellMatrix_mulVec hU j ξ) hG

theorem continuousOn_oneShellMatrix_apply (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (i k : Fin d) : ContinuousOn (fun x ↦ oneShellMatrix hU j x i k) U := by
  refine ((continuous_apply i).comp_continuousOn
    (continuousOn_oneShellMatrix_mulVec hU j (Pi.single k 1))).congr fun x _ ↦ ?_
  change _ = (oneShellMatrix hU j x).mulVec (Pi.single k 1) i
  rw [Matrix.mulVec_single_one]
  rfl

/-- The entries of `Ψ_U` are square integrable on `U`. -/
theorem memLp_oneShellMatrix (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (i k : Fin d) :
    MemLp (fun x ↦ oneShellMatrix hU j x i k) 2 (volume.restrict U) := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
    (Lp.memLp (hilbertVectorL2ToVectorL2 (oneShellGrad hU j (Pi.single k 1))))
  refine h.ae_eq ?_
  filter_upwards [oneShellMatrix_mulVec_ae hU j (Pi.single k 1),
    coeFn_hilbertVectorL2ToVectorL2 (oneShellGrad hU j (Pi.single k 1))] with x h1 h2
  change (hilbertVectorL2ToVectorL2 (oneShellGrad hU j (Pi.single k 1)) x) i = _
  rw [h2, ← h1]
  change (oneShellMatrix hU j x).mulVec (Pi.single k 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- `Ψ_U` changes sign with the shell. -/
theorem oneShellMatrix_negate (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (j : ShellField d) (x : Vec d) :
    oneShellMatrix hU (ShellField.negate j) x = -oneShellMatrix hU j x := by
  obtain ⟨T, _, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one U)
  have hf (ξ : Vec d) : oneShellForcing hU.2.1 (ShellField.negate j) ξ =
      -oneShellForcing hU.2.1 j ξ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_oneShellForcing hU.2.1 (ShellField.negate j) ξ,
      coeFn_oneShellForcing hU.2.1 j ξ, Lp.coeFn_neg (oneShellForcing hU.2.1 j ξ)] with y h1 h2 h3
    rw [h1, h3, Pi.neg_apply, h2, ShellField.negate_apply, neg_matVecMul]
    rfl
  have hg (ξ : Vec d) : oneShellGrad hU (ShellField.negate j) ξ = -oneShellGrad hU j ξ := by
    have h (i : ShellField d) : oneShellGrad hU i ξ = T (oneShellForcing hU.2.1 i ξ) := (hT _).symm
    rw [h, h, hf, map_neg]
  have h : oneShellMatrix hU (ShellField.negate j) = fun y ↦ -oneShellMatrix hU j y := by
    refine ((Classical.choose_spec (existsUnique_oneShellMatrix hU _)).2 _
      ⟨fun y hy ↦ ?_, fun ξ ↦ ?_⟩).symm
    · rw [oneShellMatrix, (Classical.choose_spec (existsUnique_oneShellMatrix hU j)).1.1 y hy,
        neg_zero]
    · simp only [neg_matVecMul]
      refine ⟨(continuousOn_oneShellMatrix_mulVec hU j ξ).neg, ?_⟩
      rw [hg]
      filter_upwards [oneShellMatrix_mulVec_ae hU j ξ, Lp.coeFn_neg (oneShellGrad hU j ξ)]
        with y h1 h2
      rw [h1, h2]
      rfl
  exact congrFun h x

/-- `Ψ_U(x)` is a measurable function of the shell. -/
theorem measurable_oneShellMatrix (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {x : Vec d} (hx : x ∈ U) (i k : Fin d) :
    Measurable fun j : ShellField d ↦ oneShellMatrix hU j x i k := by
  have hF : Measurable (Function.uncurry fun (j : ShellField d) (y : Vec d) ↦
      HilbertVec.ofVec (matVecMul (j y) (Pi.single k 1))) := by
    have hc : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
    have h : Continuous fun p : ShellField d × Vec d ↦ matVecMul (p.1 p.2) (Pi.single k 1) :=
      Continuous.matrix_mulVec hc continuous_const
    exact ((HilbertVec.ofVecL d).continuous.comp h).measurable
  have h := AnomalousScaling.Prelim.Shell.measurable_solutionGrad_id_continuous_eval hU
    (isUniformlyElliptic_one U) _ hF (fun j ↦ oneShellForcing hU.2.1 j (Pi.single k 1))
    (fun j ↦ coeFn_oneShellForcing hU.2.1 j _)
    (fun j y ↦ matVecMul (oneShellMatrix hU j y) (Pi.single k 1))
    (fun j ↦ continuousOn_oneShellMatrix_mulVec hU j _)
    (fun j ↦ (oneShellMatrix_mulVec_ae hU j _).trans
      (solutionGrad_oneShell_ae hU (isUniformlyElliptic_one U) j _ _ (by
        filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 j (Pi.single k 1)),
          coeFn_oneShellForcing hU.2.1 j (Pi.single k 1)] with y h1 h2
        rw [h1, h2, HilbertVec.toVec_ofVec])).symm) x hx
  have he : (fun j : ShellField d ↦ oneShellMatrix hU j x i k) =
      fun j ↦ matVecMul (oneShellMatrix hU j x) (Pi.single k 1) i := by
    funext j
    change _ = (oneShellMatrix hU j x).mulVec (Pi.single k 1) i
    rw [Matrix.mulVec_single_one]
    rfl
  rw [he]
  exact (measurable_pi_apply i).comp h

end AnomalousScaling.Fresh
