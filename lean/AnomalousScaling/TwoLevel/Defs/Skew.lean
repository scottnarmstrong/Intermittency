module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.QuantCutoffLowerH1
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# `(e.two.skew)`

AZ `sections/09-two-levels.tex:21-25`. For an antisymmetric matrix field `K ∈ C²` the field
`∇·K` is `DivergenceFormProcess.Decay.skewFieldDiv K`. It is divergence free and, weakly,
`∇·(K ∇φ) = ∇·((∇·K)(φ - c))` for every `φ ∈ H¹(U)` and every constant `c`.
-/

public section

open MeasureTheory Filter Homogenization
open DivergenceFormProcess.Decay
open scoped Manifold Topology

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U : Set (Vec d)} {K : Vec d → Mat d}

theorem contDiff_skewFieldDiv_apply (hK : ∀ i j, ContDiff ℝ 2 fun x ↦ K x i j) (j : Fin d) :
    ContDiff ℝ 1 fun x ↦ skewFieldDiv K x j := by
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((hK i j).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

/-- `∇·(∇·K) = 0` for an antisymmetric `K ∈ C²`. -/
theorem sum_deriv_skewFieldDiv_eq_zero (hK : ∀ i j, ContDiff ℝ 2 fun x ↦ K x i j)
    (hskew : ∀ x, matTranspose (K x) = -K x) (x : Vec d) :
    ∑ j, fderiv ℝ (fun y ↦ skewFieldDiv K y j) x (basisVec j) = 0 := by
  set H : Fin d → Fin d → Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
    fun i j ↦ fderiv ℝ (fderiv ℝ fun y ↦ K y i j) x with hH
  have hdiff (i j : Fin d) : DifferentiableAt ℝ (fderiv ℝ fun y ↦ K y i j) x :=
    (((hK i j).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hterm (j : Fin d) : fderiv ℝ (fun y ↦ skewFieldDiv K y j) x (basisVec j) =
      ∑ i, H i j (basisVec j) (basisVec i) := by
    have h : (fun y ↦ skewFieldDiv K y j) =
        fun y ↦ ∑ i, fderiv ℝ (fun z ↦ K z i j) y (basisVec i) := rfl
    rw [h, fderiv_fun_sum fun i _ ↦ (hdiff i j).clm_apply (differentiableAt_const _),
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply (hdiff i j) (differentiableAt_const _)]
    simp [hH]
  have hanti (i j : Fin d) : H j i = -H i j := by
    have h : (fun y ↦ K y j i) = fun y ↦ -K y i j := by
      funext y
      have := congrFun (congrFun (hskew y) i) j
      simpa [matTranspose] using this
    have h1 : fderiv ℝ (fun y ↦ K y j i) = -fderiv ℝ (fun y ↦ K y i j) := by
      funext y
      rw [h, fderiv_fun_neg]
      rfl
    simp only [hH, h1]
    exact fderiv_neg
  have hsymm (i j : Fin d) (v w : Vec d) : H i j v w = H i j w v :=
    ((hK i j).contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  simp only [hterm]
  have h : ∑ j, ∑ i, H i j (basisVec j) (basisVec i) =
      -∑ j, ∑ i, H i j (basisVec j) (basisVec i) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hanti i j, hsymm i j]
    rfl
  linarith only [h]

/-- A smooth compactly supported test function as an element of `H¹₀(U)`. -/
private noncomputable def testH10 (hU : IsOpenBoundedConvexDomain U) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    H10Function U where
  toH1Function := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (hψ.of_le (by exact_mod_cast le_top))
  approx := fun _ ↦ ψ
  approx_smooth := fun _ ↦ hψ
  approx_hasCompactSupport := fun _ ↦ hψc
  approx_support_subset := fun _ ↦ hψU
  tendsto_approx := by
    change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ ψ x - ψ x) 2 (volume.restrict U)) atTop (𝓝 0)
    simp
  tendsto_approx_grad := fun i ↦ by
    change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ fderiv ℝ ψ x (basisVec i) -
      fderiv ℝ ψ x (basisVec i)) 2 (volume.restrict U)) atTop (𝓝 0)
    simp

private theorem exists_cutoff (hU : IsOpen U) {S : Set (Vec d)} (hS : IsCompact S)
    (hSU : S ⊆ U) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ S, χ x = 1 ∧ fderiv ℝ χ x = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  have hC : IsCompact (Metric.cthickening δ S) := hS.cthickening
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, Vec d)) (n := (⊤ : ℕ∞)) hS.isClosed
    ((Metric.self_subset_thickening hδ S).trans
      (interior_maximal (Metric.thickening_subset_cthickening δ S) Metric.isOpen_thickening))
  have hsupp : tsupport χ ⊆ Metric.cthickening δ S :=
    closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (h0 x h)) Metric.isClosed_cthickening
  refine ⟨χ, χ.contMDiff.contDiff, hC.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hδU, fun x hx ↦ ?_⟩
  have hx1 : (χ : Vec d → ℝ) =ᶠ[𝓝 x] fun _ ↦ 1 := h1.filter_mono (nhds_le_nhdsSet hx)
  exact ⟨hx1.eq_of_nhds, by rw [hx1.fderiv_eq, fderiv_fun_const]; rfl⟩

/-- Integration by parts of an `H¹₀` function against a `C¹` compactly supported function. -/
private theorem integral_mul_grad_eq_neg (v : H10Function U) {W : Vec d → ℝ}
    (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) (hWU : tsupport W ⊆ U) (j : Fin d) :
    ∫ x in U, W x * v.toH1Function.grad x j =
      -∫ x in U, fderiv ℝ W x (basisVec j) * v.toH1Function.toFun x := by
  have hD : Continuous fun x ↦ fderiv ℝ W x (basisVec j) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDc : HasCompactSupport fun x ↦ fderiv ℝ W x (basisVec j) := hWc.fderiv_apply ℝ _
  have hWL : MemScalarL2 U W := (hW.continuous.memLp_of_hasCompactSupport hWc).restrict U
  have hDL : MemScalarL2 U fun x ↦ fderiv ℝ W x (basisVec j) :=
    (hD.memLp_of_hasCompactSupport hDc).restrict U
  have hvn (n : ℕ) : MemScalarL2 U (v.approx n) :=
    ((v.approx_smooth n).continuous.memLp_of_hasCompactSupport
      (v.approx_hasCompactSupport n)).restrict U
  have hdvc (n : ℕ) : Continuous fun x ↦ fderiv ℝ (v.approx n) x (basisVec j) :=
    ((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdvn (n : ℕ) : MemScalarL2 U fun x ↦ fderiv ℝ (v.approx n) x (basisVec j) :=
    ((hdvc n).memLp_of_hasCompactSupport
      ((v.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict U
  have h1 := tendsto_integral_mul_of_tendsto_toScalarL2 (l := atTop) hWL hdvn
    (v.toH1Function.gradMemL2 j) (tendsto_toScalarL2_of_tendsto_eLpNorm hdvn
      (v.toH1Function.gradMemL2 j) (v.tendsto_approx_grad j))
  have h2 := tendsto_integral_mul_of_tendsto_toScalarL2 (l := atTop) hDL hvn
    v.toH1Function.memL2 (tendsto_toScalarL2_of_tendsto_eLpNorm hvn v.toH1Function.memL2
      v.tendsto_approx)
  refine tendsto_nhds_unique h1 (h2.neg.congr fun n ↦ ?_)
  have hwhole (f : Vec d → ℝ) (hf : Function.support f ⊆ U) : ∫ x in U, f x = ∫ x, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (hf h)
  rw [hwhole (fun x ↦ W x * fderiv ℝ (v.approx n) x (basisVec j)) fun x hx ↦
      hWU (subset_closure (left_ne_zero_of_mul hx)),
    hwhole (fun x ↦ fderiv ℝ W x (basisVec j) * v.approx n x) fun x hx ↦
      (v.approx_support_subset n) (subset_closure (right_ne_zero_of_mul hx))]
  refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := basisVec j)
    ?_ ?_ ?_ (fun x _ ↦ (hW.differentiable one_ne_zero).differentiableAt)
    (fun x _ ↦ ((v.approx_smooth n).differentiable (by simp)).differentiableAt)).symm
  · exact (hD.mul (v.approx_smooth n).continuous).integrable_of_hasCompactSupport hDc.mul_right
  · exact (hW.continuous.mul (hdvc n)).integrable_of_hasCompactSupport hWc.mul_right
  · exact (hW.continuous.mul (v.approx_smooth n).continuous).integrable_of_hasCompactSupport
      hWc.mul_right

private theorem skew_smooth (hU : IsOpenBoundedConvexDomain U)
    (hK : ∀ i j, ContDiff ℝ 2 fun x ↦ K x i j) (hskew : ∀ x, matTranspose (K x) = -K x)
    (φ : H1Function U) (c : ℝ) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x in U, vecDot (matVecMul (K x) (φ.grad x)) (fun i ↦ fderiv ℝ ψ x (basisVec i)) =
      ∫ x in U, (φ x - c) * vecDot (skewFieldDiv K x) (fun i ↦ fderiv ℝ ψ x (basisVec i)) := by
  have hUm : MeasurableSet U := hU.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict U) :=
    hU.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := exists_cutoff hU.isOpen hψc hψU
  set φc : H1Function U := φ - H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (contDiff_const (c := c)) with hφc
  have hφc_fun (x : Vec d) : φc x = φ x - c :=
    congrFun (H1Function.sub_toFun _ _) x
  have hφc_grad (x : Vec d) : φc.grad x = φ.grad x := by
    rw [hφc, H1Function.sub_grad]
    funext i
    change φ.grad x i - fderiv ℝ (fun _ : Vec d ↦ c) x (basisVec i) = φ.grad x i
    simp
  set v : H10Function U := φc.mulContDiffHasCompactSupportToH10 hU hχ hχc hχU with hv
  have hv_fun (x : Vec d) : v.toH1Function.toFun x = χ x * (φ x - c) := by
    rw [hv, H1Function.mulContDiffHasCompactSupportToH10_toFun]
    exact congrArg _ (hφc_fun x)
  have hv_grad := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae φc hU hχ hχc hχU
  rw [← hv] at hv_grad
  have hK1 : ∀ i j, ContDiff ℝ 1 fun x ↦ K x i j := fun i j ↦ (hK i j).of_le one_le_two
  have hzero (x : Vec d) (hx : x ∉ tsupport ψ) (i : Fin d) : fderiv ℝ ψ x (basisVec i) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  -- the flux of `φ` is that of the localization `v`
  have hA : ∫ x in U, vecDot (matVecMul (K x) (φ.grad x)) (fun i ↦ fderiv ℝ ψ x (basisVec i)) =
      ∫ x in U, vecDot (matVecMul (K x) (v.toH1Function.grad x))
        ((testH10 hU hψ hψc hψU).toH1Function.grad x) := by
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with x hx
    change _ = vecDot (matVecMul (K x) (v.toH1Function.grad x))
      (fun i ↦ fderiv ℝ ψ x (basisVec i))
    by_cases h : x ∈ tsupport ψ
    · have : v.toH1Function.grad x = φ.grad x := by
        rw [hx]
        funext i
        rw [(hχ1 x h).1, (hχ1 x h).2, hφc_grad]
        simp
      rw [this]
    · simp [vecDot, hzero x h]
  rw [hA, integral_vecDot_matVecMul_grad_eq_neg hUm hU.isSobolevRegularDomain.2 hK1 hskew v]
  change -∫ x in U, ψ x * vecDot (skewFieldDiv K x) (v.toH1Function.grad x) = _
  set W : Fin d → Vec d → ℝ := fun j x ↦ ψ x * skewFieldDiv K x j with hW
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hW1 (j : Fin d) : ContDiff ℝ 1 (W j) := hψ1.mul (contDiff_skewFieldDiv_apply hK j)
  have hWc (j : Fin d) : HasCompactSupport (W j) := hψc.mul_right
  have hWU (j : Fin d) : tsupport (W j) ⊆ U := (tsupport_mul_subset_left).trans hψU
  have hvL : MemScalarL2 U v.toH1Function.toFun := v.toH1Function.memL2
  have hint1 (j : Fin d) :
      Integrable (fun x ↦ W j x * v.toH1Function.grad x j) (volume.restrict U) :=
    MemLp.integrable_mul (p := 2) (q := 2)
      (((hW1 j).continuous.memLp_of_hasCompactSupport (hWc j)).restrict U)
      (v.toH1Function.gradMemL2 j)
  have hint2 (j : Fin d) :
      Integrable (fun x ↦ fderiv ℝ (W j) x (basisVec j) * v.toH1Function.toFun x)
        (volume.restrict U) :=
    MemLp.integrable_mul (p := 2) (q := 2)
      (((((hW1 j).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).memLp_of_hasCompactSupport ((hWc j).fderiv_apply ℝ _)).restrict U) hvL
  have hB : ∫ x in U, ψ x * vecDot (skewFieldDiv K x) (v.toH1Function.grad x) =
      ∑ j, ∫ x in U, W j x * v.toH1Function.grad x j := by
    rw [← integral_finsetSum _ fun j _ ↦ hint1 j]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [vecDot, hW, Finset.mul_sum, mul_assoc]
  have hdiv (x : Vec d) : ∑ j, fderiv ℝ (W j) x (basisVec j) =
      vecDot (skewFieldDiv K x) (fun i ↦ fderiv ℝ ψ x (basisVec i)) := by
    have h (j : Fin d) : fderiv ℝ (W j) x (basisVec j) =
        ψ x * fderiv ℝ (fun y ↦ skewFieldDiv K y j) x (basisVec j) +
          skewFieldDiv K x j * fderiv ℝ ψ x (basisVec j) := by
      rw [hW, fderiv_fun_mul (hψ1.differentiable one_ne_zero).differentiableAt
        ((contDiff_skewFieldDiv_apply hK j).differentiable one_ne_zero).differentiableAt]
      rfl
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_deriv_skewFieldDiv_eq_zero hK hskew, mul_zero, zero_add, vecDot]
  rw [hB]
  simp only [integral_mul_grad_eq_neg v (hW1 _) (hWc _) (hWU _), Finset.sum_neg_distrib, neg_neg]
  rw [← integral_finsetSum _ fun j _ ↦ hint2 j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [← Finset.sum_mul, hdiv, hv_fun]
  by_cases h : x ∈ tsupport ψ
  · rw [(hχ1 x h).1]
    ring
  · simp [vecDot, hzero x h]

/-- **`(e.two.skew)`** (`09:22-24`): for an antisymmetric `K ∈ C²`, `φ ∈ H¹(U)` and a constant
`c`, `∇·(K∇φ) = ∇·((∇·K)(φ - c))`, tested against `H¹₀(U)`. -/
theorem two_skew (hU : IsOpenBoundedConvexDomain U)
    (hK : ∀ i j, ContDiff ℝ 2 fun x ↦ K x i j) (hskew : ∀ x, matTranspose (K x) = -K x)
    (φ : H1Function U) (c : ℝ) (ψ : H10Function U) :
    ∫ x in U, vecDot (matVecMul (K x) (φ.grad x)) (ψ.toH1Function.grad x) =
      ∫ x in U, (φ x - c) * vecDot (skewFieldDiv K x) (ψ.toH1Function.grad x) := by
  have hUm : MeasurableSet U := hU.isOpen.measurableSet
  have hUb : IsBoundedDomain U := hU.isSobolevRegularDomain.2
  have : IsFiniteMeasure (volume.restrict U) := hUb.isFiniteMeasure_restrict_volume
  have hbdd {f : Vec d → ℝ} (hf : Continuous f) : MemLp f ⊤ (volume.restrict U) := by
    obtain ⟨R, -, hR⟩ := hUb
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) |R|).exists_bound_of_continuousOn
      hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hUm] with x hx
    refine hC x ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i ↦ (hR x hx i).trans (le_abs_self R)
  -- both sides pair a fixed `L²` field with the gradient of the test function
  set P : Fin d → Vec d → ℝ := fun i x ↦ matVecMul (K x) (φ.grad x) i with hP
  set Q : Fin d → Vec d → ℝ := fun i x ↦ (φ x - c) * skewFieldDiv K x i with hQ
  have hPL (i : Fin d) : MemScalarL2 U (P i) :=
    memLp_finsetSum _ fun j _ ↦ (hbdd (hK i j).continuous).fun_mul (r := 2) (φ.gradMemL2 j)
  have hQL (i : Fin d) : MemScalarL2 U (Q i) :=
    MemLp.fun_mul (p := 2) (q := ⊤) (r := 2) (MemLp.sub φ.memL2 (memLp_const c))
      (hbdd (contDiff_skewFieldDiv_apply hK i).continuous)
  have hsplit (R : Fin d → Vec d → ℝ) (hR : ∀ i, MemScalarL2 U (R i)) (G : Fin d → Vec d → ℝ)
      (hG : ∀ i, MemScalarL2 U (G i)) :
      ∫ x in U, ∑ i, R i x * G i x = ∑ i, ∫ x in U, R i x * G i x :=
    integral_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2) (hR i) (hG i)
  have hdn (n : ℕ) (i : Fin d) :
      MemScalarL2 U fun x ↦ fderiv ℝ (ψ.approx n) x (basisVec i) :=
    ((((ψ.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((ψ.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict U
  have hlim (R : Fin d → Vec d → ℝ) (hR : ∀ i, MemScalarL2 U (R i)) :
      Tendsto (fun n ↦ ∑ i, ∫ x in U, R i x * fderiv ℝ (ψ.approx n) x (basisVec i)) atTop
        (𝓝 (∑ i, ∫ x in U, R i x * ψ.toH1Function.grad x i)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_integral_mul_of_tendsto_toScalarL2 (hR i)
      (fun n ↦ hdn n i) (ψ.toH1Function.gradMemL2 i) (tendsto_toScalarL2_of_tendsto_eLpNorm
        (fun n ↦ hdn n i) (ψ.toH1Function.gradMemL2 i) (ψ.tendsto_approx_grad i))
  have heq (n : ℕ) : ∑ i, ∫ x in U, P i x * fderiv ℝ (ψ.approx n) x (basisVec i) =
      ∑ i, ∫ x in U, Q i x * fderiv ℝ (ψ.approx n) x (basisVec i) := by
    rw [← hsplit P hPL _ (hdn n), ← hsplit Q hQL _ (hdn n)]
    refine (skew_smooth hU hK hskew φ c (ψ.approx_smooth n) (ψ.approx_hasCompactSupport n)
      (ψ.approx_support_subset n)).trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    simp only [vecDot, hQ, Finset.mul_sum, mul_assoc]
  have h := tendsto_nhds_unique ((hlim P hPL).congr heq) (hlim Q hQL)
  rw [← hsplit P hPL _ fun i ↦ ψ.toH1Function.gradMemL2 i,
    ← hsplit Q hQL _ fun i ↦ ψ.toH1Function.gradMemL2 i] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  simp only [vecDot, hQ, Finset.mul_sum, mul_assoc]

end AnomalousScaling.TwoLevel
