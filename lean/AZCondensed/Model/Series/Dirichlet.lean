module

public import AZCondensed.Frozen.Defs.solutionZeroTrace
public import Homogenization.Sobolev.Foundations.H1Graph
public import Homogenization.Ambient.CoefficientFieldHilbert
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import AZCondensed.Model.Solution.Poincare
import AZCondensed.Prelim.Dirichlet.LiftStability
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Sobolev.Foundations.MeanZero
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The Dirichlet map on its L² coefficient strata and their countable union. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter Set
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

/-- The coefficient stratum with operator norm at most `j` and symmetric part
at least `j⁻¹ I`, as a set in the coefficient `L²` space. -/
@[expose] def dirichletStratum (U : Set (Vec d)) (j : ℝ) :
    Set (Lp (Mat d) 2 (volumeMeasureOn U)) :=
  {a | ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x)‖ ≤ j ∧
    ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ)}

private theorem dirichletStratum_closed (j : ℝ) : IsClosed (dirichletStratum U j) := by
  apply IsSeqClosed.isClosed
  intro a b ha hab
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hab).exists_seq_tendsto_ae
  have ha' : ∀ᵐ x ∂volumeMeasureOn U, ∀ n : ℕ, ‖HilbertVec.applyMat (a n x)‖ ≤ j ∧
      ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a n x) ζ) := ae_all_iff.2 ha
  filter_upwards [ha', hns] with x hx hlim
  constructor
  · have hc : Continuous (fun A : Mat d ↦ ‖HilbertVec.applyMat A‖) :=
      (matToHilbertOperator d).continuous.norm
    exact le_of_tendsto' (hc.continuousAt.tendsto.comp hlim) fun n ↦ (hx (ns n)).1
  · intro ζ
    have hc : Continuous (fun A : Mat d ↦ vecDot ζ (matVecMul A ζ)) := by
      unfold vecDot matVecMul
      fun_prop
    exact ge_of_tendsto' (hc.continuousAt.tendsto.comp hlim) fun n ↦ (hx (ns n)).2 ζ

private theorem dirichletStratum_covers (a : Lp (Mat d) 2 (volumeMeasureOn U))
    (ha : IsUniformlyElliptic U a) : ∃ n : ℕ, a ∈ dirichletStratum U (n + 1) := by
  have ha' : MemLp (fun x ↦ a x) ⊤ (volumeMeasureOn U) :=
    MemLp.of_eval fun i ↦ MemLp.of_eval (ha.1 i)
  obtain ⟨lam, hlam, hEll⟩ := ha.2
  let A : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) := matToHilbertOperator d
  let C := ‖A‖ * lpNorm (fun x ↦ a x) ⊤ (volumeMeasureOn U)
  obtain ⟨n, hn⟩ := exists_nat_ge (max C lam⁻¹)
  have hj : 0 < (n : ℝ) + 1 := by positivity
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ lam := by
    rw [inv_le_comm₀ hj hlam]
    exact (le_max_right C lam⁻¹).trans (hn.trans (by linarith))
  refine ⟨n, ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top ha', hEll] with x hx hE
  refine ⟨?_, fun ζ ↦ (mul_le_mul_of_nonneg_right hinv (vecNormSq_nonneg ζ)).trans (hE ζ)⟩
  change ‖A (a x)‖ ≤ (n : ℝ) + 1
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg A))).trans
    ((le_max_left C lam⁻¹).trans (hn.trans (le_add_of_nonneg_right zero_le_one)))

/-- The affine boundary lift `ℓ_ξ` as an H¹ function on a bounded open set. -/
@[expose] def dirichletAffine (hU : IsOpen U ∧ Bornology.IsBounded U) (ξ : Vec d) : H1Function U := by
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  have hD : IsSobolevRegularDomain U := by
    obtain ⟨r, hr, hball⟩ := hU.2.subset_ball_lt 0 (0 : Vec d)
    refine ⟨hU.1.measurableSet, r, hr, fun x hx i ↦ (norm_le_pi_norm x i).trans ?_⟩
    have h : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hball hx
    exact h.le
  exact H1Function.affineOnIsSobolevRegularDomain hD ξ

@[simp] private theorem dirichletAffine_apply (hU : IsOpen U ∧ Bornology.IsBounded U) (ξ x : Vec d) :
    dirichletAffine hU ξ x = vecDot ξ x := by
  simp [dirichletAffine, vecDot]

@[simp] private theorem dirichletAffine_grad (hU : IsOpen U ∧ Bornology.IsBounded U) (ξ x : Vec d) :
    (dirichletAffine hU ξ).grad x = ξ := by simp [dirichletAffine]

private theorem dirichletAffine_add (hU : IsOpen U ∧ Bornology.IsBounded U) (ξ η : Vec d) :
    dirichletAffine hU (ξ + η) = dirichletAffine hU ξ + dirichletAffine hU η := by
  apply H1Function.ext
  · funext x
    change dirichletAffine hU (ξ + η) x = dirichletAffine hU ξ x + dirichletAffine hU η x
    simp only [dirichletAffine_apply, vecDot_add_left]
  · funext x
    simp only [dirichletAffine_grad, H1Function.add_grad]

private theorem dirichletAffine_smul (hU : IsOpen U ∧ Bornology.IsBounded U) (c : ℝ) (ξ : Vec d) :
    dirichletAffine hU (c • ξ) = c • dirichletAffine hU ξ := by
  apply H1Function.ext
  · funext x
    change dirichletAffine hU (c • ξ) x = c * dirichletAffine hU ξ x
    simp only [dirichletAffine_apply, vecDot_smul_left]
  · funext x
    simp only [dirichletAffine_grad, H1Function.smul_grad]

private theorem dirichletAffine_continuous (hU : IsOpen U ∧ Bornology.IsBounded U) :
    Continuous (fun ξ : Vec d ↦ ((dirichletAffine hU ξ).toScalarL2,
      (dirichletAffine hU ξ).gradToHilbertVectorL2)) := by
  let L : Vec d →ₗ[ℝ] ScalarL2 U × HilbertVectorL2 U :=
    { toFun := fun ξ ↦ ((dirichletAffine hU ξ).toScalarL2, (dirichletAffine hU ξ).gradToHilbertVectorL2)
      map_add' := fun ξ η ↦ by simp only [dirichletAffine_add, H1Function.toScalarL2_add,
        H1Function.gradToHilbertVectorL2_add, Prod.mk_add_mk]
      map_smul' := fun c ξ ↦ by simp only [dirichletAffine_smul, H1Function.toScalarL2_smul,
        H1Function.gradToHilbertVectorL2_smul, RingHom.id_apply, Prod.smul_mk] }
  exact L.continuous_of_finiteDimensional

/-- The L² datum space of the Dirichlet map, with essentially bounded and
uniformly elliptic coefficient representatives. -/
abbrev DirichletData (U : Set (Vec d)) :=
  Vec d × VectorL2 U × {a : Lp (Mat d) 2 (volumeMeasureOn U) // IsUniformlyElliptic U a}

/-- Value-gradient realization in the H¹ graph of the Dirichlet solution. -/
@[expose] def solutionH1Graph [NeZero d] (hU : IsOpen U ∧ Bornology.IsBounded U)
    (p : DirichletData U) : h1GraphClosedSubmodule (U := U) := by
  let w := solutionZeroTrace U hU p.2.2.val p.2.2.property p.1 p.2.1
  let v := dirichletAffine hU p.1
  let z := (ZeroTraceSobolev.toL2 w, ZeroTraceSobolev.gradient w)
  have hz : z ∈ h10GraphClosedSubmodule U := ClosedSubmodule.mem_comap.mp w.2
  exact ⟨(v.toScalarL2, v.gradToHilbertVectorL2) + z,
    (h1GraphClosedSubmodule (U := U)).add_mem (h1_pair_mem_h1GraphClosedSubmodule v)
      (h10GraphClosedSubmodule_le_h1GraphClosedSubmodule hz)⟩

private theorem dirichletGrad_ae {w : ZeroTraceSobolev U} {v : H10Function U}
    (h : v.toH1Function.gradToHilbertVectorL2 = ZeroTraceSobolev.gradient w) :
    (fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x) =ᵐ[volumeMeasureOn U]
      v.toH1Function.grad := by
  rw [← h]
  change (fun x ↦ hilbertVectorL2ToVectorL2 (toHilbertVectorL2OfVecField v.toH1Function.grad_memVectorL2) x) =ᵐ[_] _
  rw [← vectorL2ToHilbertVectorL2_toVectorL2, hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2]
  exact v.toH1Function.coeFn_gradToVectorL2

private theorem dirichlet_weak_realized [NeZero d] (hU : IsOpen U ∧ Bornology.IsBounded U)
    (p : DirichletData U) (v : H10Function U)
    (hv : v.toH1Function.gradToHilbertVectorL2 = ZeroTraceSobolev.gradient
      (solutionZeroTrace U hU p.2.2.val p.2.2.property p.1 p.2.1)) (t : H10Function U) :
    (∫ x in U, vecDot (matVecMul (p.2.2.val x) ((dirichletAffine hU p.1 + v.toH1Function).grad x))
      (t.toH1Function.grad x)) = -∫ x in U, vecDot (p.2.1 x) (t.toH1Function.grad x) := by
  have h := (eq_solution_iff U hU p.2.2.val p.2.2.property p.1 p.2.1 _).1 rfl (ZeroTraceSobolev.ofH10Function t)
  have htest := dirichletGrad_ae (ZeroTraceSobolev.gradient_ofH10Function t).symm
  have hsol := dirichletGrad_ae hv
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [hsol, htest] with x hx ht
    simp only [H1Function.add_grad, dirichletAffine_grad, hx, ht]
  · congr 1
    apply integral_congr_ae
    filter_upwards [htest] with x hx
    rw [hx]

private theorem dirichlet_continuousOn [NeZero d] (hU : IsOpen U ∧ Bornology.IsBounded U)
    {j : ℝ} (hj : 1 ≤ j) :
    ContinuousOn (solutionH1Graph hU) {p : DirichletData U | p.2.2.val ∈ dirichletStratum U j} := by
  classical
  let S := {p : DirichletData U | p.2.2.val ∈ dirichletStratum U j}
  apply continuousOn_iff_continuous_domRestrict.2
  rw [continuous_iff_continuousAt]
  intro p
  let w (q : S) := solutionZeroTrace U hU q.val.2.2.val q.val.2.2.property q.val.1 q.val.2.1
  choose z hzG using fun q : S ↦ (exists_h10Function_of_isOpen hU.1 (w q)).imp
    (fun _ h ↦ h.2)
  let A (q : S) := dirichletAffine hU q.val.1
  let u (q : S) := A q + (z q).toH1Function
  let ψ (q : S) := A q - A p
  let D (q : S) := z q - z p
  let a (q : S) : CoeffField d := q.val.2.2.val
  let g (q : S) : VectorL2 U := q.val.2.1
  have ha (q : S) : IsUniformlyElliptic U (a q) := q.val.2.2.property
  have hBE (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a q x)‖ ≤ j ∧
      ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a q x) ζ) := q.property
  have hB (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a q x)‖ ≤ j :=
    (hBE q).mono fun _ h ↦ h.1
  have hE (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a q x) ζ) := (hBE q).mono fun _ h ↦ h.2
  have hg (q : S) : MemVectorL2 U (fun x ↦ g q x) := Lp.memLp _
  have hw (q : S) : (D q).toH1Function = u q - u p - ψ q := by
    change (z q).toH1Function - (z p).toH1Function = _
    dsimp [u, ψ]
    abel
  have hweak (q : S) := dirichlet_weak_realized hU q.val (z q) (hzG q)
  have hstab := AZCondensed.Prelim.dirichlet_lift_stability (l := 𝓝 p) hj (a p) a (ha p) ha
    (hB p) hB (hE p) hE (u p) u ψ D (g p) (fun q ↦ g q) (hg p) hg
    (hweak p) hweak hw
  have haCont : Continuous (fun q : S ↦ q.val.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hgCont : Continuous (fun q : S ↦ g q) := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hξCont : Continuous (fun q : S ↦ q.val.1) := continuous_fst.comp continuous_subtype_val
  have hA : Continuous (fun q : S ↦ ((A q).toScalarL2, (A q).gradToHilbertVectorL2)) :=
    (dirichletAffine_continuous hU).comp hξCont
  have hsubV (v t : H1Function U) : (v - t).toScalarL2 = v.toScalarL2 - t.toScalarL2 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ t, H1Function.toScalarL2_add, H1Function.toScalarL2_smul, neg_one_smul, sub_eq_add_neg]
  have hsubG (v t : H1Function U) : (v - t).gradToHilbertVectorL2 = v.gradToHilbertVectorL2 - t.gradToHilbertVectorL2 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ t, H1Function.gradToHilbertVectorL2_add, H1Function.gradToHilbertVectorL2_smul, neg_one_smul, sub_eq_add_neg]
  have hψ : Tendsto (fun q ↦ ‖(ψ q).toScalarL2‖ + ‖(ψ q).gradToHilbertVectorL2‖) (𝓝 p) (𝓝 0) := by
    simp only [ψ, hsubV, hsubG]
    have hv : Tendsto (fun q ↦ (A q).toScalarL2) (𝓝 p) (𝓝 (A p).toScalarL2) :=
      hA.fst.continuousAt.tendsto
    have hg : Tendsto (fun q ↦ (A q).gradToHilbertVectorL2) (𝓝 p) (𝓝 (A p).gradToHilbertVectorL2) :=
      hA.snd.continuousAt.tendsto
    simpa only [sub_self, norm_zero, zero_add] using
      (hv.sub (tendsto_const_nhds (x := (A p).toScalarL2))).norm.add
        (hg.sub (tendsto_const_nhds (x := (A p).gradToHilbertVectorL2))).norm
  have haLim : Tendsto (fun q ↦ eLpNorm (a q - a p) 2 (volumeMeasureOn U)) (𝓝 p) (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp haCont.continuousAt.tendsto
  have hgEq (q : S) : toHilbertVectorL2OfVecField (hg q) = vectorL2ToHilbertVectorL2 (g q) := by
    rw [← vectorL2ToHilbertVectorL2_toVectorL2, show toVectorL2 (hg q) = g q from Lp.toLp_coeFn _ (hg q)]
  have hgLim : Tendsto (fun q ↦ toHilbertVectorL2OfVecField (hg q)) (𝓝 p)
      (𝓝 (toHilbertVectorL2OfVecField (hg p))) := by
    simp_rw [hgEq]
    exact (vectorL2ToHilbertVectorL2.continuous.comp hgCont).continuousAt.tendsto
  have ht := (hstab.2 haLim hgLim hψ).2
  let H := ZeroTraceSobolev.gradient (U := U)
  have hD (q : S) : (D q).toH1Function.gradToHilbertVectorL2 = H (w q - w p) := by
    change ((z q).toH1Function - (z p).toH1Function).gradToHilbertVectorL2 = _
    rw [hsubG, hzG, hzG, map_sub]
  have hN (q : S) : Real.sqrt (volumeAverage U (fun x ↦ vecNormSq ((D q).toH1Function.grad x))) =
      Real.sqrt (volume U).toReal⁻¹ * ‖H (w q - w p)‖ := by
    unfold volumeAverage
    change Real.sqrt ((volume U).toReal⁻¹ * ∫ x in U, vecDot ((D q).toH1Function.grad x) ((D q).toH1Function.grad x)) = _
    rw [← inner_toHilbertVectorL2OfVecField_eq_integral (D q).toH1Function.grad_memVectorL2
      (D q).toH1Function.grad_memVectorL2, real_inner_self_eq_norm_sq]
    change Real.sqrt ((volume U).toReal⁻¹ * ‖(D q).toH1Function.gradToHilbertVectorL2‖ ^ 2) = _
    rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun q ↦ ‖H (w q - w p)‖) (𝓝 p) (𝓝 0) := by
    rcases U.eq_empty_or_nonempty with h0 | hne
    · have hmeasure : volumeMeasureOn U = 0 := by simp [volumeMeasureOn, h0]
      have hz (q : S) : H (w q - w p) = 0 := by
        apply Lp.ext
        simp [hmeasure, Filter.EventuallyEq]
      simp_rw [hz, norm_zero]
      exact tendsto_const_nhds
    · have hc : 0 < Real.sqrt (volume U).toReal⁻¹ := by
        exact Real.sqrt_pos.2 (inv_pos.2 (ENNReal.toReal_pos (hU.1.measure_pos volume hne).ne'
          hU.2.measure_lt_top.ne))
      simp_rw [hN] at ht
      have ht' := ht.const_mul (Real.sqrt (volume U).toReal⁻¹)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_zero] using ht'
  obtain ⟨C, _, hP⟩ := exists_poincare_zeroTraceSobolev hU.1 hU.2
  have hvlim : Tendsto (fun q ↦ ‖ZeroTraceSobolev.toL2 (w q - w p)‖) (𝓝 p) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ hP (w q - w p))
      (by simpa only [mul_zero] using hlim.const_mul C)
  have hwV : Tendsto (fun q ↦ ZeroTraceSobolev.toL2 (w q)) (𝓝 p) (𝓝 (ZeroTraceSobolev.toL2 (w p))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [map_sub] using hvlim
  have hwG : Tendsto (fun q ↦ H (w q)) (𝓝 p) (𝓝 (H (w p))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [H, map_sub] using hlim
  change Tendsto (fun q : S ↦ solutionH1Graph hU q.val) (𝓝 p) (𝓝 (solutionH1Graph hU p.val))
  apply tendsto_subtype_rng.2
  change Tendsto (fun q : S ↦ ((A q).toScalarL2, (A q).gradToHilbertVectorL2) +
    (ZeroTraceSobolev.toL2 (w q), H (w q))) (𝓝 p) _
  exact (hA.continuousAt.tendsto).add (hwV.prodMk_nhds hwG)

/-- Lemma 2.3 (borel). The Dirichlet map is continuous in the two L² fields and slope on every
closed coefficient stratum, and Borel measurable on the space of elliptic data. -/
theorem dirichlet_map_borel [NeZero d] (hU : IsOpen U ∧ Bornology.IsBounded U) :
    (∀ j : ℝ, 1 ≤ j → IsClosed (dirichletStratum U j) ∧
      ContinuousOn (solutionH1Graph hU) {p : DirichletData U | p.2.2.val ∈ dirichletStratum U j}) ∧
    @Measurable _ _ (borel _) (borel _) (solutionH1Graph hU) := by
  refine ⟨fun j hj ↦ ⟨dirichletStratum_closed j, dirichlet_continuousOn hU hj⟩, ?_⟩
  let : MeasurableSpace (DirichletData U) := borel _
  let : BorelSpace (DirichletData U) := ⟨rfl⟩
  let : MeasurableSpace (h1GraphClosedSubmodule (U := U)) := borel _
  let : BorelSpace (h1GraphClosedSubmodule (U := U)) := ⟨rfl⟩
  let S (n : ℕ) := {p : DirichletData U | p.2.2.val ∈ dirichletStratum U (n + 1)}
  have hS (n : ℕ) : IsClosed (S n) := (dirichletStratum_closed _).preimage
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hc (p : DirichletData U) : ∃ n, p ∈ S n := dirichletStratum_covers _ p.2.2.property
  apply measurable_of_isOpen
  intro t ht
  have heq : solutionH1Graph hU ⁻¹' t = ⋃ n : ℕ, (solutionH1Graph hU ⁻¹' t ∩ S n) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hp ↦ let ⟨n, hn⟩ := hc p; ⟨n, hp, hn⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  obtain ⟨V, hV, hEq⟩ := continuousOn_iff'.1 (dirichlet_continuousOn hU (j := (n : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg _))) t ht
  rw [hEq]
  exact hV.measurableSet.inter (hS n).measurableSet

end
end AZCondensed.Model
