module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.solutionGrad
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Exports.HomogenizationP3

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology Matrix

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Homogenization DivergenceFormProcess.Form
open AnomalousScaling (IsWeakSolution eq_solution_iff solutionZeroTrace)

/-! ### B5. The Dirichlet problem -/

private noncomputable def testH1 {U : Set (Vec d)} (hU : IsOpen U)
    {φ : Vec d → ℝ} (hφ : IsTest U φ) : H1Function U :=
  H1Function.ofContDiff hU (hφ.1.of_le (by simp)) hφ.2.1

private noncomputable def testH10 {U : Set (Vec d)} (hU : IsOpen U)
    {φ : Vec d → ℝ} (hφ : IsTest U φ) : H10Function U where
  toH1Function := testH1 hU hφ
  approx := fun _ ↦ φ
  approx_smooth := fun _ ↦ hφ.1
  approx_hasCompactSupport := fun _ ↦ hφ.2.1
  approx_support_subset := fun _ ↦ hφ.2.2
  tendsto_approx := by
    change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ φ x - φ x) 2 (volume.restrict U)) atTop (𝓝 0)
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad := by
    intro i
    change Tendsto (fun _ : ℕ ↦ eLpNorm
      (fun x ↦ fderiv ℝ φ x (basisVec i) - fderiv ℝ φ x (basisVec i)) 2
      (volume.restrict U)) atTop (𝓝 0)
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds

/-- The compact `H¹₀(U)` is the library's. -/
theorem isH10_iff {U : Set (Vec d)} (hU : IsOpen U) {w : Vec d → ℝ} {Dw : Vec d → Vec d} :
    IsH10 U w Dw ↔ ∃ u : Homogenization.H10Function U,
      u.toH1Function.toFun = w ∧ u.toH1Function.grad = Dw := by
  constructor
  · rintro ⟨hw, hDw, φ, hφ, hval, hgrad⟩
    let u : ℕ → H1Function U := fun n ↦ testH1 hU (hφ n)
    have hweak : HasWeakGradientOn U w Dw :=
      HasWeakGradientOn.of_tendsto_eLpNorm_two hw hDw
        (fun n ↦ (u n).memL2) (fun n ↦ (u n).gradMemL2)
        (fun n ↦ (u n).hasWeakGradient) hval hgrad
    exact ⟨⟨⟨w, Dw, hw, hDw, hweak⟩, φ, fun n ↦ (hφ n).1,
      fun n ↦ (hφ n).2.1, fun n ↦ (hφ n).2.2, hval, hgrad⟩, rfl, rfl⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨u.toH1Function.memL2, u.toH1Function.gradMemL2, u.approx,
      fun n ↦ ⟨u.approx_smooth n, u.approx_hasCompactSupport n, u.approx_support_subset n⟩,
      u.tendsto_approx, u.tendsto_approx_grad⟩

private theorem edist_scalarL2_eq {U : Set (Vec d)} {f g : ScalarL2 U}
    {v w : Vec d → ℝ} (hv : f =ᵐ[volume.restrict U] v)
    (hw : g =ᵐ[volume.restrict U] w) :
    edist f g = eLpNorm (fun x ↦ v x - w x) 2 (volume.restrict U) := by
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [hv, hw] with x hx hy
  exact congrArg₂ (· - ·) hx hy

private theorem coeFn_gradCoord {U : Set (Vec d)} (v : H1Function U) (i : Fin d) :
    hilbertVectorCoordToScalarL2 i v.gradToHilbertVectorL2 =ᵐ[volume.restrict U]
      fun x ↦ v.grad x i := by
  filter_upwards [coeFn_hilbertVectorCoordToScalarL2 i v.gradToHilbertVectorL2,
    v.coeFn_gradToHilbertVectorL2] with x hx hy
  rw [hx, hy]
  rfl

/-- The two components of a point in the completed graph are approximated by a
single sequence of smooth tests. Work in the product of scalar coordinate spaces. -/
private theorem isH10_zeroTrace {U : Set (Vec d)} (hU : IsOpen U)
    (z : ZeroTraceSobolev U) :
    IsH10 U (ZeroTraceSobolev.toL2 z) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)) := by
  let C : ScalarL2 U × HilbertVectorL2 U → ScalarL2 U × (Fin d → ScalarL2 U) :=
    fun p ↦ (p.1, fun i ↦ hilbertVectorCoordToScalarL2 i p.2)
  have hC : Continuous C := continuous_fst.prodMk
    (continuous_pi fun i ↦ (hilbertVectorCoordToScalarL2 i).continuous.comp continuous_snd)
  let S : Set (ScalarL2 U × (Fin d → ScalarL2 U)) :=
    {p | ∃ (φ : Vec d → ℝ) (hφ : IsTest U φ),
      p = ((testH1 hU hφ).toScalarL2, (testH1 hU hφ).gradCoordToScalarL2)}
  have hmaps : Set.MapsTo C (h10GraphSubmodule U) (closure S) := by
    rintro p ⟨u, hu, hg⟩
    have hpoint : C p = (u.toH1Function.toScalarL2, u.toH1Function.gradCoordToScalarL2) := by
      change (p.1, _) = _
      rw [← hu]
      congr 1
      funext i
      rw [← hg]
      exact Lp.ext ((coeFn_gradCoord _ _).trans (u.toH1Function.coeFn_gradCoordToScalarL2 i).symm)
    rw [hpoint]
    refine mem_closure_iff_seq_limit.mpr ⟨
      fun n ↦ ((u.approxH1 hU n).toScalarL2, (u.approxH1 hU n).gradCoordToScalarL2),
      fun n ↦ ⟨u.approx n, ⟨u.approx_smooth n, u.approx_hasCompactSupport n,
        u.approx_support_subset n⟩, rfl⟩, ?_⟩
    exact (u.tendsto_approxH1_toScalarL2 hU).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i ↦ u.tendsto_approxH1_gradCoordToScalarL2 hU i)
  let p : ScalarL2 U × HilbertVectorL2 U := (ZeroTraceSobolev.toL2 z, ZeroTraceSobolev.gradient z)
  have hp : p ∈ (h10GraphClosedSubmodule U).toSubmodule := by
    exact (ClosedSubmodule.mem_comap.1 z.2)
  have hp' : p ∈ closure (↑(h10GraphSubmodule U) : Set (ScalarL2 U × HilbertVectorL2 U)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hp
  have hc : C p ∈ closure S := by
    have h := hmaps.closure hC hp'
    rwa [closure_closure] at h
  obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp hc
  change ∀ n, ∃ (φ : Vec d → ℝ) (hφ : IsTest U φ),
    q n = ((testH1 hU hφ).toScalarL2, (testH1 hU hφ).gradCoordToScalarL2) at hq
  choose φ hφ hEq using hq
  refine ⟨Lp.memLp _, ?_, φ, hφ, ?_, ?_⟩
  · intro i
    let π : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact π.comp_memLp' (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)))
  · have h := ht.fst_nhds
    have hz : Tendsto (fun n ↦ edist (q n).1 p.1) atTop (𝓝 0) := by
      simpa only [C, edist_self] using (h.edist tendsto_const_nhds (b := p.1))
    refine hz.congr fun n ↦ ?_
    rw [hEq n]
    exact edist_scalarL2_eq (testH1 hU (hφ n)).coeFn_toScalarL2 (EventuallyEq.rfl)
  · intro i
    have h := tendsto_pi_nhds.mp ht.snd_nhds i
    have hz : Tendsto (fun n ↦ edist ((q n).2 i) (hilbertVectorCoordToScalarL2 i p.2))
        atTop (𝓝 0) := by
      simpa only [C, edist_self] using
        (h.edist tendsto_const_nhds (b := hilbertVectorCoordToScalarL2 i p.2))
    refine hz.congr fun n ↦ ?_
    rw [hEq n]
    apply edist_scalarL2_eq ((testH1 hU (hφ n)).coeFn_gradCoordToScalarL2 i)
    filter_upwards [coeFn_hilbertVectorCoordToScalarL2 i p.2,
      coeFn_hilbertVectorL2ToVectorL2 p.2] with x hx hy
    rw [hx, hy]

private theorem isH10_congr {U : Set (Vec d)} {w w' : Vec d → ℝ} {D D' : Vec d → Vec d}
    (hw : w =ᵐ[volume.restrict U] w') (hD : D =ᵐ[volume.restrict U] D')
    (h : IsH10 U w D) : IsH10 U w' D' := by
  obtain ⟨hv, hg, φ, hφ, hs, ht⟩ := h
  refine ⟨hv.ae_eq hw, fun i ↦ (hg i).ae_eq (hD.fun_comp (· i)),
    φ, hφ, hs.congr fun n ↦ eLpNorm_congr_ae ?_, fun i ↦ (ht i).congr fun n ↦
      eLpNorm_congr_ae ?_⟩
  · filter_upwards [hw] with x hx
    rw [hx]
  · filter_upwards [hD] with x hx
    rw [hx]

private theorem zeroTrace_ofH10_ae {U : Set (Vec d)} (v : H10Function U) :
    ZeroTraceSobolev.toL2 (ZeroTraceSobolev.ofH10Function v) =ᵐ[volume.restrict U]
      v.toH1Function.toFun ∧
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v))
      =ᵐ[volume.restrict U] v.toH1Function.grad := by
  rw [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function]
  refine ⟨v.toH1Function.coeFn_toScalarL2, ?_⟩
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
  rw [hx, hy]
  rfl

private theorem weakSolution_zero_iff {U : Set (Vec d)} {a : Vec d → Mat d} {ξ : Vec d}
    (w : ZeroTraceSobolev U) :
    IsWeakSolution U a ξ 0 w ↔
      ∀ v : ZeroTraceSobolev U,
        ∫ x in U, (a x *ᵥ (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)) ⬝ᵥ
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x = 0 := by
  have hzero (v : ZeroTraceSobolev U) :
      (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) = 0 := by
    calc
      _ = ∫ _ : Vec d, (0 : ℝ) ∂volume.restrict U := integral_congr_ae (by
        filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict U)] with x hx
        rw [show (0 : VectorL2 U) x = 0 from hx]
        simp [vecDot])
      _ = 0 := integral_zero _ _
  unfold IsWeakSolution
  simp only [hzero, neg_zero]
  rfl

/-- The library's solution, as a compact solution. -/
theorem isSolution_lib [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : Vec d → Mat d}
    (ha : AnomalousScaling.IsUniformlyElliptic U a) (ξ : Vec d) :
    IsSolution U a ξ (AnomalousScaling.TwoLevel.solutionFun U hU a ha ξ 0,
      AnomalousScaling.solutionGrad U hU a ha ξ 0) := by
  let z := solutionZeroTrace U hU a ha ξ 0
  have hz := (weakSolution_zero_iff z).mp ((eq_solution_iff U hU a ha ξ 0 z).mp rfl)
  constructor
  · refine isH10_congr ?_ ?_ (isH10_zeroTrace hU.1 z)
    · exact Eventually.of_forall fun x ↦ by
        change _ = vecDot ξ x + ZeroTraceSobolev.toL2 z x - vecDot ξ x
        abel
    · exact Eventually.of_forall fun x ↦ by
        change _ = ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x - ξ
        abel
  · intro φ hφ
    have h := hz (ZeroTraceSobolev.ofH10Function (testH10 hU.1 hφ))
    refine (integral_congr_ae ?_).trans h
    filter_upwards [(zeroTrace_ofH10_ae (testH10 hU.1 hφ)).2] with x hx
    rw [hx]
    rfl

private theorem pairing_zero_of_tests {U : Set (Vec d)} (hU : IsOpen U)
    {F : Vec d → Vec d} (hF : ∀ i, MemLp (fun x ↦ F x i) 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ → ∫ x in U, F x ⬝ᵥ grad φ x = 0)
    (v : ZeroTraceSobolev U) :
    ∫ x in U, F x ⬝ᵥ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x = 0 := by
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
  obtain ⟨_, hG, φ, hφ, _, ht⟩ := isH10_zeroTrace hU v
  have hφL2 (n : ℕ) (i : Fin d) : MemLp (fun x ↦ grad (φ n) x i) 2 (volume.restrict U) :=
    (testH1 hU (hφ n)).gradMemL2 i
  have hp (i : Fin d) :
      Tendsto (fun n ↦ ∫ x in U, grad (φ n) x i * F x i) atTop
        (𝓝 (∫ x in U, G x i * F x i)) :=
    tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hF i) (fun n ↦ hφL2 n i) (hG i) (ht i)
  have heq {D : Vec d → Vec d} (hD : ∀ i, MemLp (fun x ↦ D x i) 2 (volume.restrict U)) :
      (∫ x in U, F x ⬝ᵥ D x) = ∑ i, ∫ x in U, D x i * F x i := by
    let : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
    simp only [dotProduct, mul_comm (F _ _)]
    exact integral_finsetSum _ fun i _ ↦ memLp_one_iff_integrable.mp ((hD i).fun_mul (hF i))
  have hlim := tendsto_finsetSum Finset.univ fun i _ ↦ hp i
  rw [← heq hG] at hlim
  have hconst : Tendsto (fun n : ℕ ↦ ∑ i, ∫ x in U, grad (φ n) x i * F x i)
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [← heq (hφL2 n), h (φ n) (hφ n)]
  exact tendsto_nhds_unique hlim hconst

/-- A compact solution is the library's, up to null sets. -/
theorem IsSolution.ae_eq [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : Vec d → Mat d}
    (ha : AnomalousScaling.IsUniformlyElliptic U a) {ξ : Vec d} {s} (hs : IsSolution U a ξ s) :
    s.1 =ᵐ[volume.restrict U] AnomalousScaling.TwoLevel.solutionFun U hU a ha ξ 0 ∧
    s.2 =ᵐ[volume.restrict U] AnomalousScaling.solutionGrad U hU a ha ξ 0 := by
  obtain ⟨w, hw, hDw⟩ := (isH10_iff hU.1).mp hs.1
  let z := ZeroTraceSobolev.ofH10Function w
  have hvalue : ZeroTraceSobolev.toL2 z =ᵐ[volume.restrict U]
      fun x ↦ s.1 x - ξ ⬝ᵥ x := by
    rw [← hw]
    exact (zeroTrace_ofH10_ae w).1
  have hgradient : (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x)
      =ᵐ[volume.restrict U] s.2 := by
    filter_upwards [(zeroTrace_ofH10_ae w).2] with x hx
    change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x =
      w.toH1Function.grad x at hx
    rw [hx, hDw]
    change ξ + (s.2 x - ξ) = s.2 x
    abel
  have hweak : IsWeakSolution U a ξ 0 z := (weakSolution_zero_iff z).mpr (by
    intro v
    let : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU.2.1.measure_lt_top⟩
    have hsL2 (i : Fin d) : MemLp (fun x ↦ s.2 x i) 2 (volume.restrict U) := by
      have h := (hs.1.2.1 i).add (memLp_const (ξ i))
      exact h.ae_eq (Eventually.of_forall fun x ↦ by
        change s.2 x i - ξ i + ξ i = s.2 x i
        exact sub_add_cancel _ _)
    have hF (i : Fin d) : MemLp (fun x ↦ (a x *ᵥ s.2 x) i) 2 (volume.restrict U) := by
      change MemLp (fun x ↦ ∑ j, a x i j * s.2 x j) 2 (volume.restrict U)
      exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (hsL2 j)
    calc
      _ = ∫ x in U, (a x *ᵥ s.2 x) ⬝ᵥ
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x := by
        apply integral_congr_ae
        filter_upwards [hgradient] with x hx
        rw [hx]
      _ = 0 := pairing_zero_of_tests hU.1 hF hs.2 v)
  have hz := (eq_solution_iff U hU a ha ξ 0 z).mpr hweak
  constructor
  · filter_upwards [hvalue] with x hx
    change s.1 x = ξ ⬝ᵥ x + ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ 0) x
    rw [← hz, hx]
    abel
  · change s.2 =ᵐ[volume.restrict U] fun x ↦
      ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ 0)) x
    rw [← hz]
    exact hgradient.symm

end Bridge

end
end IntermittencyChallenge
end
