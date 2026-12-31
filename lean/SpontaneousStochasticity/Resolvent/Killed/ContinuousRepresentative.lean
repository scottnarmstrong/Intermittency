module

public import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.LocalBoundaryEstimate
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm

/-!
# Continuity of continuous representatives in viscosity

Local half-Hölder bounds for the scalar residual are uniform as the
viscosity varies locally away from zero. The Sobolev-class limit then
determines the pointwise limit, including on the cube boundary.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory Filter Topology
open DivergenceFormProcess.Form ZeroTraceSobolev
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma lam : ℝ}

omit [NeZero d] in
private theorem killed_openCube_axis (z : Vec d) (r : ℝ) :
    openCube z r = axisCube (fun i => z i - r / 2) r := by
  unfold openCube axisCube
  congr 1
  funext i
  congr 1
  ring

omit [NeZero d] in
private theorem killed_axisCube_closure (z : Vec d) {r : ℝ} (hr : 0 < r) :
    closure (axisCube z r) = {y | MemAxisCubeClosure z r y} := by
  unfold axisCube
  rw [closure_pi_set]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq, MemAxisCubeClosure]
  have hi (i : Fin d) : z i ≠ z i + r := ne_of_lt (lt_add_of_pos_right _ hr)
  simp only [closure_Ioo (hi _), Set.mem_Icc]

private theorem killed_boundary_local_centered (hd : 2 ≤ d) (z : Vec d)
    {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 < m)
    {k : CoeffField d} (hk : ∀ y, matTranspose (k y) = -k y) (hkm : Measurable k)
    (hc : ContinuousOn k (closure (openCube z r)))
    (x : Vec d) (hx : x ∈ closure (openCube z r)) :
    let Q := openCube z r
    ∃ R > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {nu M : ℝ}, m ≤ nu → 0 ≤ M →
      ∀ {g : Vec d → ℝ}, MemLp g ∞ (volume.restrict Q) →
      (∀ᵐ y ∂volume.restrict Q, |g y| ≤ M) →
      ∀ (u : H10Function Q),
      IsScalarForcedWeakSolution (fun y => nu • (1 : Mat d) + k y) Q g u.toH1Function →
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall x R) ∧
        V =ᵐ[volume.restrict (euclideanBall x R ∩ Q)] u.toH1Function.toFun ∧
        EuclideanHolderBoundOn (euclideanBall x R) (1 / 2)
          (C * (‖u.toH1Function.gradToHilbertVectorL2‖ + M)) V := by
  dsimp only
  revert hc hx
  rw [killed_openCube_axis z r, killed_axisCube_closure _ hr]
  intro hc hx
  exact killed_boundary_local_scalar_estimate hd _ hr hm hk hkm hc x hx

omit [NeZero d] in
private theorem killed_rep_local_eq {Q B : Set (Vec d)}
    (hQ : IsOpen Q) (hB : IsOpen B)
    {v : C(closure Q, ℝ)} {V : Vec d → ℝ} (hV : ContinuousOn V B)
    (hEq : ∀ᵐ y ∂volume.restrict (B ∩ Q), ∀ hy : y ∈ closure Q, v ⟨y, hy⟩ = V y) :
    ∀ x : closure Q, (x : Vec d) ∈ B → v x = V x := by
  classical
  let v' (y : Vec d) : ℝ := if hy : y ∈ closure Q then v ⟨y, hy⟩ else 0
  have he (y : Vec d) (hy : y ∈ closure Q) : v' y = v ⟨y, hy⟩ := dite_eq_left hy
  have hc : ContinuousOn v' (closure Q) := by
    refine continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr ?_)
    exact fun y => (he y y.property).symm
  have ha : v' =ᵐ[volume.restrict (B ∩ Q)] V := by
    filter_upwards [hEq, ae_restrict_mem (hB.inter hQ).measurableSet] with y hy hyB
    rw [he y (subset_closure hyB.2)]
    exact hy _
  have hOn := Measure.eqOn_open_of_ae_eq ha (hB.inter hQ)
    (hc.mono (fun _ hy => subset_closure hy.2)) (hV.mono Set.inter_subset_left)
  have hext := hOn.of_subset_closure (hc.mono (Set.inter_subset_right : B ∩ closure Q ⊆ _))
    (hV.mono Set.inter_subset_left) (Set.inter_subset_inter_right B subset_closure) hB.inter_closure
  intro x hx
  rw [← he x x.property]
  exact hext ⟨hx, x.property⟩

private theorem killed_residual_bound {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {k : CoeffField d} {nu M : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ y ∂volume.restrict Q, matTranspose (k y) = -k y) (hM : 0 ≤ M)
    (f : ScalarL2 Q) (hfM : ∀ᵐ y ∂volume.restrict Q, |f y| ≤ M)
    (u : H10Function Q)
    (hu : IsScalarForcedWeakSolution (fun y => nu • (1 : Mat d) + k y) Q
      (fun y => f y - lam * u.toH1Function.toFun y) u.toH1Function) :
    ∀ᵐ y ∂volume.restrict Q, |f y - lam * u.toH1Function.toFun y| ≤ 2 * M := by
  rcases hlam.eq_or_lt with hz | hp
  · rw [← hz]
    simpa only [zero_mul, sub_zero] using hfM.mono (fun _ hf => hf.trans (by linarith only [hM]))
  · have hh := killedWeak_abs_le hQ hnu hp hk u hu hM hfM
    filter_upwards [hfM, hh] with y hy hyu
    have huM : |lam * u.toH1Function.toFun y| ≤ M := by
      rw [abs_mul, abs_of_nonneg hlam]
      calc
        _ ≤ lam * (lam⁻¹ * M) := mul_le_mul_of_nonneg_left hyu hlam
        _ = M := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    exact (abs_sub _ _).trans ((add_le_add hy huM).trans_eq (two_mul M).symm)

private theorem killed_weak_rep_local_holder (hd : 2 ≤ d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) {m : ℝ} (hm : 0 < m)
    {k : CoeffField d} (hk : ∀ y, matTranspose (k y) = -k y) (hkm : Measurable k)
    (hkc : ContinuousOn k (closure (openCube z r))) (x : closure (openCube z r)) :
    let Q := openCube z r
    ∃ R > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ν : Set.Ioi (0 : ℝ)), m ≤ (ν : ℝ) →
      ∀ (f : ScalarL2 Q) {M : ℝ}, 0 ≤ M →
      (∀ᵐ y ∂volume.restrict Q, |f y| ≤ M) →
      ∀ (U : ZeroTraceSobolev Q) (V : C(closure Q, ℝ)),
      IsAlphaShiftedWeakSolution (fun y => (ν : ℝ) • (1 : Mat d) + k y) Q lam f U →
      (∀ᵐ t ∂volume.restrict Q, ∀ ht : t ∈ closure Q, toL2 U t = V ⟨t, ht⟩) →
      ∀ y : closure Q, (y : Vec d) ∈ euclideanBall (x : Vec d) R →
        |V y - V x| ≤ C * (‖gradient U‖ + 2 * M) *
          euclideanNorm ((y : Vec d) - (x : Vec d)) ^ (1 / 2 : ℝ) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  obtain ⟨R, hR, C, hC, hlocal⟩ := killed_boundary_local_centered hd z hr hm
    hk hkm hkc (x : Vec d) x.property
  refine ⟨R, hR, C, hC, ?_⟩
  intro ν hnu f M hM hfM U V hweak hAE y hy
  obtain ⟨u, hclass⟩ := killed_exists_h10_lift hQ U
  have hu := (killed_weak_lift_iff hQ f u).1 (hclass.symm ▸ hweak)
  let g (t : Vec d) := f t - lam * u.toH1Function.toFun t
  have hgM := killed_residual_bound (killed_openCube_domain z r) ν.property hlam
    (Eventually.of_forall hk) hM f hfM u hu
  have hg : MemLp g ∞ (volume.restrict Q) :=
    memLp_top_of_bound hu.1.aestronglyMeasurable (2 * M) (by simpa only [Real.norm_eq_abs] using hgM)
  obtain ⟨W, hWc, hWae, hWH⟩ := hlocal hnu (by positivity : 0 ≤ 2 * M) hg hgM u hu
  have he : ∀ᵐ y ∂volume.restrict (euclideanBall (x : Vec d) R ∩ Q),
      ∀ hy : y ∈ closure Q, V ⟨y, hy⟩ = W y := by
    rw [← hclass, toL2_ofH10Function] at hAE
    filter_upwards [hWae,
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hAE,
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right u.toH1Function.coeFn_toScalarL2]
      with t ht htV htu htQ
    exact (htV htQ).symm.trans (htu.trans ht.symm)
  have hEq := killed_rep_local_eq (killed_openCube_domain z r).isOpen
    (isOpen_euclideanBall (x : Vec d) R) hWc he
  have hxball : (x : Vec d) ∈ euclideanBall (x : Vec d) R :=
    center_mem_euclideanBall (x : Vec d) hR
  change |V y - V x| ≤ C * (‖gradient U‖ + 2 * M) * _
  rw [hEq y hy, hEq x hxball, ← show ofH10Function u = U from hclass, gradient_ofH10Function]
  exact hWH (y : Vec d) hy (x : Vec d) hxball

omit [NeZero d] in
private theorem killed_euclidean_modulus_small (x : Vec d) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (K : ℝ) :
    ∃ δ > 0, ∀ y : Vec d, dist y x < δ →
      y ∈ euclideanBall x R ∧ K * euclideanNorm (y - x) ^ (1 / 2 : ℝ) < ε := by
  have hs : Continuous (fun y : Vec d => y - x) := continuous_id.sub continuous_const
  have hdc : Continuous (fun y : Vec d => euclideanNorm (y - x)) :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_euclideanNorm.comp hs
  have hdc0 : euclideanNorm (x - x) = 0 := by rw [sub_self, euclideanNorm_zero]
  have hδ₁ : ∀ᶠ y : Vec d in 𝓝 x, euclideanNorm (y - x) < R := by
    apply (tendsto_order.1 (hdc.continuousAt (x := x))).2
    simpa only [hdc0] using hR
  have hdc' : Continuous (fun y : Vec d => K * euclideanNorm (y - x) ^ (1 / 2 : ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp hdc)
  have hδ₂ : ∀ᶠ y : Vec d in 𝓝 x, K * euclideanNorm (y - x) ^ (1 / 2 : ℝ) < ε := by
    apply (tendsto_order.1 (hdc'.continuousAt (x := x))).2
    simpa only [hdc0, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using hε
  refine Metric.eventually_nhds_iff.1 ((hδ₁.and hδ₂).mono fun y hy => ?_)
  exact ⟨(Algsuperdiff.Section3.Provider.Diffusivity.Corrector.mem_euclideanBall_iff_euclideanNorm_lt
    hR.le).2 hy.1, hy.2⟩

private theorem killed_weak_rep_eventually_modulus (hd : 2 ≤ d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    {k : CoeffField d} (hk : ∀ y, matTranspose (k y) = -k y) (hkm : Measurable k)
    (hkc : ContinuousOn k (closure (openCube z r)))
    (f : Set.Ioi (0 : ℝ) → ScalarL2 (openCube z r))
    (U : Set.Ioi (0 : ℝ) → ZeroTraceSobolev (openCube z r))
    (V : Set.Ioi (0 : ℝ) → C(closure (openCube z r), ℝ))
    (hweak : ∀ ν : Set.Ioi (0 : ℝ), IsAlphaShiftedWeakSolution
      (fun y => (ν : ℝ) • (1 : Mat d) + k y) (openCube z r) lam (f ν) (U ν))
    (hAE : ∀ ν, ∀ᵐ y ∂volume.restrict (openCube z r), ∀ hy : y ∈ closure (openCube z r),
      toL2 (U ν) y = V ν ⟨y, hy⟩)
    (ν₀ : Set.Ioi (0 : ℝ)) (x : closure (openCube z r)) {ε : ℝ} (hε : 0 < ε)
    (hU : ContinuousAt U ν₀)
    (hfBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ μ in 𝓝 ν₀,
      ∀ᵐ y ∂volume.restrict (openCube z r), |f μ y| ≤ M) :
    ∃ δ > 0, ∀ᶠ ν in 𝓝 ν₀, ∀ y : closure (openCube z r),
      dist (y : Vec d) (x : Vec d) < δ → |V ν y - V ν x| < ε := by
  let m := (ν₀ : ℝ) / 2
  have hm : 0 < m := half_pos ν₀.property
  have hν : ∀ᶠ ν : Set.Ioi (0 : ℝ) in 𝓝 ν₀, m ≤ (ν : ℝ) :=
    ((tendsto_order.1 (continuous_subtype_val.continuousAt (x := ν₀))).1 m
      (half_lt_self ν₀.property)).mono fun _ h => h.le
  let N := ‖gradient (U ν₀)‖ + 1
  have hN : ∀ᶠ ν in 𝓝 ν₀, ‖gradient (U ν)‖ ≤ N :=
    ((tendsto_order.1 ((gradient.continuous.continuousAt.comp hU).norm)).2 N
      (lt_add_one _)).mono fun _ h => h.le
  obtain ⟨M, hM, hF⟩ := hfBound
  obtain ⟨R, hR, C, hC, hlocal⟩ := killed_weak_rep_local_holder hd z hr hlam hm hk hkm hkc x
  let K := C * (N + 2 * M)
  obtain ⟨δ, hδ, hδb⟩ := killed_euclidean_modulus_small (x : Vec d) hR hε K
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hν, hN, hF] with ν hnu hn hfM y hy
  obtain ⟨hyR, hsmall⟩ := hδb (y : Vec d) hy
  have h := hlocal ν hnu (f ν) hM hfM (U ν) (V ν) (hweak ν) (hAE ν) y hyR
  have hc : C * (‖gradient (U ν)‖ + 2 * M) ≤ K :=
    mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hC
  exact (h.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (euclideanNorm_nonneg _) _))).trans_lt hsmall

/-- A family of continuous representatives of the weak Dirichlet solutions
is jointly continuous when the loads converge with a locally uniform bound. -/
theorem killed_weakFamily_continuous_rep (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) {k : CoeffField d} (hk : ∀ y, matTranspose (k y) = -k y)
    (hkm : Measurable k) (hkc : ContinuousOn k (closure (openCube z r)))
    (f : Set.Ioi (0 : ℝ) → ScalarL2 (openCube z r))
    (U : Set.Ioi (0 : ℝ) → ZeroTraceSobolev (openCube z r))
    (V : Set.Ioi (0 : ℝ) → C(closure (openCube z r), ℝ))
    (hweak : ∀ ν : Set.Ioi (0 : ℝ), IsAlphaShiftedWeakSolution
      (fun y => (ν : ℝ) • (1 : Mat d) + k y) (openCube z r) lam (f ν) (U ν))
    (hAE : ∀ ν, ∀ᵐ y ∂volume.restrict (openCube z r), ∀ hy : y ∈ closure (openCube z r),
      toL2 (U ν) y = V ν ⟨y, hy⟩)
    (hU : Continuous U)
    (hfBound : ∀ ν, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ μ in 𝓝 ν,
      ∀ᵐ y ∂volume.restrict (openCube z r), |f μ y| ≤ M) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × closure (openCube z r) => V p.1 p.2) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨ν₀, x⟩
  apply killed_continuousAt_rep_eval (killed_openCube_domain z r) hAE ν₀ x
    (toL2.continuous.comp hU).continuousAt
  intro ε hε
  exact killed_weak_rep_eventually_modulus hd z hr hlam hk hkm hkc f U V hweak hAE ν₀ x hε
    hU.continuousAt (hfBound ν₀)

/-- Joint continuity in viscosity and start for a family of bounded loads
that converges in L² and is locally uniformly bounded in L∞. -/
theorem killedResolventRep_continuous_viscosity_of_load (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (f : Set.Ioi (0 : ℝ) → ScalarL2 (openCube z r)) (hf : Continuous f)
    (hfTop : ∀ ν, MemLp (f ν) ∞ (volume.restrict (openCube z r)))
    (hfBound : ∀ ν, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ μ in 𝓝 ν,
      ∀ᵐ y ∂volume.restrict (openCube z r), |f μ y| ≤ M) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × closure (openCube z r) =>
      killedResolventRep hd hgamma j z hr p.1.property hlam (f p.1) (hfTop p.1) p.2) := by
  let Q := openCube z r
  let P := Set.Ioi (0 : ℝ)
  let V (ν : P) := killedResolventRep hd hgamma j z hr ν.property hlam (f ν) (hfTop ν)
  let U (ν : P) := killedResolvent hgamma j z r ν.property hlam (f ν)
  let F (ν : P) : P × ScalarL2 Q := (ν, f ν)
  have hF : Continuous F := continuous_id.prodMk hf
  let R (p : P × ScalarL2 Q) := killedResolvent hgamma j z r p.1.property hlam p.2
  have hR : Continuous R := killedResolvent_continuous_class hgamma j z r hlam
  have hU : Continuous U := by
    change Continuous (R ∘ F)
    exact hR.comp hF
  have hAE (ν : P) :
      ∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, toL2 (U ν) y = V ν ⟨y, hy⟩ :=
    ((killedResolventRep_spec hd hgamma j z hr ν.property hlam (f ν) (hfTop ν) _).2 rfl).2
  have hk := killed_anchoredStream_skew hgamma j
  have hkc := killed_anchoredStream_continuous hgamma j
  exact killed_weakFamily_continuous_rep hd z hr hlam hk hkc.measurable hkc.continuousOn f U V
    (fun ν => (killedResolvent_weak_iff hgamma j z r ν.property hlam (f ν) _).2 rfl)
    hAE hU hfBound

/-- At fixed bounded load the continuous representative is jointly
continuous in viscosity and start, including at zero discount. -/
theorem killedResolventRep_continuous_viscosity (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × closure (openCube z r) =>
      killedResolventRep hd hgamma j z hr p.1.property hlam f hf p.2) := by
  apply killedResolventRep_continuous_viscosity_of_load hd hgamma j z hr hlam (fun _ => f)
    continuous_const (fun _ => hf)
  intro _
  refine ⟨(eLpNorm f ∞ (volume.restrict (openCube z r))).toReal, ENNReal.toReal_nonneg, Eventually.of_forall fun _ => ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (openCube z r))] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top hf.aestronglyMeasurable])

end SpontaneousStochasticity.Resolvent
