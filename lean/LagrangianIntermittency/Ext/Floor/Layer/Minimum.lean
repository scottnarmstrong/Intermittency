module

public import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Exports.HomogenizationP3
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Resolvent.Energy

/-! # The minimum principle inside a separating layer

Step 5 of Lemma 9.3 of `sections/06-floor.tex` uses compact sublevel sets
inside the domain enclosed by the layer. The energy test takes place in
the ambient cube, where zero-trace Poincaré is available. -/

public section

open MeasureTheory Homogenization Set Filter TopologicalSpace
open DivergenceFormProcess.Form SpontaneousStochasticity.Domain SpontaneousStochasticity.Resolvent
open scoped Topology

namespace LagrangianIntermittency.FloorLayer

/-- A continuous representative of a homogeneous solution with skew drift
inherits a lower bound from the frontier of a relatively compact open subset. -/
theorem floorLayer_minimum {d : ℕ} [NeZero d] {U Ω : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) (hsub : closure Ω ⊆ U)
    {ν : ℝ} (hν : 0 < ν) {k : CoeffField d}
    (hk : ∀ᵐ y ∂volume.restrict U, matTranspose (k y) = -k y)
    {u : H1Function U}
    (hu : IsScalarForcedWeakSolution (fun y ↦ ν • (1 : Mat d) + k y) U (fun _ ↦ 0) u)
    {f : Vec d → ℝ} (hf : ContinuousOn f U)
    (hfu : f =ᵐ[volume.restrict U] u.toFun)
    {b : ℝ} (hb : ∀ y ∈ frontier Ω, b ≤ f y) :
    ∀ y ∈ Ω, b ≤ f y := by
  intro y hy
  by_contra! hby
  obtain ⟨c, hyc, hcb⟩ := exists_between hby
  let K := closure Ω ∩ f ⁻¹' Iic c
  have hK : IsCompact K :=
    hcompact.of_isClosed_subset
      ((hf.mono hsub).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) inter_subset_left
  have hKΩ : K ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    exact (not_le_of_gt hcb) ((hb z ⟨hz.1, by rwa [hΩ.interior_eq]⟩).trans hz.2)
  have hΩU : Ω ⊆ U := subset_closure.trans hsub
  obtain ⟨χ, -, hχone⟩ := domain_exists_nonneg_cutoff ⟨Ω, hΩ⟩ hK hKΩ
  have hχU := χ.tsupport_subset.trans hΩU
  obtain ⟨p, hp, hpg⟩ := exists_h1_max_sub_const hU (-u) (-c)
  let W := p.mulContDiffHasCompactSupportToH10 hU χ.contDiff χ.hasCompactSupport hχU
  have hWfun := p.mulContDiffHasCompactSupportToH10_toFun hU χ.contDiff χ.hasCompactSupport hχU
  have hWgrad := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae
    p hU χ.contDiff χ.hasCompactSupport hχU
  have hgradient : ∀ᵐ z ∂volume.restrict U, W.toH1Function.grad z =
      (Ω ∩ {z | f z < c}).indicator (fun z ↦ -u.grad z) z := by
    filter_upwards [hWgrad, hpg, hfu] with z hprod htrunc hz
    have hcut (a : ℝ) (ha : (χ : Vec d → ℝ) =ᶠ[𝓝 z] fun _ ↦ a) :
        χ z = a ∧ fderiv ℝ (χ : Vec d → ℝ) z = 0 := by
      exact ⟨ha.eq_of_nhds, ha.fderiv_eq.trans (fderiv_const_apply a)⟩
    change f z = u.toFun z at hz
    have hneg : (-u).toFun z = -f z := by
      simp only [H1Function.neg_toFun, hz]
    have htrunc' : p.grad z = {z | f z < c}.indicator (fun z ↦ -u.grad z) z := by
      rw [htrunc, indicator_apply, indicator_apply, H1Function.neg_grad]
      simp only [mem_ofPred_eq, hneg, neg_lt_neg_iff]
    by_cases hzΩ : z ∈ Ω
    · by_cases hzc : f z < c
      · have hzK : z ∈ K := ⟨subset_closure hzΩ, hzc.le⟩
        obtain ⟨hone, hzero⟩ := hcut 1 (mem_interior_iff_mem_nhds.mp (hχone hzK))
        rw [indicator_of_mem (show z ∈ Ω ∩ {z | f z < c} from ⟨hzΩ, hzc⟩), hprod]
        ext i
        simp only [hone, hzero, one_mul, zero_apply, mul_zero, add_zero, htrunc',
          indicator_of_mem (show z ∈ {z | f z < c} from hzc)]
      · have hpz : p.toFun z = 0 := by
          rw [congrFun hp z, hneg, max_eq_right (by linarith only [le_of_not_gt hzc])]
        rw [indicator_of_notMem (show z ∉ Ω ∩ {z | f z < c} from fun h ↦ hzc h.2), hprod]
        ext i
        simp only [htrunc', indicator_of_notMem (show z ∉ {z | f z < c} from hzc),
          hpz, Pi.zero_apply, mul_zero, zero_mul, add_zero]
    · have hzs : z ∉ tsupport (χ : Vec d → ℝ) := fun h ↦ hzΩ (χ.tsupport_subset h)
      have hout : ∀ᶠ z' in 𝓝 z, z' ∉ tsupport (χ : Vec d → ℝ) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hzs
      obtain ⟨hval, hder⟩ := hcut 0 (hout.mono fun _ hz' ↦ image_eq_zero_of_notMem_tsupport hz')
      rw [indicator_of_notMem (show z ∉ Ω ∩ {z | f z < c} from fun h ↦ hzΩ h.1), hprod]
      ext i
      simp only [hval, hder, zero_apply, mul_zero, zero_mul, add_zero, Pi.zero_apply]
  have htest := hu.2 W
  simp only [zero_mul, integral_zero] at htest
  have henergy := killedWeak_gradient_energy (nu := ν) hk W.toH1Function
  have hz : ν * ‖W.toH1Function.gradToHilbertVectorL2‖ ^ 2 = 0 := by
    rw [← henergy]
    calc
      _ = ∫ z in U, -vecDot (matVecMul (ν • (1 : Mat d) + k z) (u.grad z)) (W.toH1Function.grad z) := by
        apply integral_congr_ae
        filter_upwards [hgradient] with z hz
        rw [hz]
        by_cases hm : z ∈ Ω ∩ {z | f z < c}
        · simp only [indicator_of_mem hm, matVecMul_neg, vecDot_neg_left]
        · simp only [indicator_of_notMem hm, vecDot_zero_right, neg_zero]
      _ = 0 := by rw [integral_neg, htest, neg_zero]
  have hnorm := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hν.ne')
  have hgzero : W.toH1Function.gradToVectorL2 = 0 := by
    have hg := congrArg (hilbertVectorL2ToVectorL2 (U := U)) (norm_eq_zero.mp hnorm)
    simpa only [H1Function.gradToHilbertVectorL2, H1Function.gradToVectorL2,
      hilbertVectorL2ToVectorL2_toHilbertVectorL2, map_zero] using hg
  have hWzero' := H10Function.toScalarL2_eq_zero_of_gradToVectorL2_eq_zero_of_exists_poincare_constant
    (H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU) W hgzero
  have hfae : ∀ᵐ z ∂volume.restrict Ω, c ≤ f z := by
    have hWae : ∀ᵐ z ∂volume.restrict U, W.toH1Function.toFun z = 0 := by
      filter_upwards [W.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict U)] with z hz hz0
      rw [hWzero', hz0, Pi.zero_apply] at hz
      exact hz.symm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩU hWae,
      ae_restrict_of_ae_restrict_of_subset hΩU hfu, ae_restrict_mem hΩ.measurableSet] with z hzero hz hzΩ
    by_contra! hzc
    have hχz := interior_subset (hχone (show z ∈ K from ⟨subset_closure hzΩ, hzc.le⟩))
    change χ z = 1 at hχz
    change W.toH1Function.toFun z = 0 at hzero
    have hneg : (-u).toFun z = -f z := by
      have hz' : f z = u.toFun z := hz
      simp only [H1Function.neg_toFun, hz']
    rw [congrFun hWfun z, hχz, one_mul, congrFun hp z, hneg] at hzero
    have hle := le_max_left (-f z - -c) 0
    rw [hzero] at hle
    linarith only [hzc, hle]
  have heq : (fun z ↦ max c (f z)) =ᵐ[volume.restrict Ω] f :=
    hfae.mono fun _ hz ↦ max_eq_right hz
  have hfc := hf.mono hΩU
  have hpoint := Measure.eqOn_open_of_ae_eq heq hΩ (continuous_max.comp_continuousOn (continuousOn_const.prodMk hfc)) hfc hy
  exact (not_le_of_gt hyc) ((le_max_left c (f y)).trans_eq hpoint)

end LagrangianIntermittency.FloorLayer
