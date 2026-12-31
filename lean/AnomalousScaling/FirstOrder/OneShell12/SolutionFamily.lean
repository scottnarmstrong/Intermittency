module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Weighted.Basic.Homogeneity
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # A jointly measurable version of a family of solutions

The measurability convention of AZ `sections/05-preliminaries.tex:29` for the solutions
`w₀ = F(V,ξ₀,0;η₀)` of `13:293`: if the field and the datum are measurable for a σ-algebra `G`,
then the solutions have a version which is jointly measurable in `G` and the point.
-/

public section

open MeasureTheory Homogenization Filter TopologicalSpace DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal Topology

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A measurable family of elements of `L²` has a jointly measurable version. -/
private theorem oneShell_exists_measurable_version {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {ν : Measure α} [SecondCountableTopology (Lp ℝ 2 ν)]
    {f : Ω → Lp ℝ 2 ν} (hf : StronglyMeasurable f) :
    ∃ Φ : Ω × α → ℝ, Measurable Φ ∧ ∀ ω, (fun x ↦ Φ (ω, x)) =ᵐ[ν] f ω := by
  classical
  set e : ℕ → Lp ℝ 2 ν := denseSeq _ with he
  have hex : ∀ (n : ℕ) (ω : Ω), ∃ i, ‖e i - f ω‖ₑ < (2 : ℝ≥0∞)⁻¹ ^ n := fun n ω ↦ by
    obtain ⟨i, hi⟩ := (denseRange_denseSeq (Lp ℝ 2 ν)).exists_mem_open
      (Metric.isOpen_eball (x := f ω) (r := (2 : ℝ≥0∞)⁻¹ ^ n))
      ⟨f ω, Metric.mem_eball_self (ENNReal.pow_pos (by norm_num) _)⟩
    refine ⟨i, ?_⟩
    rwa [Metric.mem_eball, edist_eq_enorm_sub] at hi
  set N : ℕ → Ω → ℕ := fun n ω ↦ Nat.find (hex n ω) with hN
  have hNm : ∀ n, Measurable (N n) := fun n ↦ measurable_find (hex n) fun i ↦
    measurableSet_lt ((stronglyMeasurable_const.sub hf).enorm) measurable_const
  set g : ℕ × α → ℝ := fun p ↦ e p.1 p.2 with hg
  have hgm : Measurable g := measurable_from_prod_countable_right fun i ↦
    (Lp.stronglyMeasurable (e i)).measurable
  set F : ℕ → Ω × α → ℝ := fun n p ↦ g (N n p.1, p.2) with hF
  have hFm : ∀ n, Measurable (F n) := fun n ↦
    hgm.comp (((hNm n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p ↦ liminf (fun n ↦ F n p) atTop, Measurable.liminf hFm, fun ω ↦ ?_⟩
  set D : ℕ → α → ℝ≥0∞ := fun n x ↦ ‖F n (ω, x) - f ω x‖ₑ ^ 2 with hD
  have hDm : ∀ n, AEMeasurable (D n) ν := fun n ↦
    (((hFm n).comp measurable_prodMk_left).aemeasurable.sub
      (Lp.aestronglyMeasurable (f ω)).aemeasurable).enorm.pow_const 2
  have hDint : ∀ n, ∫⁻ x, D n x ∂ν ≤ ((2 : ℝ≥0∞)⁻¹ ^ n) ^ 2 := fun n ↦ by
    have h : eLpNorm (fun x ↦ F n (ω, x) - f ω x) 2 ν < (2 : ℝ≥0∞)⁻¹ ^ n := by
      refine lt_of_eq_of_lt ?_ (Nat.find_spec (hex n ω))
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (e (N n ω)) (f ω)).symm
    have hsm : AEStronglyMeasurable (fun x ↦ F n (ω, x) - f ω x) ν :=
      (((hFm n).comp measurable_prodMk_left).aestronglyMeasurable).sub
        (Lp.aestronglyMeasurable (f ω))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm] at h
    have h' := pow_le_pow_left' h.le 2
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h'
    norm_num at h'
    simpa only [hD, ENNReal.inv_pow] using h'
  have hsum : ∫⁻ x, ∑' n, D n x ∂ν ≠ ∞ := by
    rw [lintegral_tsum hDm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hDint)
    have h : ∀ n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ n) ^ 2 = ((2 : ℝ≥0∞)⁻¹ ^ 2) ^ n := fun n ↦ by
      rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [h]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.inv_pow]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hDm) hsum] with x hx
  have h0 : Tendsto (fun n ↦ D n x) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h1 : Tendsto (fun n ↦ ‖F n (ω, x) - f ω x‖ₑ) atTop (𝓝 0) := by
    have h := h0.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun n ↦ ?_
    rw [hD]
    dsimp only
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 : Tendsto (fun n ↦ F n (ω, x)) atTop (𝓝 (f ω x)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [edist_eq_enorm_sub] using h1
  exact h2.liminf_eq

/-- Two `H¹` solutions of `-∇·a∇u = 0` with the same affine data agree, so any of them is
`ℓ_ξ` plus the zero-trace solution. -/
private theorem oneShell_solution_ae_eq [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) (ξ : Vec d) {w : H1Function U}
    (hw : IsDivFormWeakSolutionOn a U w 0)
    (hbc : ∃ z : H10Function U, z.toH1Function.toFun =ᵐ[volume.restrict U]
      fun y ↦ w.toFun y - vecDot ξ y) :
    w.toFun =ᵐ[volume.restrict U]
      fun y ↦ vecDot ξ y + ZeroTraceSobolev.toL2 (solutionZeroTrace U hd a ha ξ 0) y := by
  obtain ⟨u, ⟨ψ, hψ⟩, hu2, -, hu⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hd a ha ξ 0 _).1 rfl)
  obtain ⟨z, hz⟩ := hbc
  set δ : H10Function U := z - ψ with hδ
  have hfun : δ.toH1Function.toFun =ᵐ[volume.restrict U] (w - u).toFun := by
    filter_upwards [hz] with y hy
    have h1 : δ.toH1Function.toFun y
        = z.toH1Function.toFun y + (-1) * ψ.toH1Function.toFun y := rfl
    rw [h1, H1Function.sub_toFun, hy, hψ]
    dsimp only
    ring
  have hgrad : δ.toH1Function.grad =ᵐ[volume.restrict U] fun y ↦ w.grad y - u.grad y := by
    filter_upwards [Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isOpen hfun] with y hy
    rw [hy, H1Function.sub_grad]
  have hflux : ∀ v : H1Function U, Integrable
      (fun y ↦ vecDot (matVecMul (a y) (v.grad y)) (δ.toH1Function.grad y))
      (volume.restrict U) := fun v ↦ by
    refine integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2) ?_
      (δ.toH1Function.gradMemL2 i)
    exact memLp_finsetSum (μ := volume.restrict U) (p := 2) Finset.univ
      (f := fun j y ↦ a y i j * v.grad y j) fun j _ ↦ (ha.1 i j).mul (v.gradMemL2 j)
  have h0w : ∫ y in U, vecDot (matVecMul (a y) (w.grad y)) (δ.toH1Function.grad y) = 0 := by
    rw [hw δ]
    simp [vecDot]
  have h0u : ∫ y in U, vecDot (matVecMul (a y) (u.grad y)) (δ.toH1Function.grad y) = 0 := by
    rw [hu δ, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with y hy
    rw [hy]
    simp [vecDot]
  have hform : ∫ y in U, vecDot (matVecMul (a y) (δ.toH1Function.grad y))
      (δ.toH1Function.grad y) = 0 := by
    rw [← sub_zero (0 : ℝ)]
    nth_rw 1 [← h0w]
    rw [← h0u, ← integral_sub (hflux w) (hflux u)]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with y hy
    rw [hy]
    simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  have hg0 : δ.toH1Function.grad =ᵐ[volume.restrict U] 0 := by
    obtain ⟨lam, hlam, hco⟩ := ha.2
    have hsq : Integrable (fun y ↦ vecNormSq (δ.toH1Function.grad y)) (volume.restrict U) := by
      simp only [vecNormSq, vecDot]
      exact integrable_finsetSum _ fun i _ ↦
        (δ.toH1Function.gradMemL2 i).integrable_mul (δ.toH1Function.gradMemL2 i)
    have hle : ∫ y in U, lam * vecNormSq (δ.toH1Function.grad y) ≤ 0 := by
      rw [← hform]
      refine integral_mono_ae (hsq.const_mul _) (hflux δ.toH1Function) ?_
      filter_upwards [hco] with y hy
      refine (hy _).trans_eq ?_
      simp only [vecDot, mul_comm]
    have h0 : ∫ y in U, vecNormSq (δ.toH1Function.grad y) = 0 := by
      rw [integral_const_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hlam)
        (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _) hsq).1 h0]
      with y hy
    exact vecNormSq_eq_zero hy
  have hval : δ.toH1Function.toFun =ᵐ[volume.restrict U] 0 := by
    obtain ⟨C, hC, hp⟩ := Model.exists_poincare_zeroTraceSobolev hd.1 hd.2.1
    have hgr : ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function δ) = 0 := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      refine Lp.ext ?_
      filter_upwards [δ.toH1Function.coeFn_gradToHilbertVectorL2, hg0,
        Lp.coeFn_zero (HilbertVec d) 2 (volume.restrict U)] with y h1 h2 h3
      rw [h1, h3]
      change HilbertVec.ofVec (δ.toH1Function.grad y) = 0
      rw [h2]
      rfl
    have h := hp (ZeroTraceSobolev.ofH10Function δ)
    rw [hgr, norm_zero, mul_zero, norm_le_zero_iff, ZeroTraceSobolev.toL2_ofH10Function] at h
    have h' := δ.toH1Function.coeFn_toScalarL2
    rw [h] at h'
    exact h'.symm.trans (Lp.coeFn_zero _ _ _)
  filter_upwards [hval, hfun, hu2] with y h1 h2 h3
  have h4 : w.toFun y - u.toFun y = 0 := by
    have h5 : (w - u).toFun y = 0 := Eq.trans h2.symm h1
    rwa [H1Function.sub_toFun] at h5
  rw [sub_eq_zero.1 h4, h3]

/-- The solutions `F(V,ξ(ω),0;η(ω))` of a measurable family have a jointly measurable version. -/
theorem oneShell_exists_measurable_solution [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {η : Ω → CoeffField d}
    (hηm : ∀ i j, Measurable fun p : Vec d × Ω ↦ η p.2 p.1 i j)
    (hη : ∀ ω, IsUniformlyElliptic U (η ω)) {ξ : Ω → Vec d} (hξ : Measurable ξ)
    (w : Ω → H1Function U) (hw : ∀ ω, IsDivFormWeakSolutionOn (η ω) U (w ω) 0)
    (hbc : ∀ ω, ∃ z : H10Function U, z.toH1Function.toFun =ᵐ[volume.restrict U]
      fun y ↦ (w ω).toFun y - vecDot (ξ ω) y) :
    ∃ Φ : Ω × Vec d → ℝ, Measurable Φ ∧
      ∀ ω, (fun x ↦ Φ (ω, x)) =ᵐ[volume.restrict U] (w ω).toFun := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hd.2.1.measure_lt_top.ne
  have hsol := LocalStability.stronglyMeasurable_solutionZeroTrace_of_prod hd hηm hη hξ
    (0 : VectorL2 U)
  obtain ⟨Ψ, hΨm, hΨ⟩ := oneShell_exists_measurable_version
    ((ZeroTraceSobolev.toL2 (U := U)).continuous.comp_stronglyMeasurable hsol)
  refine ⟨fun p ↦ vecDot (ξ p.1) p.2 + Ψ p, ?_, fun ω ↦ ?_⟩
  · refine Measurable.add (Finset.measurable_sum _ fun i _ ↦ ?_) hΨm
    exact ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  · filter_upwards [hΨ ω, oneShell_solution_ae_eq hU hd (hη ω) (ξ ω) (hw ω) (hbc ω)]
      with y h1 h2
    rw [h2, h1]

end AnomalousScaling.FirstOrder
