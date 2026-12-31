module

public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Model.Basic.Domains
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Truncation.MatchedTrace
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import AZCondensed.Prelim.DirichletMap.Boundary

/-! # Affine solutions on cubes
Adapted from `AnomalousScaling/Weighted/Basic/Affine.lean` (maximum principle).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

theorem affine_cube_domain (y : Vec d) (j : ℤ) :
    IsOpenBoundedConvexDomain (cube y j) := by
  rw [Prelim.cube_eq_axisCube]
  exact isOpenBoundedConvexDomain_axisCube _ _

/-- The solution admits an affine lift with the required zero trace and weak equation. -/
theorem affine_solution_rep [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) [IsFiniteMeasure (volumeMeasureOn U)]
    (hD : IsOpen U ∧ Bornology.IsBounded U)
    (a : CoeffField d) (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ w : H10Function U,
      let L := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ
      let F := L + w.toH1Function
      F.toFun =ᵐ[volume.restrict U] solutionFun U hD a ha ξ 0 ∧
      F.grad =ᵐ[volume.restrict U] solutionGrad U hD a ha ξ 0 ∧
      IsDivFormWeakSolutionOn a U F 0 := by
  let z := solutionZeroTrace U hD a ha ξ 0
  obtain ⟨w, hwv, hwg⟩ := ZeroTraceSobolev.exists_h10Function hU z
  have hgw : w.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    rw [← hwg]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 w.toH1Function.gradToHilbertVectorL2,
      w.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · filter_upwards [w.toH1Function.coeFn_toScalarL2] with x hx
    rw [solutionFun, ← hwv, hx, H1Function.add_toFun]
    change _ + _ = _
    rw [H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  · filter_upwards [hgw] with x hx
    simp only [H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad,
      solutionGrad, hx]
    rfl
  · intro t
    have hgt : t.toH1Function.grad =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 t.toH1Function.gradToHilbertVectorL2,
        t.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
      rw [hx, hy]
      rfl
    have h := (eq_solution_iff U hD a ha ξ 0 z).1 rfl (ZeroTraceSobolev.ofH10Function t)
    have hz : (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function t)) x)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx]
      exact vecDot_zero_left _
    rw [hz, neg_zero] at h
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hgw, hgt] with x hx hy
    simp only [H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad, hx, hy]

private theorem affine_ae_le_of_trace [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {u v : H1Function U}
    (hsol : IsDivFormWeakSolutionOn a U u 0)
    (hmatch : MemH10 U fun x ↦ u x - v x) {B : ℝ} (hv : ∀ x ∈ U, v x ≤ B) :
    ∀ᵐ x ∂volume.restrict U, u x ≤ B := by
  obtain ⟨φ, hφ⟩ := memH10_max_sub_matched hU u v hmatch B
  obtain ⟨m, hmfun, hmgrad⟩ := exists_h1_max_sub_const hU u B
  have hfun : φ.toH1Function.toFun =ᵐ[volume.restrict U] m.toFun := by
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    rw [hφ, hmfun]
    simp only [max_eq_right (sub_nonpos.2 (hv x hx)), sub_zero]
  have hgrad := (Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isOpen hfun).trans hmgrad
  obtain ⟨lam, hlam, hell⟩ := ha.2
  set G := φ.toH1Function.grad
  have hsq : Integrable (fun x ↦ vecNormSq (G x)) (volume.restrict U) :=
    integrableOn_vecDot_of_memVectorL2 φ.toH1Function.grad_memVectorL2
      φ.toH1Function.grad_memVectorL2
  have haG : MemVectorL2 U (fun x ↦ matVecMul (a x) (G x)) :=
    DirichletMap.memVectorL2_coeff_mul ha φ.toH1Function.grad_memVectorL2
  have hint := integrableOn_vecDot_of_memVectorL2 φ.toH1Function.grad_memVectorL2 haG
  have hE : ∫ x in U, vecDot (G x) (matVecMul (a x) (G x)) = 0 := by
    calc
      _ = ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (G x) := by
        apply integral_congr_ae
        filter_upwards [hgrad] with x hx
        change G x = _ at hx
        rw [hx, vecDot_comm]
        by_cases h : x ∈ {y | B < u y}
        · simp only [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h, vecDot, matVecMul]
      _ = 0 := by simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hsol φ
  have h0 : ∫ x in U, vecNormSq (G x) = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hlam)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    rw [← integral_const_mul, ← hE]
    exact integral_mono_ae (hsq.const_mul lam) hint (hell.mono fun x hx ↦ hx (G x))
  have hgzero : G =ᵐ[volume.restrict U] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _) hsq).1 h0]
      with x hx
    exact dotProduct_self_eq_zero.1 hx
  have hG0 : φ.toH1Function.gradToVectorL2 = 0 := by
    refine Lp.ext ?_
    filter_upwards [φ.toH1Function.coeFn_gradToVectorL2, hgzero,
      Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x h1 h2 h3
    rw [h1, h3]
    exact h2
  have hφ0 := H10Function.toScalarL2_eq_zero_of_gradToVectorL2_eq_zero_of_exists_poincare_constant
    (H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU) φ hG0
  filter_upwards [φ.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict U),
    hfun] with x h1 h2 h3
  rw [hφ0, h2, h3, hmfun] at h1
  exact sub_nonpos.1 ((le_max_left _ _).trans h1.symm.le)

private theorem affine_osc_le_of_ae_abs {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) (j : ℤ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {c B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂volume.restrict U, |f x - c| ≤ B) :
    oscillationScaled j U f ≤ (3 : ℝ) ^ (-j) * B := by
  have : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have hfin : volume U ≠ ⊤ := hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have hpos : 0 < volume U := hU.isOpen.measure_pos volume hne
  have hvol : 0 < (volume U).toReal := ENNReal.toReal_pos hpos.ne' hfin
  exact mul_le_mul_of_nonneg_left
    ((normalizedL2On_sub_volumeAverage_le hU.isOpen.measurableSet hvol hfin
      (hf.integrable one_le_two) hf.integrable_sq c).trans
      (normalizedL2On_le_of_ae_abs_le hpos hfin hB (hf.sub (memLp_const c)) h)) (by positivity)

/-- Lemma 6.1 (maximum). The normalized size and affine defect of a cutoff solution are controlled
by the oscillation of its affine trace. -/
theorem affine_solution_maximum [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (y : Vec d) (j : ℤ) (ξ : Vec d) :
    let U := cube y j
    let a := coeffField M.nu j ω
    let F := solutionFun U ⟨(Model.cube_isDomain y j).1, (Model.cube_isDomain y j).2.1⟩ a
      (coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain y j).2.1) ξ 0
    let S := vecDot ξ '' U
    let B := (3 : ℝ) ^ (-j) * (sSup S - sInf S)
    B ≤ Real.sqrt d * Book.Ch02.vecNorm ξ ∧
      ∀ (u : H1Function U), u.toFun =ᵐ[volume.restrict U] F →
        max (normalizedSize M j U u 0)
          (ENNReal.ofReal (oscillationScaled j U (fun x ↦ u x - vecDot ξ x))) ≤
            ENNReal.ofReal B := by
  intro U a sol S B
  have hU := affine_cube_domain y j
  have hne : U.Nonempty := (Model.cube_isDomain y j).2.2
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have ha := coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain y j).2.1
  obtain ⟨w, hwf, _, hsol⟩ := affine_solution_rep hU
    ⟨(Model.cube_isDomain y j).1, (Model.cube_isDomain y j).2.1⟩ a ha ξ
  let L := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ
  let F := L + w.toH1Function
  have hL (x) : L x = vecDot ξ x := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hmatch : MemH10 U fun x ↦ F x - L x := by
    refine ⟨w, funext fun x ↦ ?_⟩
    change w.toFun x = L x + w.toFun x - L x
    ring
  let R : ℝ := ((3 : ℝ) ^ j / 2) * (∑ i, |ξ i|)
  have hℓ (x) (hx : x ∈ U) : |vecDot ξ x - vecDot ξ y| ≤ R := by
    change |dotProduct ξ x - dotProduct ξ y| ≤ R
    rw [← dotProduct_sub]
    change |∑ i, ξ i * (x i - y i)| ≤ R
    dsimp only [R]
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, mul_comm ((3 : ℝ) ^ j / 2)]
    exact mul_le_mul_of_nonneg_left (by
      have hh := (Prelim.mem_cube_iff_coord.1 hx i).le
      linarith only [hh]) (abs_nonneg _)
  have hlo : BddBelow S := ⟨vecDot ξ y - R, by
    rintro _ ⟨x, hx, rfl⟩
    linarith only [(abs_le.1 (hℓ x hx)).1]⟩
  have hup : BddAbove S := ⟨vecDot ξ y + R, by
    rintro _ ⟨x, hx, rfl⟩
    linarith only [(abs_le.1 (hℓ x hx)).2]⟩
  have hS : S.Nonempty := hne.image _
  have hb : 0 ≤ sSup S - sInf S := sub_nonneg.2 (csInf_le_csSup hS hlo hup)
  have hbounds (x) (hx : x ∈ U) : sInf S ≤ vecDot ξ x ∧ vecDot ξ x ≤ sSup S :=
    ⟨csInf_le hlo ⟨x,hx,rfl⟩, le_csSup hup ⟨x,hx,rfl⟩⟩
  have hupper := affine_ae_le_of_trace hU ha hsol hmatch (B := sSup S)
    fun x hx ↦ (hL x).symm ▸ (hbounds x hx).2
  have hlower := affine_ae_le_of_trace hU ha (u := -F) (v := -L) (B := -sInf S)
    (fun t ↦ by
      have hh := hsol t
      simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hh ⊢
      simp only [H1Function.neg_grad, matVecMul_neg, vecDot_neg_left, integral_neg]
      exact neg_eq_zero.mpr hh)
    (by
      refine ⟨-w, funext fun x ↦ ?_⟩
      rw [show (-w).toH1Function = -w.toH1Function from rfl, H1Function.neg_toFun,
        H1Function.neg_toFun, H1Function.neg_toFun]
      change -w.toFun x = -(L x + w.toFun x) - -L x
      ring)
    (fun x hx ↦ by rw [H1Function.neg_toFun]; exact neg_le_neg ((hL x).symm ▸ (hbounds x hx).1))
  constructor
  · have hdiam : sSup S - sInf S ≤ 2 * R := by
      have h1 := csSup_le hS (show ∀ x ∈ S, x ≤ vecDot ξ y + R from by
        rintro _ ⟨x,hx,rfl⟩
        linarith only [(abs_le.1 (hℓ x hx)).2])
      have h2 := le_csInf hS (show ∀ x ∈ S, vecDot ξ y - R ≤ x from by
        rintro _ ⟨x,hx,rfl⟩
        linarith only [(abs_le.1 (hℓ x hx)).1])
      linarith only [h1,h2]
    have hsum : ∑ i, |ξ i| ≤ Real.sqrt d * Book.Ch02.vecNorm ξ := by
      rw [← Real.sqrt_sq (Book.Ch02.vecNorm_nonneg ξ), Book.Ch02.vecNorm_sq_eq_vecNormSq,
        ← Real.sqrt_mul (Nat.cast_nonneg d)]
      refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i ↦ |ξ i|)).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq])
    calc
      B ≤ (3 : ℝ) ^ (-j) * (2 * R) := mul_le_mul_of_nonneg_left hdiam (by positivity)
      _ = ∑ i, |ξ i| := by
        dsimp only [R]
        rw [zpow_neg]
        field_simp
      _ ≤ _ := hsum
  · intro u hu
    have hre : u.toFun =ᵐ[volume.restrict U] F.toFun := hu.trans hwf.symm
    have hbF : ∀ᵐ x ∂volume.restrict U, sInf S ≤ u x ∧ u x ≤ sSup S := by
      filter_upwards [hupper, hlower, hre] with x h1 h2 h3
      rw [H1Function.neg_toFun] at h2
      rw [h3]
      exact ⟨neg_le_neg_iff.1 h2, h1⟩
    have hosc := affine_osc_le_of_ae_abs hU hne j u.memL2 hb
      (c := sInf S) (by
        filter_upwards [hbF] with x hx
        exact abs_le.2 ⟨by linarith only [hx.1, hb], by linarith only [hx.2]⟩)
    have hLm : MemLp (vecDot ξ) 2 (volume.restrict U) := by
      rw [← show L.toFun = vecDot ξ from funext hL]
      exact L.memL2
    have hdefect := affine_osc_le_of_ae_abs hU hne j (u.memL2.sub hLm) hb (c := 0)
      (by
        filter_upwards [hbF, ae_restrict_mem hU.isOpen.measurableSet] with x hx hxU
        obtain ⟨hl, hh⟩ := hbounds x hxU
        change |u x - vecDot ξ x - 0| ≤ _
        exact abs_le.2 ⟨by linarith only [hx.1, hh], by linarith only [hx.2, hl]⟩)
    have hz : sizeDelta M j U ((0 : VectorL2 U) : Vec d → Vec d) = 0 := by
      have h : holderHalfSeminorm U ((0 : VectorL2 U) : Vec d → Vec d) = 0 := by
        refine le_antisymm (iInf₂_le_of_le (0 : Vec d → Vec d)
          (Lp.coeFn_zero (Vec d) 2 (volume.restrict U)).symm
          (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ iSup_le fun _ ↦ ?_)) zero_le
        simp [Book.Ch02.vecNorm]
      rw [sizeDelta, h, mul_zero]
    rw [normalizedSize, hz, add_zero, max_le_iff]
    exact ⟨ENNReal.ofReal_le_ofReal hosc, ENNReal.ofReal_le_ofReal hdefect⟩

end AZCondensed.Maximal
