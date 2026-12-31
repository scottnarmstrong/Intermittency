module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.TwoLevel.Defs.Skew
import AnomalousScaling.Weighted.Basic.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Equations of the two-level remainders

AZ Lemma 9.3, `09-two-levels.tex:81-91,595-599`. The weak equations follow by
changing the cutoff and subtracting the homogeneous affine-data solutions.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn isDivFormWeakSolutionOn_def)
open DivergenceFormProcess.Form
open AnomalousScaling.LocalStability

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U : Set (Vec d)}

private theorem homogeneous_solution_rep [NeZero d] {V : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hu : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hV : IsOpenBoundedConvexDomain V) (hVU : V ⊆ U)
    (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ F : H1Function V, F.toFun =ᵐ[volume.restrict V] solutionFun U hu a ha ξ 0 ∧
      F.grad =ᵐ[volume.restrict V] solutionGrad U hu a ha ξ 0 ∧
      IsDivFormWeakSolutionOn a V F 0 := by
  obtain ⟨F, -, hF, hgrad, heq⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hu a ha ξ 0 _).1 rfl)
  have heq₀ : IsDivFormWeakSolutionOn a U F 0 := by
    refine isDivFormWeakSolutionOn_def.2 fun φ ↦ (heq φ).trans (congrArg Neg.neg ?_)
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx]
  exact ⟨F.restrict hV.isOpen hVU, ae_restrict_of_ae_restrict_of_subset hVU hF,
    ae_restrict_of_ae_restrict_of_subset hVU hgrad,
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hV.isOpen hVU heq₀⟩

theorem weak_sub {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    {F G : H1Function U} {f g : Vec d → Vec d} (hf : MemVectorL2 U f) (hg : MemVectorL2 U g)
    (hF : IsDivFormWeakSolutionOn a U F f) (hG : IsDivFormWeakSolutionOn a U G g) :
    IsDivFormWeakSolutionOn a U (F - G) (f - g) := by
  rw [isDivFormWeakSolutionOn_def] at hF hG ⊢
  intro φ
  have hL (H : H1Function U) := integrable_vecDot_matVecMul ha.1 H.grad_memVectorL2
    φ.toH1Function.grad_memVectorL2
  have hR {r : Vec d → Vec d} (hr : MemVectorL2 U r) :
      Integrable (fun x ↦ vecDot (r x) (φ.toH1Function.grad x)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ ↦ (hr.eval i).integrable_mul (φ.toH1Function.gradMemL2 i)
  have hl (x : Vec d) : vecDot (matVecMul (a x) ((F - G).grad x)) (φ.toH1Function.grad x) =
      vecDot (matVecMul (a x) (F.grad x)) (φ.toH1Function.grad x) -
        vecDot (matVecMul (a x) (G.grad x)) (φ.toH1Function.grad x) := by
    simp only [H1Function.sub_grad, vecDot, matVecMul, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, sub_mul]
  have hr (x : Vec d) : vecDot ((f - g) x) (φ.toH1Function.grad x) =
      vecDot (f x) (φ.toH1Function.grad x) - vecDot (g x) (φ.toH1Function.grad x) := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [hl, hr, integral_sub (hL F) (hL G), integral_sub (hR hf) (hR hg), hF φ, hG φ,
    neg_sub]
  abel

theorem band_forcing_memL2 (hU : IsOpenBoundedConvexDomain U)
    (ω : ℤ → ShellField d) (l k : ℤ) {f : Vec d → ℝ} (hf : MemScalarL2 U f) (c : ℝ) :
    MemVectorL2 U (fun x ↦ (f x - c) • bandForcing ω l k x) := by
  have hb := hU.isBoundedDomain.isBounded
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hcont := continuous_bandForcing ω l k
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have hband : MemLp (bandForcing ω l k) ⊤ (volume.restrict U) :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hU.isOpen.measurableSet fun x hx ↦ hC x (subset_closure hx))
  exact (hf.sub (memLp_const c)).smul (r := 2) hband

theorem weak_change_cutoff (hU : IsOpenBoundedConvexDomain U)
    {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (l k : ℤ)
    {F : H1Function U} {f : Vec d → Vec d} (hf : MemVectorL2 U f)
    (hF : IsDivFormWeakSolutionOn (coeffField ν l ω) U F f)
    {u : Vec d → ℝ} (hu : F.toFun =ᵐ[volume.restrict U] u) (c : ℝ) :
    IsDivFormWeakSolutionOn (coeffField ν k ω) U F
      (fun x ↦ f x + (u x - c) • bandForcing ω l k x) := by
  rw [isDivFormWeakSolutionOn_def] at hF ⊢
  intro φ
  have hb := hU.isBoundedDomain.isBounded
  have ha := coeffField_isUniformlyElliptic hν k ω hb
  have hL := integrable_vecDot_matVecMul ha.1 F.grad_memVectorL2 φ.toH1Function.grad_memVectorL2
  have hKm := memLp_shellBand_mulVec ω k l hb hU.isOpen.measurableSet F.grad_memVectorL2
  have hK : Integrable (fun x ↦ vecDot (matVecMul (shellBand ω k l x) (F.grad x))
      (φ.toH1Function.grad x)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ ↦
      (memLp_pi_iff.1 hKm i).integrable_mul (φ.toH1Function.gradMemL2 i)
  have hskew := two_skew hU (contDiff_shellBand ω k l) (matTranspose_shellBand ω k l) F c φ
  have hsplit : (∫ x in U, vecDot (matVecMul (coeffField ν l ω x) (F.grad x))
      (φ.toH1Function.grad x)) =
      (∫ x in U, vecDot (matVecMul (coeffField ν k ω x) (F.grad x)) (φ.toH1Function.grad x)) +
      ∫ x in U, vecDot (matVecMul (shellBand ω k l x) (F.grad x)) (φ.toH1Function.grad x) := by
    rw [← integral_add hL hK]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [coeffField_eq_add_shellBand ν ω k l x, matVecMul, Matrix.add_apply, vecDot,
      add_mul, Finset.sum_add_distrib]
  have hband : ∫ x in U, (F x - c) * vecDot (bandForcing ω l k x) (φ.toH1Function.grad x) =
      ∫ x in U, vecDot ((u x - c) • bandForcing ω l k x) (φ.toH1Function.grad x) := by
    refine integral_congr_ae (hu.mono fun x hx ↦ ?_)
    change (F.toFun x - c) * _ = _
    rw [hx]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  change _ = ∫ x in U, (F x - c) * vecDot (bandForcing ω l k x) (φ.toH1Function.grad x) at hskew
  have hR {r : Vec d → Vec d} (hr : MemVectorL2 U r) :
      Integrable (fun x ↦ vecDot (r x) (φ.toH1Function.grad x)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ ↦ (hr.eval i).integrable_mul (φ.toH1Function.gradMemL2 i)
  have heq := hF φ
  rw [hsplit, hskew, hband] at heq
  have hr (x : Vec d) : vecDot (f x + (u x - c) • bandForcing ω l k x) (φ.toH1Function.grad x) =
      vecDot (f x) (φ.toH1Function.grad x) +
        vecDot ((u x - c) • bandForcing ω l k x) (φ.toH1Function.grad x) := by
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [hr]
  rw [integral_add (hR hf) (hR (band_forcing_memL2 hU ω l k (F.memL2.ae_eq hu) c))]
  linarith only [heq]

private theorem average_sub (x : Vec d) (n : ℤ) {f g : Vec d → Vec d}
    (hf : MemVectorL2 (cube x n) f) (hg : MemVectorL2 (cube x n) g) :
    volumeAverageVec (cube x n) (fun y ↦ f y - g y) =
      volumeAverageVec (cube x n) f - volumeAverageVec (cube x n) g := by
  let : IsFiniteMeasure (volume.restrict (cube x n)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain x n).2.1.measure_lt_top.ne
  funext k
  change _ * (∫ y in cube x n, f y k - g y k) = _
  rw [integral_sub ((hf.eval k).integrable one_le_two) ((hg.eval k).integrable one_le_two)]
  exact mul_sub _ _ _

/-- AZ Lemma 9.3: the cell averages and the three weak equations of the remainders. -/
theorem two_level_remainders : AnomalousScaling.Interfaces.TwoLevelRemaindersStmt := by
  intro d M n L' L m hs i ω ξ
  let _ := neZero_of_model M
  dsimp only
  set W := cube (latticePt n i.1.1) L
  set V := cube (latticePt n i.1.2) L'
  set D := cube (latticePt n (0 : Fin d → ℤ)) m
  have hWD : W ⊆ D :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  obtain ⟨-, Fw, -, hw, -, -, -, hwEq⟩ :=
    pairings_exists_two_level_rep M hs i hWD ω ξ (isOpenBoundedConvexDomain_cube _ L) le_rfl
  have hV := isOpenBoundedConvexDomain_cube (latticePt n i.1.2) L'
  have hW := isOpenBoundedConvexDomain_cube (latticePt n i.1.1) L
  obtain ⟨U, w, hu, hwV, huGrad, -, -, hwEqV⟩ :=
    pairings_exists_two_level_rep M hs i hWD ω ξ hV hVW
  set vData := matVecMul (1 + blockFresh M hs i ω) ξ
  obtain ⟨v, hv, hvGrad, hvEq⟩ := homogeneous_solution_rep hW (cube_isDomain _ L) hV hVW
    (coeffField M.nu L ω) (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
    vData
  set vFit := matVecMul (laggedFactor M hs i ω) ξ
  set wFit := matVecMul (coarseSlope M hs i ω) ξ
  let a := coeffField M.nu L' ω
  let ha : IsUniformlyElliptic V a :=
    coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1
  obtain ⟨Pv, hPv, hPvGrad, hPvEq⟩ :=
    homogeneous_solution_rep hV (cube_isDomain _ L') hV le_rfl a ha vFit
  obtain ⟨Pw, hPw, hPwGrad, hPwEq⟩ :=
    homogeneous_solution_rep hV (cube_isDomain _ L') hV le_rfl a ha wFit
  have hvV : v.toFun =ᵐ[volume.restrict V] twoV M hs i ω ξ := hv
  set vMean := volumeAverage V (twoV M hs i ω ξ)
  set wMean := volumeAverage V (twoW M hs i ω ξ)
  have hg : MemVectorL2 V (twoG M n L m i.1.1 ω ξ) :=
    band_forcing_memL2 hV ω m L (U.memL2.ae_eq hu) _
  have hvForce := band_forcing_memL2 hV ω L L' (v.memL2.ae_eq hvV) vMean
  have hwForce := band_forcing_memL2 hV ω L L' (w.memL2.ae_eq hwV) wMean
  have hvLower := weak_change_cutoff hV M.nu_pos ω L L' MemLp.zero hvEq hvV vMean
  have hwLower := weak_change_cutoff hV M.nu_pos ω L L' hg hwEqV hwV wMean
  refine ⟨?_, ⟨Fw, hw, hwEq⟩, ⟨v - Pv, ?_, ?_⟩, ⟨w - Pw, ?_, ?_⟩⟩
  · intro y
    have hc : cube (latticePt n y) n ⊆ V :=
      (subcube_subset_cube (k := n + 2) (by omega) hs.1
        ⟨by simp, y.2⟩).2.1
    have memCell (F : H1Function V) {G : Vec d → Vec d}
        (hG : F.grad =ᵐ[volume.restrict V] G) :
        MemVectorL2 (cube (latticePt n y) n) G :=
      (F.grad_memVectorL2.ae_eq hG).mono_measure (Measure.restrict_mono hc le_rfl)
    have huL := memCell U huGrad
    have hvL := memCell v hvGrad
    have hpL := memCell Pv hPvGrad
    have hsL := memCell Pw hPwGrad
    have hparent := (eq_cellMatrix_iff M.nu_pos (by omega : n + 2 ≤ m)
      (sub_mem_cellIndex (x := 0) (by omega) (sub_mem_cellIndex (by omega) y.2 i.2.2)
        (by simpa using i.2.1)) ω _).1 rfl ξ
    have hchild := (eq_cellMatrix_iff M.nu_pos (by omega : n + 2 ≤ L)
      (sub_mem_cellIndex (by omega) y.2 i.2.2) ω _).1 rfl vData
    have hgrand (η : Vec d) :=
      (eq_cellMatrix_iff M.nu_pos hs.1 y.2 ω _).1 rfl η
    constructor
    · rw [remainderV]
      change (_ - _ : Mat d).mulVec ξ = _
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        average_sub _ _ hvL hpL]
      exact congrArg₂ (· - ·) hchild (hgrand vFit)
    · rw [remainderW]
      change (_ - _ - _ : Mat d).mulVec ξ = _
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) hparent hchild) (hgrand wFit)).trans ?_
      exact ((average_sub _ _ (huL.sub hvL) hsL).trans
        (congrArg (· - _) (average_sub _ _ huL hvL))).symm
  · filter_upwards [hvV, hPv] with x hx hpx
    rw [H1Function.sub_toFun]
    change v.toFun x - Pv.toFun x = _
    rw [hx, hpx]
  · have h := weak_sub ha (MemLp.zero.add hvForce) MemLp.zero hvLower hPvEq
    simpa only [Pi.sub_apply, Pi.zero_apply, zero_add, sub_zero] using h
  · filter_upwards [hwV, hPw] with x hx hpx
    rw [H1Function.sub_toFun]
    change w.toFun x - Pw.toFun x = _
    rw [hx, hpx]
  · have h := weak_sub ha (hg.add hwForce) MemLp.zero hwLower hPwEq
    rw [sub_zero] at h
    exact h

end AnomalousScaling.TwoLevel
