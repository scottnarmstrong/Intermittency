module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.ExpA.Far
import IntermittentField.Exponents.Oscillation.Limit.Lip
import IntermittentField.Frozen.localComparison_caccioppoli
import IntermittentField.Frozen.localComparison_harmonic
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Local.Base.Comparison
import LagrangianIntermittency.Affine.Harmonic.Interior
import LagrangianIntermittency.Sobolev.Square.Equation

/-! # Harmonic replacement on a cell (`11-law.tex:8-12`)

Step 1 of the proof of Proposition 4.7 for one environment `ω` and one cube `P_j = y + □_j` with
`P_{j+2} ⊆ □_m`, with `u = u_m[ξ]` (an `H¹` solution on `□_m`, `Sobolev.ljsq_exists_h1`):
`affHarm_harmonic` gives the harmonic function `h` of `P_j` with `h - u ∈ H¹₀(P_j)`, the two bounds
of (e.law.harmonic) and the interior estimates for the smooth representative of `h`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay IntermittentField
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

/-- `M_j(Q) ≤ 3^{d+2} M_{j+2}(Q)` for the concentric cubes `y + □_j ⊆ y + □_{j+2}`. -/
theorem affHarm_oscillation_child (y : Vec d) (j : ℤ) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube y (j + 2)))) :
    cubeOscillation (cube y j) j u ≤
      (3 : ℝ) ^ (d + 2) * cubeOscillation (cube y (j + 2)) (j + 2) u := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have := cubeOscillation_le_of_subset hR hR (x := y) (y := y) (l' := j) (l := j + 2) (u := u)
    (by simpa only [compare_rotCube_one] using compare_cube_mono y (by omega : j ≤ j + 2))
    (by simpa only [compare_rotCube_one] using hu)
  have hexp : (((j + 2 : ℤ) : ℝ) - (j : ℝ)) * ((d : ℝ) + 2) / 2 = ((d + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [compare_rotCube_one, hexp, Real.rpow_natCast] using this

/-- **(e.law.harmonic) and the interior estimates** (`11-law.tex:8-12`). There are `C` and
`γ₀ > 0`, depending only on `d` and `c*`, such that for every law with `γ ≤ γ₀`, every cube
`P_j = y + □_j` with `P_{j+2} ⊆ □_m`, every `ω` and `ξ`, with `u = u_m[ξ]`,
`(D_{P_j}[ξ]/σ̄_j)^{1/2} = σ̄_j^{-1/2} ν^{1/2} ‖∇u‖_{L̲²(P_j)}`, `ℰ_l = cubeError … y l (1/32)` and
`M_{j+2} = 3^{-(j+2)}‖u - (u)_{P_{j+2}}‖_{L̲²(P_{j+2})}`: there are a weakly harmonic
`h ∈ H¹(P_j)` with `h - u ∈ H¹₀(P_j)` and a smooth `v` (equal to `h`, with `∇v = ∇h`, a.e. on
`P_{j-1}`) such that, with `a_w = 3^{-j}‖u - h‖_{L̲²(P_j)}`,
`(D/σ̄_j)^{1/2} ≤ C (1+ℰ_{j+2})² M_{j+2}`, `a_w ≤ C ℰ_j (D/σ̄_j)^{1/2}`,
`|∂_i v| ≤ C (M_{j+2} + a_w)` and `3^j |∂_k ∂_i v| ≤ C (M_{j+2} + a_w)` on `P_{j-1}`. -/
theorem affHarm_harmonic (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
      haveI : NeZero d := ⟨by omega⟩
      ∀ (m j : ℤ) (y : Vec d), cube y (j + 2) ⊆ cube 0 m →
      ∀ (ω : ℤ → ShellField d) (ξ : Vec d),
      let u := continuousSolution M m ξ ω
      let G := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
      let X := (Real.sqrt (sigmaBar M j))⁻¹ *
        (Real.sqrt M.nu * Real.sqrt (volumeAverage (cube y j) fun p ↦ vecNormSq (G p)))
      let N := cubeOscillation (cube y (j + 2)) (j + 2) u
      ∃ (h : H1Function (cube y j)) (v : Vec d → ℝ),
        let a := (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) (fun p ↦ u p - h.toFun p)
        (∀ φ : H10Function (cube y j),
          ∫ x in cube y j, vecDot (h.grad x) (φ.toH1Function.grad x) = 0) ∧
        (∃ ψ : H10Function (cube y j), ψ.toH1Function.toFun =ᵐ[volume.restrict (cube y j)]
          fun p ↦ h.toFun p - u p) ∧
        X ≤ C * (1 + cubeError M m y (j + 2) (1 / 32) ω) ^ 2 * N ∧
        a ≤ C * cubeError M m y j (1 / 32) ω * X ∧
        ContDiff ℝ (⊤ : ℕ∞) v ∧
        (∀ᵐ x ∂volume.restrict (cube y (j - 1)), v x = h.toFun x) ∧
        (∀ᵐ x ∂volume.restrict (cube y (j - 1)), ∀ i, fderiv ℝ v x (basisVec i) = h.grad x i) ∧
        (∀ x ∈ cube y (j - 1), ∀ i, |fderiv ℝ v x (basisVec i)| ≤ C * (N + a)) ∧
        (∀ x ∈ cube y (j - 1), ∀ i k, (3 : ℝ) ^ j *
          |fderiv ℝ (fun z ↦ fderiv ℝ v z (basisVec i)) x (basisVec k)| ≤ C * (N + a)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cc, hCc⟩ := localComparison_caccioppoli d hd
  obtain ⟨Ch, hCh⟩ := localComparison_harmonic d hd
  obtain ⟨Ci, hCi, hint⟩ := affHarm_interior d
  obtain ⟨γA, hγA, hσall⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  set C : ℝ := max (2 * max Cc 0) (max (max Ch 0) (Ci * (3 : ℝ) ^ (d + 2))) with hCdef
  have hC1 : 2 * max Cc 0 ≤ C := le_max_left _ _
  have hC2 : max Ch 0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : Ci * (3 : ℝ) ^ (d + 2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans hC2
  refine ⟨C, min γA (1 / 4), hC0, lt_min hγA (by norm_num), fun γ hγ hγ0 M hM m j y hsub ω ξ ↦ ?_⟩
  intro u G X N
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  -- `σ̄_{j+2} ≤ 4 σ̄_j`
  have hσratio : sigmaBar M (j + 2) ≤ 4 * sigmaBar M j := by
    obtain ⟨_, -, hs⟩ := hσall γ hγ (hγ0.trans (min_le_left _ _)) M hM
    have H : sigmaBar M (j + 2) ≤ 2 * (3 : ℝ) ^ (γ * ((j + 2 - j : ℤ) : ℝ)) * sigmaBar M j :=
      ((hs (j + 2) ⟨M.nu, M.nu_pos⟩).2.2.1 j (by omega)).2
    have hpow : (3 : ℝ) ^ (γ * ((j + 2 - j : ℤ) : ℝ)) ≤ 2 := by
      refine le_trans (b := (3 : ℝ) ^ (1 / 2 : ℝ))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_) ?_
      · rw [add_sub_cancel_left]
        push_cast
        linarith only [hγ0.trans (min_le_right _ _)]
      · rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_iff).mpr (by norm_num)
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith only [hpow]) (hσ j).le)
  obtain ⟨W, hWu, hWg, hW⟩ := Sobolev.ljsq_exists_h1 M m ξ ω
  have hWw : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube (0 : Vec d) m) W 0 := fun φ ↦ by
    simpa [vecDot] using hW.2 φ
  have hPj : cube y j ⊆ cube y (j + 2) := compare_cube_mono y (by omega)
  have hPU : cube y j ⊆ cube (0 : Vec d) m := hPj.trans hsub
  -- the field `a_{P_l}` on `P_l`
  have hfield : ∀ (l : ℤ) (hl : cube y l ⊆ cube (0 : Vec d) m),
      ∃ b : CoeffField d, IsUniformlyElliptic (cube y l) b ∧
        (∀ᵐ p ∂volume.restrict (cube y l), symmPart (b p) = M.nu • (1 : Mat d)) ∧
        IsDivFormWeakSolutionOn b (cube y l) (W.restrict (cube_isDomain y l).1 hl) 0 ∧
        cubeError M m y l (1 / 32) ω = homogErrorS (1 / 32) 1 y l b (sigmaBar M l) := by
    intro l hl
    have hS := Root.rootCutoffShift_isSkew M.nu 1 y l m ω
    refine ⟨fun p ↦ coeffField M.nu m ω p - Root.rootCutoffShift M.nu 1 y l m ω,
      Root.rootAdjusted_elliptic_on M.nu_pos 1 y l m ω (cube_isDomain y l).2.1,
      Filter.Eventually.of_forall fun p ↦ ?_,
      (localBase_solution_sub_skew hS _).mpr
        (isDivFormWeakSolutionOn_restrict (cube_isDomain y l).1 hl hWw), rfl⟩
    rw [symmPart_sub_const_of_skew hS]
    ext i k
    simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨b₂, hb₂, hsym₂, hw₂, hE₂⟩ := hfield (j + 2) hsub
  obtain ⟨b, hb, hsym, hw, hE⟩ := hfield j hPU
  set w := W.restrict (cube_isDomain y j).1 hPU with hwdef
  have hwu : w.toFun = u := hWu
  have hGw : volumeAverage (cube y j) (fun p ↦ vecNormSq (G p)) =
      volumeAverage (cube y j) (fun p ↦ vecNormSq (w.grad p)) := by
    unfold volumeAverage
    rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hPU
      (Filter.EventuallyEq.of_eq hWg)).mono fun p hp ↦
      show vecNormSq (G p) = vecNormSq (w.grad p) from congrArg vecNormSq hp.symm)]
  have hX0 : 0 ≤ X := by positivity
  have hN0 : 0 ≤ N := mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  -- Caccioppoli on `P_{j+2}`
  have hX : X ≤ C * (1 + cubeError M m y (j + 2) (1 / 32) ω) ^ 2 * N := by
    have hcc := hCc y (j + 2) b₂ hb₂ M.nu M.nu_pos hsym₂ (sigmaBar M (j + 2)) (hσ _)
      (W.restrict (cube_isDomain y (j + 2)).1 hsub) hw₂
    have e : (W.restrict (cube_isDomain y (j + 2)).1 hsub).toFun = u := hWu
    have eg : (W.restrict (cube_isDomain y (j + 2)).1 hsub).grad = w.grad := rfl
    rw [show j + 2 - 2 = j by omega, e, eg, ← hGw] at hcc
    set A := volumeAverage (cube y j) fun p ↦ vecNormSq (G p)
    set ℰ := homogErrorS (1 / 8) 1 y (j + 2) b₂ (sigmaBar M (j + 2))
    change (Real.sqrt (sigmaBar M (j + 2)))⁻¹ * (Real.sqrt M.nu * Real.sqrt A) ≤
      Cc * (1 + ℰ) ^ 2 * N at hcc
    have hℰ0 : 0 ≤ ℰ := homogErrorS_nonneg (by norm_num) ..
    have hℰ : ℰ ≤ cubeError M m y (j + 2) (1 / 32) ω := by
      rw [hE₂]
      exact homogErrorS_antitone (by norm_num) (by norm_num) 1 y (j + 2) b₂ _
    have hs : (Real.sqrt (sigmaBar M j))⁻¹ ≤ 2 * (Real.sqrt (sigmaBar M (j + 2)))⁻¹ := by
      have h2 : Real.sqrt (sigmaBar M (j + 2)) ≤ 2 * Real.sqrt (sigmaBar M j) := by
        refine (Real.sqrt_le_sqrt hσratio).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have h3 := Real.sqrt_pos.2 (hσ j)
      have h4 := Real.sqrt_pos.2 (hσ (j + 2))
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h3 h4, one_mul]
      exact h2
    calc X ≤ 2 * (Real.sqrt (sigmaBar M (j + 2)))⁻¹ * (Real.sqrt M.nu * Real.sqrt A) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ 2 * (max Cc 0 * (1 + ℰ) ^ 2 * N) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hcc.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hN0)) (by norm_num)
      _ = (2 * max Cc 0) * (1 + ℰ) ^ 2 * N := by ring
      _ ≤ _ := by
          gcongr
  -- the harmonic function `h = w + φ` with the boundary values of `u`
  obtain ⟨φ, hφ⟩ := exists_h10Function_integral_vecDot_grad_eq (compare_cube_domain y j).1
    (cube_isDomain y j).2.2 w.grad_memVectorL2.neg
  set h : H1Function (cube y j) := w + φ.toH1Function with hhdef
  have hharm : ∀ ψ : H10Function (cube y j),
      ∫ x in cube y j, vecDot (h.grad x) (ψ.toH1Function.grad x) = 0 := fun ψ ↦ by
    have hint : ∀ F : H1Function (cube y j),
        Integrable (fun x ↦ vecDot (F.grad x) (ψ.toH1Function.grad x))
          (volume.restrict (cube y j)) := fun F ↦
      integrable_finsetSum _ fun i _ ↦
        MemLp.integrable_mul (p := 2) (q := 2) (F.gradMemL2 i) (ψ.toH1Function.gradMemL2 i)
    have e : (fun x ↦ vecDot (h.grad x) (ψ.toH1Function.grad x)) = fun x ↦
        vecDot (w.grad x) (ψ.toH1Function.grad x) +
          vecDot (φ.toH1Function.grad x) (ψ.toH1Function.grad x) := by
      funext x
      rw [show h.grad x = w.grad x + φ.toH1Function.grad x from rfl, vecDot_add_left]
    have hneg : ∫ x in cube y j, vecDot (φ.toH1Function.grad x) (ψ.toH1Function.grad x) =
        -∫ x in cube y j, vecDot (w.grad x) (ψ.toH1Function.grad x) := by
      rw [hφ ψ, ← integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib])
    rw [e, integral_add (hint w) (hint φ.toH1Function), hneg, add_neg_cancel]
  have hh : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube y j) h 0 :=
    (localBase_isWeaklyHarmonicOn_iff h).1 hharm
  have hψ : φ.toH1Function.toFun =ᵐ[volume.restrict (cube y j)]
      fun p ↦ h.toFun p - w.toFun p := .of_forall fun p ↦ by
    change φ.toH1Function.toFun p = w.toFun p + φ.toH1Function.toFun p - w.toFun p
    ring
  have hwL : MemLp u 2 (volume.restrict (cube y j)) := hwu ▸ w.memL2
  have hhL : MemLp h.toFun 2 (volume.restrict (cube y j)) := h.memL2
  obtain ⟨v, hvs, hvae, hvg, hv1, hv2⟩ := hint y j h hharm
  set a := (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) (fun p ↦ u p - h.toFun p) with hadef
  have ha0 : 0 ≤ a := mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  -- harmonic approximation on `P_j`
  have haX : a ≤ C * cubeError M m y j (1 / 32) ω * X := by
    have key := hCh y j b hb M.nu M.nu_pos hsym (sigmaBar M j) (hσ j) w hw h hh
      ⟨φ, hψ⟩ y (compare_cube_mono y (by omega))
    rw [hwu, ← hGw] at key
    have h1 := (le_add_of_nonneg_right (vecNorm_nonneg _)).trans key
    change a ≤ Ch * homogErrorS (1 / 16) 1 y j b (sigmaBar M j) * X at h1
    have hℰ : homogErrorS (1 / 16) 1 y j b (sigmaBar M j) ≤ cubeError M m y j (1 / 32) ω := by
      rw [hE]
      exact homogErrorS_antitone (by norm_num) (by norm_num) 1 y j b _
    have hℰ0 := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 16) 1 y j b (sigmaBar M j)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_left _ _).trans hC2) hℰ
      hℰ0 hC0) hX0)
  -- the oscillation of `h`
  have hosc : cubeOscillation (cube y j) j h.toFun ≤ (3 : ℝ) ^ (d + 2) * N + a := by
    have hQ := compare_cube_domain y j
    have h1 := exosc_oscillation_sub_le hQ.1.isOpen.measurableSet
      (by rw [hQ.2.2.2]; positivity) hQ.2.2.1 j hhL hwL
    have h2 : normalizedL2On (cube y j) (fun p ↦ h.toFun p - u p) =
        normalizedL2On (cube y j) (fun p ↦ u p - h.toFun p) := normalizedL2On_sub_comm _ _ _
    rw [h2, ← hadef] at h1
    have huP : MemLp u 2 (volume.restrict (cube y (j + 2))) :=
      by
        have := (W.restrict (cube_isDomain y (j + 2)).1 hsub).memL2
        rwa [show (W.restrict (cube_isDomain y (j + 2)).1 hsub).toFun = u from hWu] at this
    have h3 : cubeOscillation (cube y j) j u ≤ (3 : ℝ) ^ (d + 2) * N :=
      affHarm_oscillation_child y j huP
    linarith [(abs_le.1 h1).2]
  have hbound : Ci * cubeOscillation (cube y j) j h.toFun ≤ C * (N + a) := by
    have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 2) := one_le_pow₀ (by norm_num)
    calc Ci * cubeOscillation (cube y j) j h.toFun
        ≤ Ci * ((3 : ℝ) ^ (d + 2) * (N + a)) := by
          refine mul_le_mul_of_nonneg_left (hosc.trans ?_) hCi
          nlinarith only [h3d, ha0]
      _ = (Ci * (3 : ℝ) ^ (d + 2)) * (N + a) := by ring
      _ ≤ C * (N + a) := mul_le_mul_of_nonneg_right hC3 (add_nonneg hN0 ha0)
  exact ⟨h, v, hharm, ⟨φ, hwu ▸ hψ⟩, hX, haX, hvs, hvae, hvg,
    fun x hx i ↦ (hv1 x hx i).trans hbound, fun x hx i k ↦ (hv2 x hx i k).trans hbound⟩

end LagrangianIntermittency.Affine
