module

public import AnomalousScaling.FirstOrder.OneShell3.Fresh
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.FirstOrder.OneShell3.Differences
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShell3.Remainder
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# The per-shell bound on the good event, for one sample

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:316-355`): on the
good event of `a_m, a'_m, a''_m, a_L`, the change of `Σ_i` under the replacement of a shell
`L < k ≤ m` is bounded, column by column, by the centred second term of `(e.fo.fresh)`, the four
negative sizes of the bracket, and the terms of `(e.fo.rem)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm)
open AnomalousScaling.Fresh (oneShellMatrix)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem os3_vecNorm_basisVec (e : Fin d) : vecNorm (basisVec e) = 1 := by
  have h : (WithLp.toLp 2 (basisVec e) : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single e 1 := by
    ext i
    simp [basisVec_apply, PiLp.single_apply]
  change ‖(WithLp.toLp 2 (basisVec e) : EuclideanSpace ℝ (Fin d))‖ = 1
  rw [h, PiLp.norm_single, norm_one]

private theorem os3_vecNorm_three (a b c : Vec d) :
    vecNorm (a + b - c) ≤ vecNorm a + vecNorm b + vecNorm c := by
  let a' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  let b' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 b
  let c' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
  exact (norm_sub_le (a' + b') c').trans (add_le_add (norm_add_le a' b') le_rfl)

/-- `|(F)_U| ≤ ‖F‖_{L̲²(U)}`. -/
private theorem os3_vecNorm_average_le {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hU : 0 < (volume U).toReal) {F : Vec d → Vec d} (hF : MemVectorL2 U F) :
    vecNorm (volumeAverageVec U F) ≤ normalizedL2On U fun y ↦ vecNorm (F y) := by
  set g : Vec d → ℝ := fun y ↦ vecNorm (F y) with hg
  have hg2 : MemLp g 2 (volume.restrict U) := os3_memLp_vecNorm hF
  have hg1 := hg2.integrable one_le_two
  set c := volumeAverage U g with hc
  have h1 : vecNorm (volumeAverageVec U F) ≤ c := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
    have hint : Integrable F (volume.restrict U) := hF.integrable one_le_two
    have h : (WithLp.toLp 2 (volumeAverageVec U F) : EuclideanSpace ℝ (Fin d)) =
        (volume U).toReal⁻¹ • ∫ y in U, e (F y) := by
      rw [e.integral_comp_comm]
      change e (volumeAverageVec U F) = (volume U).toReal⁻¹ • e (∫ y in U, F y)
      rw [← map_smul]
      refine congrArg _ (funext fun i ↦ ?_)
      change (volume U).toReal⁻¹ * ∫ y in U, F y i = (volume U).toReal⁻¹ * (∫ y in U, F y) i
      rw [eval_integral fun i ↦ Integrable.eval hint i]
    change ‖(WithLp.toLp 2 (volumeAverageVec U F) : EuclideanSpace ℝ (Fin d))‖ ≤ _
    rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hU.le), hc, volumeAverage]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hU.le)
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  have h0 : 0 ≤ ∫ y in U, (g y - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hI : ∫ y in U, g y = (volume U).toReal * c := by
    rw [hc, volumeAverage, mul_inv_cancel_left₀ hU.ne']
  have hexp : ∫ y in U, (g y - c) ^ 2 =
      (∫ y in U, g y ^ 2) - (volume U).toReal * c ^ 2 := by
    have e : (fun y ↦ (g y - c) ^ 2) = fun y ↦ g y ^ 2 - 2 * c * g y + c ^ 2 := by
      funext y
      ring
    have h2 : Integrable (fun y ↦ g y ^ 2 - 2 * c * g y) (volume.restrict U) :=
      hg2.integrable_sq.sub (hg1.const_mul _)
    rw [e, integral_add h2 (integrable_const _),
      integral_sub hg2.integrable_sq (hg1.const_mul _), integral_const_mul, hI, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul]
    change _ - _ + (volume U).toReal * c ^ 2 = _
    ring
  change c ^ 2 ≤ (volume U).toReal⁻¹ * ∫ y in U, g y ^ 2
  rw [le_inv_mul_iff₀ hU]
  linarith only [h0, hexp]

/-- The per-shell bound of Step 3 for one sample `(ω, j', j'')` of the good event. -/
theorem fo_oneShell_pathwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧
      ∀ M : ABKModel d, M.gamma ≤ 1 / 256 → ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ M.gamma →
      ∀ n L' L m : ℤ, m - L = h → L - L' = j * h →
      ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L < k → k ≤ m →
      ∀ p : (ℤ → ShellField d) × ShellField d × ShellField d, Cutoff.LowerTailGood p.1 →
      let x := ![latticePt n (0 : Fin d → ℤ), latticePt n 0, latticePt n 0, latticePt n i.1.1]
      let mV := ![m, m, m, L]
      let σ := sigmaBar M L'
      let σL := sigmaBar M L
      IsFoGood s σ L' (εbar / (2 * j * h)) x mV (os3Eta M L m k p) →
      ∀ u₁ u₂ : Fin d → H1Function (cube (latticePt n (0 : Fin d → ℤ)) m),
      (∀ e, IsDivFormWeakSolutionOn (os3Eta M L m k p 1) _ (u₁ e) 0 ∧
        ∃ w : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m), w.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
            fun y ↦ (u₁ e).toFun y - vecDot (basisVec e) y) →
      (∀ e, IsDivFormWeakSolutionOn (os3Eta M L m k p 2) _ (u₂ e) 0 ∧
        ∃ w : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m), w.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
            fun y ↦ (u₂ e).toFun y - vecDot (basisVec e) y) →
      ∀ B : ℝ,
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m))
        (p.1 k)).toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m))
        p.2.1).toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m))
        p.2.2).toReal ≤ B →
      let ς := foSigma s σ L' m x mV (os3Eta M L m k p)
      let P := σL⁻¹ * (os3Grad i h (p.1 k) + os3Grad i h p.2.1)
      matrixOperatorNorm (coarseSlope M hs' i p.1 -
          coarseSlope M hs' i (Function.update p.1 k p.2.1)) ≤
        ∑ e : Fin d, (d : ℝ) *
          (vecNorm (σL⁻¹ • (os3Fit i (p.1 k) e - os3Fit i p.2.1 e)) +
            C * ((foNegForcing σ (latticePt n 0) m
                    (partitionForcing (p.1 k) k (latticePt n 0) m (u₁ e).toFun) +
                  foNegForcing σ (latticePt n 0) m
                    (partitionForcing (p.1 k) k (latticePt n 0) m
                      fun y ↦ vecDot (basisVec e) y) +
                  foNegForcing σ (latticePt n 0) m
                    (partitionForcing p.2.1 k (latticePt n 0) m (u₂ e).toFun) +
                  foNegForcing σ (latticePt n 0) m
                    (partitionForcing p.2.1 k (latticePt n 0) m
                      fun y ↦ vecDot (basisVec e) y)) +
              B * h * M.gamma ^ (-(1 / 128) : ℝ) *
                (1 + M.gamma ^ (-(1 / 128) : ℝ) * ς) * (ς + B) +
              |1 - σL / σ| * (h * P) + P * ς)) := by
  obtain ⟨Cr, εr, hCr, hεr, hεr1, Hr⟩ := fo_oneShell_remainder d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cg, εg, hCg, hεg, -, Hg⟩ := fo_good.{0} d hd hκ hκ1 j Nstar hj hN hs hsN
  refine ⟨Cr + Cg, min εr εg, add_pos hCr hCg, lt_min hεr hεg, (min_le_left _ _).trans hεr1, ?_⟩
  intro M hγ256 h hh n L' L m hmL hLL hs' i k hLk hkm p hp x mV σ σL hgood u₁ u₂ hu₁ hu₂ B hB hB'
    hB'' ς P
  let V : Set (Vec d) := cube (latticePt n (0 : Fin d → ℤ)) m
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hh1 : 1 ≤ h := by
    have hlog : Real.logb 3 M.gamma < 0 :=
      Real.logb_neg (by norm_num) hγ (hγ256.trans_lt (by norm_num))
    have : 0 < AnomalousScaling.blockLength κ M.gamma :=
      Int.ceil_pos.2 (mul_pos (by linarith only [hκ]) (abs_pos.2 hlog.ne))
    omega
  have hhr : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have hLL2 : L' + 2 ≤ L := by
    have : 2 * 1 ≤ (j : ℤ) * h := mul_le_mul (by omega) (by omega) zero_le_one (by omega)
    omega
  have hm : m - L' = (j + 1) * h := by
    rw [show m - L' = (m - L) + (L - L') by ring, hmL, hLL]
    ring
  have hσ : 0 < σ := (Annealed.sigmaBar M L').2
  have hσL : 0 < σL := (Annealed.sigmaBar M L).2
  have hgood' : ∀ ε : ℝ, min εr εg ≤ ε → IsFoGood s σ L' (ε / (2 * j * h)) x mV
      (os3Eta M L m k p) := fun ε hε a y l hy ↦
    (hgood a y l hy).trans (div_le_div_of_nonneg_right hε (by positivity))
  obtain ⟨hlat, hlat', hz, hz'⟩ := osa_geometry hs' i
  have hx₀ : ∃ w : Fin d → ℤ, latticePt n (0 : Fin d → ℤ) = latticePt (L' - 2) w := hlat 0
  have hz₀ : ∃ w : Fin d → ℤ, latticePt n i.1.1 = latticePt (L' - 2) w := hlat 1
  have hz'x : ‖latticePt n i.1.2 - latticePt n (0 : Fin d → ℤ)‖ ≤ (3 : ℝ) ^ (m - 2) := by
    have h3 : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h' := norm_sub_le_norm_sub_add_norm_sub (latticePt n i.1.2) (latticePt n i.1.1)
      (latticePt n (0 : Fin d → ℤ))
    linarith only [h', hz, hz', h3]
  have hWV : cube (latticePt n i.1.1) L ⊆ V := osa_sub₂ hs' i
  have hW'W : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L := osa_sub₁ hs' i
  have hW'V : cube (latticePt n i.1.2) L' ⊆ V := hW'W.trans hWV
  have hbdd : ∀ a : Fin 4, Bornology.IsBounded (cube (x a) (mV a)) := fun a ↦
    (cube_isDomain _ _).2.1
  have hη := fun a ↦ os3Eta_elliptic M L m k p a (hbdd a)
  have hsymm : ∀ a, ∀ᵐ y ∂volume.restrict (cube (x a) (mV a)),
      symmPart (os3Eta M L m k p a y) = M.nu • (1 : Mat d) := fun a ↦
    Filter.Eventually.of_forall fun y ↦ os3Eta_symmPart M L m k p a y
  have G := Hg M.gamma hγ hγ256 h hh σ M.nu hσ M.nu_pos L' m hm x mV (os3Eta M L m k p)
    (fun a ↦ by
      fin_cases a
      exacts [hx₀, hx₀, hx₀, hz₀])
    (fun a ↦ by
      have h1 : L' ≤ m := by omega
      have h2 : L' ≤ L := by omega
      fin_cases a
      exacts [⟨h1, le_rfl⟩, ⟨h1, le_rfl⟩, ⟨h1, le_rfl⟩, ⟨h2, hs'.2.2⟩])
    hη hsymm (hgood' εg (min_le_right _ _))
  have G3 := ((G 3).2 L (show L' < L by omega) le_rfl).1
  have hshell := os3Eta_shell M (L := L) hkm hp
  set ω' := Function.update p.1 k p.2.1 with hω'
  have hω'g : Cutoff.LowerTailGood ω' := AnomalousScaling.Block.blk_lowerTailGood_update hp k _
  have haL : (coeffField M.nu L ω').toFun = (coeffField M.nu L p.1).toFun :=
    funext fun y ↦ os3_coeffField_update_of_lt M.nu hp hLk _ y
  have hT : blockFresh M hs' i p.1 - blockFresh M hs' i ω' = σL⁻¹ •
      (volumeAverageMat (cube (latticePt n i.1.1) (L - 2))
          (oneShellMatrix (cube_isDomain (latticePt n 0) m) (p.1 k)) -
        volumeAverageMat (cube (latticePt n i.1.1) (L - 2))
          (oneShellMatrix (cube_isDomain (latticePt n 0) m) p.2.1)) := by
    have hb : m - ((m - L).toNat : ℤ) = L := by omega
    have hkI : k ∈ Finset.Ioc L m := Finset.mem_Ioc.2 ⟨hLk, hkm⟩
    rw [blockFresh, blockFresh,
      AnomalousScaling.Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hp,
      AnomalousScaling.Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω'g, hb, ← smul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k hkI fun r _ hr ↦ by
        rw [hω', Function.update_of_ne hr, sub_self], hω', Function.update_self]
  have hI := osa_inner hs' i
  have : IsFiniteMeasure (volume.restrict (cube (latticePt n i.1.1) (L - 2))) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  -- one column
  have hcol : ∀ e : Fin d,
      vecNorm (matVecMul (coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') (basisVec e)) ≤
        vecNorm (σL⁻¹ • (os3Fit i (p.1 k) e - os3Fit i p.2.1 e)) +
          (Cr + Cg) * ((foNegForcing σ (latticePt n 0) m
                  (partitionForcing (p.1 k) k (latticePt n 0) m (u₁ e).toFun) +
                foNegForcing σ (latticePt n 0) m
                  (partitionForcing (p.1 k) k (latticePt n 0) m
                    fun y ↦ vecDot (basisVec e) y) +
                foNegForcing σ (latticePt n 0) m
                  (partitionForcing p.2.1 k (latticePt n 0) m (u₂ e).toFun) +
                foNegForcing σ (latticePt n 0) m
                  (partitionForcing p.2.1 k (latticePt n 0) m
                    fun y ↦ vecDot (basisVec e) y)) +
            B * h * M.gamma ^ (-(1 / 128) : ℝ) *
              (1 + M.gamma ^ (-(1 / 128) : ℝ) * ς) * (ς + B) +
            |1 - σL / σ| * (h * P) + P * ς) := by
    intro e
    set ξ : Vec d := basisVec e with hξ
    set ϑ := matVecMul (blockFresh M hs' i p.1 - blockFresh M hs' i ω') ξ with hϑ
    obtain ⟨u₀, hu₀, hb₀⟩ := osa_exists_solution (compare_cube_domain _ m).1
      (cube_isDomain (latticePt n 0) m) (hη 0) ξ
    obtain ⟨v, hv, hvb⟩ := osa_exists_solution (compare_cube_domain _ L).1
      (cube_isDomain (latticePt n i.1.1) L) (hη 3) (matVecMul (1 + blockFresh M hs' i p.1) ξ)
    obtain ⟨v', hv', hvb'⟩ := osa_exists_solution (compare_cube_domain _ L).1
      (cube_isDomain (latticePt n i.1.1) L) (hη 3) (matVecMul (1 + blockFresh M hs' i ω') ξ)
    obtain ⟨w, hw, hwg, hwf⟩ := os3_shell_solution (latticePt n (0 : Fin d → ℤ)) m (p.1 k) ξ
    obtain ⟨w', hw', hwg', hwf'⟩ := os3_shell_solution (latticePt n (0 : Fin d → ℤ)) m p.2.1 ξ
    set ψ : H10Function V := σL⁻¹ • (w - w') with hψdef
    have hψfun : ∀ y, ψ.toH1Function.toFun y =
        σL⁻¹ * (w.toH1Function.toFun y - w'.toH1Function.toFun y) := fun y ↦ by
      change σL⁻¹ * (w.toH1Function.toFun y + (-1 : ℝ) * w'.toH1Function.toFun y) = _
      ring
    have hψgrad : ∀ y, ψ.toH1Function.grad y =
        σL⁻¹ • (w.toH1Function.grad y - w'.toH1Function.grad y) := fun y ↦ by
      change σL⁻¹ • (w.toH1Function.grad y + (-1 : ℝ) • w'.toH1Function.grad y) = _
      rw [neg_one_smul, ← sub_eq_add_neg]
    have hψeq : IsDivFormWeakSolutionOn (fun _ ↦ σL • (1 : Mat d)) V ψ.toH1Function
        (fun y ↦ matVecMul (p.1 k y - p.2.1 y) ξ) := by
      intro φ
      have hfl : ∀ a : H10Function V, MemVectorL2 V a.toH1Function.grad := fun a ↦
        a.toH1Function.grad_memVectorL2
      have hJ : ∀ J : ShellField d, MemVectorL2 V (fun y ↦ matVecMul (J y) ξ) := fun J ↦
        AnomalousScaling.Fresh.memVectorL2_oneShellForcing (cube_isDomain _ m).2.1 J ξ
      have hid : ∀ a : H10Function V,
          ∫ y in V, vecDot (matVecMul (1 : Mat d) (a.toH1Function.grad y))
              (φ.toH1Function.grad y) =
            ∫ y in V, vecDot (a.toH1Function.grad y) (φ.toH1Function.grad y) := fun a ↦ by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        have h1 : matVecMul (1 : Mat d) (a.toH1Function.grad y) = a.toH1Function.grad y :=
          Matrix.one_mulVec _
        simp only [h1]
      have h1 := hw φ
      have h2 := hw' φ
      rw [hid] at h1 h2
      have hlhs : ∫ y in V, vecDot (matVecMul (σL • (1 : Mat d)) (ψ.toH1Function.grad y))
            (φ.toH1Function.grad y) =
          ∫ y in V, vecDot (w.toH1Function.grad y - w'.toH1Function.grad y)
            (φ.toH1Function.grad y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        have h3 : matVecMul (σL • (1 : Mat d)) (ψ.toH1Function.grad y) =
            w.toH1Function.grad y - w'.toH1Function.grad y := by
          refine (Matrix.smul_mulVec _ _ _).trans ?_
          change σL • ((1 : Mat d).mulVec (ψ.toH1Function.grad y)) = _
          rw [Matrix.one_mulVec, hψgrad, smul_inv_smul₀ hσL.ne']
        simp only [h3]
      have hrhs : ∫ y in V, vecDot (matVecMul (p.1 k y - p.2.1 y) ξ) (φ.toH1Function.grad y) =
          ∫ y in V, vecDot (matVecMul (p.1 k y) ξ - matVecMul (p.2.1 y) ξ)
            (φ.toH1Function.grad y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact congrArg (fun v ↦ vecDot v (φ.toH1Function.grad y)) (Matrix.sub_mulVec _ _ _)
      rw [hlhs, hrhs, os3_pair_sub (hfl w) (hfl w'), os3_pair_sub (hJ _) (hJ _), h1, h2]
      ring
    have hmem : ∀ a : H1Function V, MemLp a.toFun 2
        (volume.restrict (cube (latticePt n i.1.2) L')) := fun a ↦
      a.memL2.mono_measure (Measure.restrict_mono hW'V le_rfl)
    have hψ2 := hmem ψ.toH1Function
    have h1 : MemLp (fun y ↦ u₀.toFun y - (u₁ e).toFun y - ψ.toH1Function.toFun y) 2
        (volume.restrict (cube (latticePt n i.1.2) L')) := ((hmem u₀).sub (hmem (u₁ e))).sub hψ2
    have h3 : MemLp (fun y ↦ v.toFun y - v'.toFun y) 2
        (volume.restrict (cube (latticePt n i.1.2) L')) :=
      (v.memL2.mono_measure (Measure.restrict_mono hW'W le_rfl)).sub
        (v'.memL2.mono_measure (Measure.restrict_mono hW'W le_rfl))
    have hfresh := fo_oneShell_fresh M hs' i p.1 ω' ξ (u := u₀) (u' := u₁ e) (v := v) (v' := v')
      hu₀ (hu₁ e).1 hv (by rw [haL]; exact hv') hb₀ (hu₁ e).2 hvb hvb' hψ2 h1 h3
    -- the first term
    have hrem := Hr M.gamma hγ hγ256 h hh σ M.nu hσ M.nu_pos L' m hm _ _ L hx₀ hz₀
      (by omega) hs'.2.2 (os3Eta M L m k p) hη hsymm (hgood' εr (min_le_left _ _)) k
      (by omega) hkm _ _ _ hshell.1 hshell.2 B hB hB' hB'' ξ u₀ (u₁ e) (u₂ e) hu₀ (hu₁ e).1
      (hu₂ e).1 hb₀ (hu₁ e).2 (hu₂ e).2 σL ψ hψeq _ hlat' hz'x h1
    -- the second term
    have hsecond : affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L')
          (hψ2.toLp _) - ϑ = σL⁻¹ • (os3Fit i (p.1 k) e - os3Fit i p.2.1 e) := by
      have hlin := osa_isLinearMap_affineSlope (d := d) (cube_isDomain (latticePt n i.1.2) L')
      have e1 : hψ2.toLp _ = σL⁻¹ • ((hmem w.toH1Function).toLp _ -
          (hmem w'.toH1Function).toLp _) := by
        rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y ↦ hψfun y)
      have hϑe : ∀ r, ϑ r = σL⁻¹ *
          (volumeAverage (cube (latticePt n i.1.1) (L - 2))
              (fun y ↦ oneShellMatrix (cube_isDomain (latticePt n 0) m) (p.1 k) y r e) -
            volumeAverage (cube (latticePt n i.1.1) (L - 2))
              (fun y ↦ oneShellMatrix (cube_isDomain (latticePt n 0) m) p.2.1 y r e)) := by
        intro r
        have h0 : ∀ A : Mat d, matVecMul A ξ r = A r e := fun A ↦
          congrFun (Matrix.mulVec_single_one A e) r
        rw [hϑ, hT, h0]
        rfl
      have h0 : ∀ (A : Mat d) (r : Fin d), matVecMul A ξ r = A r e := fun A r ↦
        congrFun (Matrix.mulVec_single_one A e) r
      funext r
      rw [e1, hlin.map_smul, hlin.map_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
        hwf _ _ hW'V, hwf' _ _ hW'V, hϑe]
      simp only [os3Fit, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h0]
      ring
    -- the third term
    have hthird : vecNorm (affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L')
        (h3.toLp _) - ϑ) ≤ Cg * vecNorm ϑ * ς := by
      have hsolφ : IsDivFormWeakSolutionOn (os3Eta M L m k p 3) _ (v - v') 0 := fun φ ↦ by
        have e0 : ∀ a : H1Function (cube (latticePt n i.1.1) L),
            IsDivFormWeakSolutionOn (os3Eta M L m k p 3) _ a 0 →
            ∫ y in cube (latticePt n i.1.1) L, vecDot (matVecMul (os3Eta M L m k p 3 y)
              (a.grad y)) (φ.toH1Function.grad y) = 0 := fun a ha ↦ by
          refine (ha φ).trans ?_
          simp [vecDot]
        have hfl : ∀ a : H1Function (cube (latticePt n i.1.1) L),
            MemVectorL2 (cube (latticePt n i.1.1) L)
              (fun y ↦ matVecMul (os3Eta M L m k p 3 y) (a.grad y)) := fun a ↦
          compare_memVectorL2_flux (hη 3) a.grad_memVectorL2
        have e1 : ∫ y in cube (latticePt n i.1.1) L, vecDot (matVecMul (os3Eta M L m k p 3 y)
              ((v - v').grad y)) (φ.toH1Function.grad y) =
            ∫ y in cube (latticePt n i.1.1) L, vecDot
              (matVecMul (os3Eta M L m k p 3 y) (v.grad y) -
                matVecMul (os3Eta M L m k p 3 y) (v'.grad y)) (φ.toH1Function.grad y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          have hm' : matVecMul (os3Eta M L m k p 3 y) (v.grad y - v'.grad y) =
              matVecMul (os3Eta M L m k p 3 y) (v.grad y) -
                matVecMul (os3Eta M L m k p 3 y) (v'.grad y) := Matrix.mulVec_sub _ _ _
          simp only [H1Function.sub_grad]
          rw [← hm']
        rw [e1, os3_pair_sub (hfl v) (hfl v'), e0 v hv, e0 v' hv']
        simp [vecDot]
      have hbcφ : ∃ q : H10Function (cube (latticePt n i.1.1) L), q.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
            fun y ↦ (v - v').toFun y - vecDot ϑ y := by
        obtain ⟨q, hq⟩ := hvb
        obtain ⟨q', hq'⟩ := hvb'
        refine ⟨q - q', ?_⟩
        filter_upwards [hq, hq'] with y h4 h5
        have hϑ' : ϑ = matVecMul (1 + blockFresh M hs' i p.1) ξ -
            matVecMul (1 + blockFresh M hs' i ω') ξ := by
          have h6 : (1 + blockFresh M hs' i p.1 - (1 + blockFresh M hs' i ω') : Mat d) =
              blockFresh M hs' i p.1 - blockFresh M hs' i ω' := add_sub_add_left_eq_sub _ _ _
          rw [hϑ, ← h6]
          exact Matrix.sub_mulVec _ _ _
        change q.toH1Function.toFun y + (-1 : ℝ) * q'.toH1Function.toFun y = _
        have h7 : ∀ a b : Vec d, vecDot (a - b) y = vecDot a y - vecDot b y := fun a b ↦ by
          simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [h4, h5, H1Function.sub_toFun, hϑ', h7]
        ring
      have h4in : IsFoInner 4 L' (latticePt n i.1.1) L (latticePt n i.1.2) L' := by
        refine isFoInner_of le_rfl le_rfl (by omega) hlat' (hz'.trans ?_)
        have h0 : (0 : ℝ) ≤ 3 ^ (L - 2) := zpow_nonneg zero_le_three _
        push_cast
        linarith only [h0]
      have hmemφ : MemLp (v - v').toFun 2 (volume.restrict (cube (latticePt n i.1.2) L')) :=
        (v - v').memL2.mono_measure (Measure.restrict_mono hW'W le_rfl)
      have h8 := ((G3 ϑ (v - v') hsolφ hbcφ).2.2.1 _ _ h4in hmemφ).2
      have h9 : h3.toLp _ = hmemφ.toLp (v - v').toFun :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y ↦ by rw [H1Function.sub_toFun])
      rw [h9]
      refine le_trans (le_add_of_nonneg_left ?_) h8
      exact mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    -- the sizes of `ψ` and of `ϑ`
    have hsize : ∀ U : Set (Vec d), U ⊆ V →
        normalizedL2On U (fun y ↦ vecNorm (ψ.toH1Function.grad y)) ≤
          σL⁻¹ * (os3Size (cube_isDomain (latticePt n 0) m) U (p.1 k) e +
            os3Size (cube_isDomain (latticePt n 0) m) U p.2.1 e) := by
      intro U hU
      have hle : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hU le_rfl
      have haU : ∀ (a : H10Function V) (J : ShellField d),
          a.toH1Function.grad =ᵐ[volume.restrict V]
            (fun y ↦ matVecMul (oneShellMatrix (cube_isDomain (latticePt n 0) m) J y) ξ) →
          normalizedL2On U (fun y ↦ vecNorm (a.toH1Function.grad y)) =
            os3Size (cube_isDomain (latticePt n 0) m) U J e := fun a J ha ↦ by
        unfold os3Size normalizedL2On volumeAverage
        refine congrArg _ (congrArg _ (integral_congr_ae
          (Filter.Eventually.mono (ae_restrict_of_ae_restrict_of_subset hU ha) fun y hy ↦ ?_)))
        simp only [hy, hξ]
      have h4 : (fun y ↦ ψ.toH1Function.grad y) =
          fun y ↦ σL⁻¹ • (w.toH1Function.grad y - w'.toH1Function.grad y) := funext hψgrad
      have h5 : normalizedL2On U (fun y ↦ vecNorm (ψ.toH1Function.grad y)) =
          σL⁻¹ * normalizedL2On U
            (fun y ↦ vecNorm (w.toH1Function.grad y - w'.toH1Function.grad y)) := by
        simp only [hψgrad]
        rw [os3_norm_smul, abs_of_pos (inv_pos.2 hσL)]
      rw [h5, ← haU w _ hwg, ← haU w' _ hwg']
      exact mul_le_mul_of_nonneg_left (os3_normalizedL2On_vecNorm_sub_le
        (w.toH1Function.grad_memVectorL2.mono_measure hle)
        (w'.toH1Function.grad_memVectorL2.mono_measure hle)) (inv_nonneg.2 hσL.le)
    set S : ShellField d → Set (Vec d) → ℝ := fun J U ↦
      os3Size (cube_isDomain (latticePt n 0) m) U J e with hSdef
    have hGrad : ∀ J : ShellField d,
        S J (cube (latticePt n i.1.1) (L - 2)) ≤ os3Grad i h J ∧
          S J V + ∑ t ∈ Finset.Ioc L' (m - 2), S J (cube (latticePt n i.1.2) t) ≤
            h * os3Grad i h J := by
      intro J
      have h0 : ∀ U, 0 ≤ S J U := fun U ↦ os3Size_nonneg ..
      have hsum : 0 ≤ S J V + ∑ t ∈ Finset.Ioc L' (m - 2), S J (cube (latticePt n i.1.2) t) :=
        add_nonneg (h0 _) (Finset.sum_nonneg fun _ _ ↦ h0 _)
      have hle : S J (cube (latticePt n i.1.1) (L - 2)) + (h : ℝ)⁻¹ *
          (S J V + ∑ t ∈ Finset.Ioc L' (m - 2), S J (cube (latticePt n i.1.2) t)) ≤
            os3Grad i h J := by
        refine Finset.single_le_sum (f := fun s' : Fin d ↦
          os3Size (cube_isDomain (latticePt n 0) m) (cube (latticePt n i.1.1) (L - 2)) J s' +
            (h : ℝ)⁻¹ * (os3Size (cube_isDomain (latticePt n 0) m) V J s' +
              ∑ t ∈ Finset.Ioc L' (m - 2), os3Size (cube_isDomain (latticePt n 0) m)
                (cube (latticePt n i.1.2) t) J s'))
          (fun s' _ ↦ ?_) (Finset.mem_univ e)
        exact add_nonneg (os3Size_nonneg ..) (mul_nonneg (inv_nonneg.2 hhr.le)
          (add_nonneg (os3Size_nonneg ..) (Finset.sum_nonneg fun _ _ ↦ os3Size_nonneg ..)))
      refine ⟨(le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hhr.le) hsum)).trans hle, ?_⟩
      have h1 := (le_add_of_nonneg_left (h0 _)).trans hle
      rwa [inv_mul_le_iff₀ hhr] at h1
    have hQ : normalizedL2On V (fun y ↦ vecNorm (ψ.toH1Function.grad y)) +
        ∑ t ∈ Finset.Ioc L' (m - 2), normalizedL2On (cube (latticePt n i.1.2) t)
          (fun y ↦ vecNorm (ψ.toH1Function.grad y)) ≤ h * P := by
      have h4 := hsize V subset_rfl
      have h5 := Finset.sum_le_sum (s := Finset.Ioc L' (m - 2)) fun t ht ↦
        hsize (cube (latticePt n i.1.2) t)
          ((compare_cube_mono _ (Finset.mem_Ioc.1 ht).2).trans
            (show cube (latticePt n i.1.2) (m - 2) ⊆ V by
              refine foCube_subset_cube ?_
              have h9 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
                rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (three_ne_zero' ℝ)]
                congr 1
                omega
              have h0 : (0 : ℝ) ≤ 3 ^ (m - 2) := zpow_nonneg zero_le_three _
              linarith only [hz'x, h9, h0]))
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at h5
      have h6 := mul_le_mul_of_nonneg_left (add_le_add (hGrad (p.1 k)).2 (hGrad p.2.1).2)
        (inv_nonneg.2 hσL.le)
      simp only [hSdef] at h6
      refine (add_le_add h4 h5).trans (le_of_eq_of_le (by ring) (h6.trans_eq ?_))
      simp only [P]
      ring
    have hϑP : vecNorm ϑ ≤ P := by
      have havg : ∀ J : ShellField d, vecNorm (volumeAverageVec
          (cube (latticePt n i.1.1) (L - 2))
            (fun y ↦ matVecMul (oneShellMatrix (cube_isDomain (latticePt n 0) m) J y) ξ)) ≤
          S J (cube (latticePt n i.1.1) (L - 2)) := fun J ↦ by
        refine os3_vecNorm_average_le (ENNReal.toReal_pos (volume_cube_pos _ _).ne'
          (volume_cube_lt_top _ _).ne) ?_
        obtain ⟨a, -, ha, -⟩ := os3_shell_solution (latticePt n (0 : Fin d → ℤ)) m J ξ
        exact MemLp.ae_eq (ae_restrict_of_ae_restrict_of_subset hI.2.1 ha)
          (a.toH1Function.grad_memVectorL2.mono_measure (Measure.restrict_mono hI.2.1 le_rfl))
      have hϑv : ϑ = σL⁻¹ • (volumeAverageVec (cube (latticePt n i.1.1) (L - 2))
            (fun y ↦ matVecMul (oneShellMatrix (cube_isDomain (latticePt n 0) m) (p.1 k) y) ξ) -
          volumeAverageVec (cube (latticePt n i.1.1) (L - 2))
            (fun y ↦ matVecMul (oneShellMatrix (cube_isDomain (latticePt n 0) m) p.2.1 y) ξ)) := by
        have h0 : ∀ A : Mat d, matVecMul A ξ = fun r ↦ A r e := fun A ↦
          Matrix.mulVec_single_one A e
        rw [hϑ, hT, h0]
        funext r
        simp only [h0, Pi.smul_apply, Pi.sub_apply]
        rfl
      have hsm : ∀ a b : Vec d, vecNorm (σL⁻¹ • (a - b)) ≤ σL⁻¹ * (vecNorm a + vecNorm b) :=
        fun a b ↦ by
          let a' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
          let b' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 b
          change ‖σL⁻¹ • (a' - b')‖ ≤ σL⁻¹ * (‖a'‖ + ‖b'‖)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσL.le)]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hσL.le)
      rw [hϑv]
      exact (hsm _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add ((havg _).trans (hGrad _).1) ((havg _).trans (hGrad _).1))
        (inv_nonneg.2 hσL.le))
    -- collection
    have hP0 : 0 ≤ P := (vecNorm_nonneg _).trans hϑP
    have hς0 : 0 ≤ ς := foSigma_nonneg hs ..
    have hfirst := hrem
    rw [os3_vecNorm_basisVec e, mul_one] at hfirst
    have hτQ := mul_le_mul_of_nonneg_left hQ (abs_nonneg (1 - σL / σ))
    have h3rd := hthird.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hϑP hCg.le) hς0)
    have hB0 : 0 ≤ B := (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg).trans hB
    have hγ' : 0 ≤ M.gamma ^ (-(1 / 128) : ℝ) := Real.rpow_nonneg hγ.le _
    have hM0 : 0 ≤ B * h * M.gamma ^ (-(1 / 128) : ℝ) *
        (1 + M.gamma ^ (-(1 / 128) : ℝ) * ς) * (ς + B) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 (Nat.cast_nonneg _)) hγ')
        (add_nonneg zero_le_one (mul_nonneg hγ' hς0))) (add_nonneg hς0 hB0)
    have hQ0 : 0 ≤ foNegForcing σ (latticePt n 0) m
          (partitionForcing (p.1 k) k (latticePt n 0) m (u₁ e).toFun) +
        foNegForcing σ (latticePt n 0) m
          (partitionForcing (p.1 k) k (latticePt n 0) m fun y ↦ vecDot ξ y) +
        foNegForcing σ (latticePt n 0) m
          (partitionForcing p.2.1 k (latticePt n 0) m (u₂ e).toFun) +
        foNegForcing σ (latticePt n 0) m
          (partitionForcing p.2.1 k (latticePt n 0) m fun y ↦ vecDot ξ y) :=
      add_nonneg (add_nonneg (add_nonneg (foNegForcing_nonneg hσ.le ..)
        (foNegForcing_nonneg hσ.le ..)) (foNegForcing_nonneg hσ.le ..))
        (foNegForcing_nonneg hσ.le ..)
    have hτhP : 0 ≤ |1 - σL / σ| * (h * P) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hP0)
    have g1 := mul_nonneg hCg.le (add_nonneg (add_nonneg hQ0 hM0) hτhP)
    have g2 := mul_nonneg hCr.le (mul_nonneg hP0 hς0)
    have g3 := mul_le_mul_of_nonneg_left hτQ hCr.le
    have hmat : matVecMul (coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') ξ =
        affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L') (h1.toLp _) +
          σL⁻¹ • (os3Fit i (p.1 k) e - os3Fit i p.2.1 e) -
          (affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L') (h3.toLp _) - ϑ) := by
      rw [← hsecond]
      exact hfresh
    rw [hmat]
    refine (os3_vecNorm_three _ _ _).trans ?_
    linarith only [hfirst, h3rd, g1, g2, g3]
  refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _).trans
    ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hle : ∀ r : Fin d,
      |(coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') r e| ≤
        vecNorm (matVecMul (coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') (basisVec e)) :=
    fun r ↦ by
      have h0 : matVecMul (coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') (basisVec e) r =
          (coarseSlope M hs' i p.1 - coarseSlope M hs' i ω') r e :=
        congrFun (Matrix.mulVec_single_one _ e) r
      rw [← h0]
      exact AnomalousScaling.compare_abs_le_vecNorm _ r
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ (hle r).trans (hcol e)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end AnomalousScaling.FirstOrder
