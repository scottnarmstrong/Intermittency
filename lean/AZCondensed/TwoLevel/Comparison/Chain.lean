module

public import AZCondensed.TwoLevel.Comparison.Slope
public import AZCondensed.TwoLevel.Comparison.ResidualData
public import AZCondensed.Frozen.Defs.rotCube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import AZCondensed.Prelim.DirichletMap.Boundary
public import AZCondensed.Prelim.AffineFit.Residual
import AZCondensed.Prelim.LocalCube2.Pythagoras
import AZCondensed.Prelim.Cubes.Volume
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceBridge
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Algsuperdiff.Section5.Support.CubeCarrier

/-! # Propagation through the concentric chain in the middle cube -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section5.Support Book.Ch02
open Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (norm_le_vecNorm)
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

/-- The zero-trace correction `ℋ w - w` in the harmonic replacement of `w`. -/
@[expose] noncomputable def cubeHarmonicCorrection [NeZero d] (z : Vec d) (i : ℤ)
    (w : H1Function (cube z i)) : Vec d → ℝ :=
  let U := cube z i
  let hb : IsUniformlyElliptic U (fun _ ↦ (1 : Mat d)) := by
    simpa only [one_smul] using Prelim.scalarIdentity_isUniformlyElliptic zero_lt_one U
  solutionFun U ⟨(Model.cube_isDomain z i).1, (Model.cube_isDomain z i).2.1⟩
    (fun _ ↦ (1 : Mat d)) hb 0 (w.grad_memVectorL2.toLp _)

private theorem exists_cubeHarmonicResidual_rep [NeZero d] (z : Vec d) (i : ℤ)
    (w : H1Function (cube z i)) :
    ∃ h : H1Function (cube z i),
      Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube z i) h.toFun ∧
        normalizedL2On (cube z i) (cubeHarmonicCorrection z i w) =
          normalizedL2On (cube z i) (fun y ↦ w y - h y) := by
  let U := cube z i
  let hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_cubeSetAt z i
  have hb : IsUniformlyElliptic U (fun _ ↦ (1 : Mat d)) := by
    simpa only [one_smul] using Prelim.scalarIdentity_isUniformlyElliptic zero_lt_one U
  obtain ⟨h, _, hae⟩ := DirichletMap.exists_harmonic_boundary_correction hU hb w
  refine ⟨h.toH1, ?_, ?_⟩
  · apply Provider.Diffusivity.Corrector.isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero
      hU.isOpen h.toH1
    intro φ
    have hh := h.isHarmonic.2 φ
    have he (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
    simpa only [he] using hh
  · have hforce : (DirichletMap.memVectorL2_coeff_mul hb w.grad_memVectorL2).toLp _ =
        w.grad_memVectorL2.toLp _ := by
      exact MemLp.toLp_congr _ _ (ae_of_all _ fun y ↦ Matrix.one_mulVec (w.grad y))
    unfold cubeHarmonicCorrection
    rw [← normalizedL2On_sub_comm U h.toH1.toFun w.toFun]
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [hae] with y hy
    rw [show h.toH1 y = _ from hy]
    simp only [hforce]
    ring

private theorem three_pow_sub_two (j : ℤ) : (3 : ℝ) ^ (j - 2) = (3 : ℝ) ^ j / 9 := by
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num

private theorem concentric_separation (z : Vec d) (j : ℤ) {x y : Vec d}
    (hx : x ∈ cube z (j - 1)) (hy : y ∈ frontier (cube z j)) :
    (3 : ℝ) ^ (j - 2) ≤ vecNorm (x - y) := by
  have hnot : y ∉ cube z j := fun h ↦ by
    have hh : y ∈ cube z j ∩ frontier (cube z j) := ⟨h, hy⟩
    have ho : IsOpen (cube z j) := (Model.cube_isDomain z j).1
    rw [ho.inter_frontier_eq] at hh
    exact hh
  rw [Prelim.mem_cube_iff_coord] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have h := Prelim.mem_cube_iff_coord.1 hx k
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at h
  have ht := abs_add_le (y k - x k) (x k - z k)
  rw [sub_add_sub_cancel, abs_sub_comm (y k) (x k)] at ht
  have hn : |x k - y k| ≤ vecNorm (x - y) := by
    have hpi := norm_le_pi_norm (x - y) k
    rw [Real.norm_eq_abs, Pi.sub_apply] at hpi
    exact hpi.trans (norm_le_vecNorm _)
  rw [three_pow_sub_two]
  linarith only [hk, h, ht, hn, show 0 < (3 : ℝ) ^ j by positivity]

private theorem affineSlope_norm_le_oscillation (x : Vec d) (c : ℤ) (w : Vec d → ℝ)
    (hw : MemL2On (cube x c) w) :
    vecNorm (affineSlope x c w) ≤ Real.sqrt 12 * oscillationScaled c (cube x c) w := by
  have he : affineSlope x c w = (affineMinimizerPair (cube x c) w).2 := by
    funext j
    rw [(Prelim.affineMinimizerPair_cube_formula x c w hw).2.1 j]
    change 12 * (3 : ℝ) ^ (-2 * c) * (_ * ∫ y in cube x c, w y * (y j - x j)) =
      12 * (3 : ℝ) ^ (-2 * c) * (_ * ∫ y in cube x c, (y j - x j) * w y)
    simp only [mul_comm (w _) (_ - _)]
  obtain ⟨h₁, h₂⟩ := Prelim.oscillationScaled_sq_eq_excess_add_affine x c w hw
  have hs := h₁.trans h₂
  change oscillationScaled c (cube x c) w ^ 2 = affineExcessScaled c (cube x c) w ^ 2 +
    vecNormSq (affineMinimizerPair (cube x c) w).2 / 12 at hs
  rw [← he, ← vecNorm_sq_eq_vecNormSq] at hs
  apply (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (oscillationScaled_nonneg _ _ _))).1
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hs, sq_nonneg (affineExcessScaled c (cube x c) w)]

/-- Proposition 7.3 (slope chain). The residuals of the harmonic replacements in the concentric
cubes and the oscillation on the middle cube control the directional two-level slope error. -/
theorem twoLevel_slope_chain_of_inputs (d : ℕ) [NeZero d]
    (nested_chain :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b →
    ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
    (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
      C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j) :
    ∃ C > (0 : ℝ), ∀ (M : ABKModel d) (m L c : ℤ) (z x : Vec d),
    c ≤ L - 3 → ∀ hx : x ∈ cube z (L - 2), ∀ hS : cube z L ⊆ cube (0 : Vec d) m,
    ∀ (ω : ℤ → ShellField d) (ξ : Vec d),
    let w := twoLevelResidualH1 M m L c z hS ω ξ
    vecNorm (matVecMul (twoLevelSigma M m L c z x ω - twoLevelSigmaLin M m L c z x ω) ξ) ≤
      C * oscillationScaled L (cube z L) w.toFun +
        C * ∑ i ∈ (Finset.Ioc c (L - 3)).attach,
          (3 : ℝ) ^ (-(i : ℤ)) * normalizedL2On (cube x i)
            (cubeHarmonicCorrection x i (w.restrict (show IsOpen (cube x i) from (Model.cube_isDomain x i).1)
              (twoLevel_inner_cube_subset hx (by have hi := (Finset.mem_Ioc.1 i.2).2; omega)))) := by
  classical
  obtain ⟨K, hK, H⟩ := nested_chain
  let B : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 3)
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨Real.sqrt 12 * K * B, by positivity, ?_⟩
  intro M m L c z x hc hx hS ω ξ w
  let b := L - 3
  have hmono {i j : ℤ} (hij : i ≤ j) : cube x i ⊆ cube x j :=
    (Prelim.cube_subset_cube_iff hij x x).2
      (by simpa only [sub_self, norm_zero, mul_zero, sub_nonneg] using
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hij))
  have hb : cube x b ⊆ cube z L := twoLevel_inner_cube_subset hx (by dsimp [b]; omega)
  let W (i : ℤ) (hi : i ≤ b) := w.restrict (Model.cube_isDomain x i).1 ((hmono hi).trans hb)
  choose h hh harm using fun (i : Finset.Ioc c b) ↦
    exists_cubeHarmonicResidual_rep x i (W i (Finset.mem_Ioc.1 i.2).2)
  let v (i : ℤ) : Vec d → ℝ := if hi : i ∈ Finset.Ioc c b then (h ⟨i, hi⟩).toFun else 0
  have hrot (i : ℤ) : rotCube ((1 : Matrix.orthogonalGroup (Fin d) ℝ)).1 x i = cube x i := by
    change matVecMul (1 : Mat d) '' cube x i = _
    have hid : matVecMul (1 : Mat d) = id := funext fun a ↦ Matrix.one_mulVec a
    rw [hid, Set.image_id]
  have hchain := H c b hc (fun _ ↦ 1) (fun _ ↦ x)
  simp only [hrot] at hchain
  specialize hchain (fun j _ ↦ hmono (by omega)) (fun _ _ _ h₁ _ h₂ ↦ concentric_separation x _ h₁ h₂)
    w.toFun v (memL2On_mono hb w.memL2) (fun j hj ↦ by
      rw [show v j = (h ⟨j, hj⟩).toFun from dite_eq_left hj]
      exact ⟨(h ⟨j, hj⟩).memL2, hh ⟨j, hj⟩⟩)
  have hcS := (hmono hc).trans hb
  have hξ := twoLevel_slope_error_mulVec M m L c z x hS hcS ω ξ
  have hfit : affineSlope x c (twoLevelDifference M m L z ω ξ -
      twoLevelFreshDifference M m L c z ω ξ) = affineSlope x c w.toFun := by
    rw [twoLevelResidualH1_toFun]
  have hbound := (Prelim.cube_local_volume_comparison z x L b hb w.toFun w.memL2).2.1
  have hb' : (L : ℝ) - (b : ℝ) = 3 := by dsimp [b]; push_cast; ring
  rw [hb'] at hbound
  have hn := affineSlope_norm_le_oscillation x c w.toFun (memL2On_mono hcS w.memL2)
  rw [hξ, hfit]
  refine hn.trans ?_
  have hsum : (∑ j ∈ Finset.Ioc c b,
      (3 : ℝ) ^ (-j) * normalizedL2On (cube x j) (fun y ↦ w y - v j y)) =
      ∑ j ∈ (Finset.Ioc c b).attach, (3 : ℝ) ^ (-(j : ℤ)) * normalizedL2On (cube x j)
            (cubeHarmonicCorrection x j (W j (Finset.mem_Ioc.1 j.2).2)) := by
    rw [← Finset.sum_attach (s := Finset.Ioc c b)]
    apply Finset.sum_congr rfl
    intro j _
    rw [harm j, show v j.1 = (h j).toFun from dite_eq_left j.2]
    rfl
  have hosc := hchain.1
  rw [hsum] at hosc
  calc
    _ ≤ Real.sqrt 12 * (K * (B * oscillationScaled L (cube z L) w.toFun) +
        K * ∑ j ∈ (Finset.Ioc c b).attach, (3 : ℝ) ^ (-(j : ℤ)) * normalizedL2On (cube x j)
            (cubeHarmonicCorrection x j (W j (Finset.mem_Ioc.1 j.2).2))) :=
      mul_le_mul_of_nonneg_left (hosc.trans (add_le_add (mul_le_mul_of_nonneg_left hbound hK.le) le_rfl))
        (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add
      · exact le_of_eq (by ring)
      · rw [← mul_assoc, mul_right_comm (Real.sqrt 12 * K) B]
        apply le_mul_of_one_le_right
        · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK.le)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
        · exact hB

end AZCondensed.TwoLevel
