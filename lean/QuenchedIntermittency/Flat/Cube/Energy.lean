module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Prelim.Defs.Error
import IntermittentField.Frozen.localComparison_harmonic
import IntermittentField.Inviscid.PreB.Affine
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import QuenchedIntermittency.Flat.Gram.Norm

/-! # The affine solution is close to its datum (`07-flat.tex:26`, SS (4.29))

At positive viscosity, on the unit cube `D = □_0`,
`‖u^ν_0[ξ] - ℓ_ξ‖_{L²(D)} ≤ C(d) 𝓔 (1 + 2𝓔)` for `|ξ| = 1`, where `𝓔 = 𝓔_{1/16}(D; a_0, σ̄_0)`.
The paper quotes SS (4.29) at the index `1/32`; here the bound is the harmonic comparison of
*The intermittent field* (Lemma 8.1(3)) combined with the energy bound of AZ, both at the index
`1/16`. -/

public section

namespace QuenchedIntermittency

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling

variable {d : ℕ}

/-- The Dirichlet solution with the affine datum, with all functions typed on `cube 0 0`. -/
private theorem qiflatcube_affine [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ : Vec d) (S : Set (Vec d)) (hS : openCubeSet (originCube d 0) = S) :
    ∃ u h : H1Function S,
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) S u 0 ∧
      (∀ x, h.toFun x = vecDot ξ x) ∧ (∀ x, h.grad x = ξ) ∧
      (∃ w : H10Function S, ∀ x, u.toFun x = h.toFun x + w.toH1Function.toFun x) ∧
      u.toFun =ᵐ[volume.restrict S] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 := by
  subst hS
  obtain ⟨u, h, hsol, hval, hgrad, -, hu, -⟩ := IntermittentField.ivpre_affineDirichlet ν ω ξ
  obtain ⟨w, hw, -⟩ := hsol.hasZeroTraceDifferenceOn
  exact ⟨u, h, hsol.isDivFormWeakSolutionOn, hval, hgrad, ⟨w, hw⟩, hu⟩

/-- The energy bound of AZ at the index `1/16`, on any set equal to the unit cube. -/
private theorem qiflatcube_energy [NeZero d] {a : CoeffField d} (S : Set (Vec d))
    (hS : rotCube (1 : Mat d) 0 0 = S) (ha : IsUniformlyElliptic S a) {σ : ℝ} (hσ : 0 < σ)
    (ξ : Vec d) (u : H1Function S) (hu : IsDivFormWeakSolutionOn a S u 0)
    (hbc : ∃ w : H10Function S,
      w.toH1Function.toFun =ᵐ[volume.restrict S] fun y ↦ u.toFun y - vecDot ξ y) :
    Real.sqrt (volumeAverage S fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
      (1 + 2 * homogErrorS (1 / 16) 1 0 0 a σ) * (Real.sqrt σ * vecNorm ξ) := by
  subst hS
  exact compare_energy_affine_le (one_mem _) ha hσ ξ u hu hbc (by norm_num)

/-- SS (4.29) on the unit cube: the solution at positive viscosity with the datum `ℓ_ξ`,
`|ξ| = 1`, is within `C 𝓔 (1 + 2𝓔)` of `ℓ_ξ` in `L²`. -/
theorem qiflatcube_affine_L2_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
      (ξ : Vec d), vecNorm ξ = 1 →
      let a := coeffField ν.1 0 ω
      let E := homogErrorS (1 / 16) 1 0 0 a (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x - vecDot ξ x)
          2 (volume.restrict (cube 0 0)) ≤ ENNReal.ofReal (C * E * (1 + 2 * E)) := by
  obtain ⟨C₀, H⟩ := IntermittentField.localComparison_harmonic d hd
  refine ⟨max C₀ 1, le_max_right _ _, fun M ν ω ξ hξ ↦ ?_⟩
  intro a E
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar _ _).2
  have ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a :=
    coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
  have hsym : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a y) = ν.1 • (1 : Mat d) :=
    .of_forall (FirstOrder.osa_symmPart_coeffField ν.1 0 ω)
  obtain ⟨u, h, hu, hval, hgrad, ⟨w, hw⟩, hsol⟩ :=
    qiflatcube_affine ν ω ξ _ (cube_zero_eq (d := d) 0).symm
  have hv : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) h 0 := by
    simpa only [one_smul] using FirstOrder.osa_affine_solution (0 : Vec d) 0 1 ξ h hgrad
  have hbc : ∃ w₀ : H10Function (cube (0 : Vec d) 0), w₀.toH1Function.toFun
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun y ↦ u.toFun y - vecDot ξ y :=
    ⟨w, .of_forall fun x ↦ by
      change _ = u.toFun x - vecDot ξ x
      rw [hw, hval, add_sub_cancel_left]⟩
  have henergy := qiflatcube_energy _ (compare_rotCube_one 0 0) ha hσ ξ u hu hbc
  rw [compare_sqrt_energy ν.2.le hsym, hξ, mul_one] at henergy
  have hneg : ∃ w₀ : H10Function (cube (0 : Vec d) 0), w₀.toH1Function.toFun
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun p ↦ h.toFun p - u.toFun p := by
    refine ⟨(-1 : ℝ) • w, .of_forall fun x ↦ ?_⟩
    change (-1 : ℝ) * w.toH1Function.toFun x = h.toFun x - u.toFun x
    rw [hw]
    ring
  have hc := H 0 0 a ha ν.1 ν.2 hsym σ hσ u hu h hv hneg 0
    (compare_cube_mono (0 : Vec d) (by norm_num : (0 : ℤ) - 3 ≤ 0))
  simp only [neg_zero, zpow_zero, one_mul] at hc
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hflux : (Real.sqrt σ)⁻¹ * (Real.sqrt ν.1 *
      Real.sqrt (volumeAverage (cube (0 : Vec d) 0) fun p ↦ vecNormSq (u.grad p))) ≤
      1 + 2 * E := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ), mul_comm (Real.sqrt σ)]
    exact henergy
  have hL2 : normalizedL2On (cube (0 : Vec d) 0) (fun p ↦ u.toFun p - h.toFun p) ≤
      max C₀ 1 * E * (1 + 2 * E) :=
    ((le_add_of_nonneg_right (Book.Ch02.vecNorm_nonneg _)).trans hc).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hE) hflux
        (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (zero_le_one.trans (le_max_right _ _)) hE))
  have hcd := compare_cube_domain (0 : Vec d) 0
  have hvol : (volume (cube (0 : Vec d) 0)).toReal = 1 := by simpa using hcd.2.2.2
  have hmem : MemLp (fun p ↦ u.toFun p - h.toFun p) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    u.memL2.sub h.memL2
  have heq : (eLpNorm (fun p ↦ u.toFun p - h.toFun p) 2
      (volume.restrict (cube (0 : Vec d) 0))).toReal =
      normalizedL2On (cube (0 : Vec d) 0) (fun p ↦ u.toFun p - h.toFun p) := by
    refine (sq_eq_sq₀ ENNReal.toReal_nonneg (normalizedL2On_nonneg _ _)).1 ?_
    rw [Flat.qigram_eLpNorm_sq _ hmem, normalizedL2On_sq, volumeAverage, hvol, inv_one, one_mul]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_ne_top
    ((normalizedL2On_nonneg _ _).trans hL2) |>.2 (heq.trans_le hL2))
  filter_upwards [hsol] with x hx
  rw [hx, hval]

end QuenchedIntermittency
