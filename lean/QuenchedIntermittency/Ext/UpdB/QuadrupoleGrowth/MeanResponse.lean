module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Poisson
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Tilt
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field
import QuenchedIntermittency.Separation.Growth.Errors.Poisson

/-!
# The response to the mean shells

The function `ψ_det` of Step D6.1 of *Quenched intermittency* (`sections/13-bshells.tex:266`): the
solution with the forcing `∑_{k=r_*+1}^r 𝐅_k ξ`, `𝐅_k = 3^{γk} 𝐟(3^{-k}·)`, is the rescaled response
of Step D3, multiplied by `η_r = 3^{γr}/σ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ}

/-- `∑_{k=s+1}^r 𝐅_k`, with `𝐅_k = 3^{γk} 𝐟(3^{-k}·)`. -/
@[expose] noncomputable def meanShells (f : Vec d → Mat d) (γ : ℝ) (s r : ℤ) (x : Vec d) : Mat d :=
  ∑ k ∈ Finset.Ioc s r, (3 : ℝ) ^ (γ * k) • f (((3 : ℝ) ^ k)⁻¹ • x)

/-- `f` is the mean field of the tilt with the matrices `𝐀(z/|z|)` at the sites in `Z`. -/
@[expose] def IsTiltMean (M : ABKModel d) [NeZero d] (β : ℝ) (Z : Finset (Fin d → ℤ))
    (f : Vec d → Mat d) : Prop :=
  ∀ x a b, f x a b = ∫ j : ShellField d, j x a b
    ∂shellTilt M β Z fun z ↦ angularMatrix ((vecNorm (site z))⁻¹ • site z)

theorem IsTiltMean.exists_shellField [NeZero d] {M : ABKModel d} (hM : PointRangeDependence M)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 2) {Z : Finset (Fin d → ℤ)} {f : Vec d → Mat d}
    (hf : IsTiltMean M β Z f) : ∃ g : ShellField d, f = fun x ↦ g x := by
  obtain ⟨_, -, hfield⟩ := exists_meanField
  obtain ⟨g, hg, -⟩ := hfield d M hM Z _
    (fun z _ ↦ isTiltMatrix_angularMatrix (vecNorm_normalize_le _)) β hβ hβ1
  exact ⟨g, funext fun x ↦ Matrix.ext fun a b ↦ (hf x a b).trans (hg x a b).symm⟩

/-- The mean shells are the rescaled stacked field. -/
private theorem scaled_field (g : ShellField d) (γ : ℝ) (s r : ℤ) :
    let F := ShellField.sum (Finset.Ioc s r) fun k ↦ ShellField.triadicScale γ (k - r) g
    (∀ y, F y = stackedField (fun x ↦ g x) γ r (Finset.Ioc s r) y) ∧
      ∀ x, Separation.qicm_shellShift γ F 1 {r} r x = meanShells (fun x ↦ g x) γ s r x := by
  intro F
  have h1 (y : Vec d) : F y = stackedField (fun x ↦ g x) γ r (Finset.Ioc s r) y := by
    rw [ShellField.sum_apply, stackedField]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ShellField.triadicScale_apply, ← zpow_neg, neg_sub]
    push_cast
    rfl
  refine ⟨h1, fun x ↦ ?_⟩
  rw [Separation.qicm_shellShift_apply, ite_eq_left (Finset.mem_singleton_self r), one_smul, h1,
    stackedField, meanShells, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e1 : (3 : ℝ) ^ (γ * (r : ℝ)) * (3 : ℝ) ^ (γ * ((k : ℝ) - r)) = (3 : ℝ) ^ (γ * (k : ℝ)) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    ring
  have e2 : (3 : ℝ) ^ (r - k) * ((3 : ℝ) ^ r)⁻¹ = ((3 : ℝ) ^ k)⁻¹ := by
    rw [zpow_sub₀ three_ne_zero]
    field_simp
  rw [smul_smul, e1, smul_smul, e2]

/-- Rescaling, in terms of `originSlope`. -/
private theorem exists_scaled (J : ℕ) (r : ℤ) (γ σ : ℝ) (hσ : 0 < σ) (F : ShellField d) (ξ : Vec d)
    (w : H10Function (cube (0 : Vec d) 0))
    (hw : IsPoisson 1 w (fun x ↦ matVecMul (F x) ξ)) :
    let η := (3 : ℝ) ^ (γ * (r : ℝ)) / σ
    ∃ ψ : H10Function (cube (0 : Vec d) r),
      IsPoisson σ ψ (fun x ↦ matVecMul (Separation.qicm_shellShift γ F 1 {r} r x) ξ) ∧
      cubeOscillation (cube 0 r) r ψ.toH1Function.toFun =
        η * cubeOscillation (cube 0 0) 0 w.toH1Function.toFun ∧
      originSlope (r - J) ψ.toH1Function.toFun = η • originSlope (-(J : ℤ)) w.toH1Function.toFun ∧
      affineExcessScaled (r - J) (cube 0 (r - J)) ψ.toH1Function.toFun =
        η * affineExcessScaled (-(J : ℤ)) (cube 0 (-(J : ℤ))) w.toH1Function.toFun := by
  intro η
  have key (r' q : ℤ) (h1 : 0 + r = r') (h2 : -(J : ℤ) + r = q) :
      ∃ ψ : H10Function (cube (0 : Vec d) r'),
        IsPoisson σ ψ (fun x ↦ matVecMul (Separation.qicm_shellShift γ F 1 {r} r x) ξ) ∧
        cubeOscillation (cube 0 r') r' ψ.toH1Function.toFun =
          η * cubeOscillation (cube 0 0) 0 w.toH1Function.toFun ∧
        originSlope q ψ.toH1Function.toFun = η • originSlope (-(J : ℤ)) w.toH1Function.toFun ∧
        affineExcessScaled q (cube 0 q) ψ.toH1Function.toFun =
          η * affineExcessScaled (-(J : ℤ)) (cube 0 (-(J : ℤ))) w.toH1Function.toFun := by
    subst h1 h2
    obtain ⟨ψ, h1, h2, h3, h4⟩ := Separation.qigrowA_scaled_poisson 0 J r (by omega) γ 1 σ one_pos hσ
      F ξ {r} (Finset.mem_singleton_self r) w (by simpa only [IsPoisson, one_smul] using hw)
    rw [one_mul] at h2 h3 h4
    have m1 : MemLp ψ.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ) + r))) :=
      ψ.toH1Function.memL2.mono_measure
        (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
    have m2 : MemLp w.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ)))) :=
      w.toH1Function.memL2.mono_measure
        (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
    refine ⟨ψ, h1, h2, ?_, h4⟩
    rw [originSlope_eq m1, originSlope_eq m2]
    exact h3
  exact key r (r - J) (zero_add r) (by omega)

/-- The coefficient in (e.bsD.quad), with `b = β σ₀²`. -/
@[expose] noncomputable def tiltGain (d : ℕ) (b : ℝ) (r₀ J L : ℕ) : ℝ :=
  quadConst d * Real.log 3 / (spacing d : ℝ) ^ d * b * ((J : ℝ) - quadJ₀ d - 2) *
    effLength d r₀ J L

/-- **The mean part of the response**, from (e.bsD.resp) and (e.bsD.quad). -/
theorem exists_mean_response (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2), ∀ γ : ℝ, 0 < γ →
      γ ≤ 1 / 4 → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      ∀ β : ℝ, 0 < β → β ≤ 1 / 4 → ∀ r₀ J L : ℕ,
      quadR₀ d ≤ r₀ → quadJ₀ d + 4 ≤ J → r₀ + quadM d + J + 2 ≤ L →
      ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ f : Vec d → Mat d, IsTiltMean M β Z f →
      ∀ (r : ℤ) (σ : ℝ), 0 < σ → ∀ ξ : Vec d,
      let η := (3 : ℝ) ^ (γ * (r : ℝ)) / σ
      ∃ ψ : H10Function (cube (0 : Vec d) r),
        IsPoisson σ ψ (fun x ↦ matVecMul (meanShells f γ (r - 3 * L - 3) r x) ξ) ∧
        cubeOscillation (cube 0 r) r ψ.toH1Function.toFun +
          affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) ψ.toH1Function.toFun ≤
            η * (C * β * L * vecNorm ξ) ∧
        vecNorm (originSlope (r - J) ψ.toH1Function.toFun) ≤ η * (C * β * J * L * vecNorm ξ) ∧
        vecNorm (originSlope (r - J) ψ.toH1Function.toFun -
            η • tiltGain d (β * integratedCovariance ρ hρ) r₀ J L • matVecMul (quadStrain d) ξ) ≤
          η * (C * β * (L + β ^ 2 * J * L + ((3 : ℝ) ^ r₀)⁻¹ * L + J ^ 2 +
            γ * J * L * (L + J)) * vecNorm ξ) := by
  obtain ⟨C, hC, htilt⟩ := exists_tilt_quadrupole_response d hd
  refine ⟨C, hC, ?_⟩
  intro cstar hcstar γ hγ hγ4 M hM hRot ρ hρ β hβ hβ4 r₀ J L hr₀ hJ hL Z hZ f hf r σ hσ ξ η
  obtain ⟨g, hg⟩ := hf.exists_shellField hM.2.2 hβ.le (by linarith only [hβ4])
  obtain ⟨hF1, hF2⟩ := scaled_field g γ (r - 3 * L - 3) r
  set F := ShellField.sum (Finset.Ioc (r - 3 * L - 3) r) fun k ↦ ShellField.triadicScale γ (k - r) g
  have hη : 0 ≤ η := by positivity
  have hmem : MemVectorL2 (cube (0 : Vec d) 0) fun x ↦ matVecMul (F x) ξ :=
    Fresh.memVectorL2_oneShellForcing (isBox_cube (0 : Vec d) 0).isBounded F ξ
  obtain ⟨w, hw⟩ := exists_isPoisson one_pos hmem
  have hw' : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) w.toH1Function
      (fun y ↦ matVecMul (stackedField f γ r (Finset.Ioc (r - 3 * L - 3) r) y) ξ) := by
    simpa only [IsPoisson, one_smul, hF1, ← hg] using hw
  obtain ⟨t1, t2⟩ := htilt cstar hcstar γ hγ hγ4 M hM hRot β hβ hβ4 r₀ J L hr₀ hJ hL Z hZ f hf r _
    subset_rfl ξ w hw'
  have mw : MemLp w.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ)))) :=
    w.toH1Function.memL2.mono_measure
      (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
  obtain ⟨t3, t4⟩ := t2 mw
  have t5 := t4 (fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc]
    omega)
  rw [show affineSlope (cube (0 : Vec d) (-(J : ℤ))) (isBox_cube (0 : Vec d) (-(J : ℤ))).affineDomain
    (mw.toLp _) = originSlope (-(J : ℤ)) w.toH1Function.toFun from (originSlope_eq mw).symm] at t3 t5
  obtain ⟨ψ, p1, p2, p3, -⟩ := exists_scaled J r γ σ hσ F ξ w hw
  obtain ⟨φ, q1, -, -, q4⟩ := exists_scaled (J - 2) r γ σ hσ F ξ w hw
  have hfield : (fun x ↦ matVecMul (Separation.qicm_shellShift γ F 1 {r} r x) ξ) =
      fun x ↦ matVecMul (meanShells f γ (r - 3 * L - 3) r x) ξ := by
    funext x
    rw [hF2, ← hg]
  have hae := p1.unique hσ q1
    (Fresh.memVectorL2_oneShellForcing (isBox_cube (0 : Vec d) r).isBounded _ ξ)
  have hex : affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) ψ.toH1Function.toFun =
      η * affineExcessScaled (-(J : ℤ) + 2) (cube 0 (-(J : ℤ) + 2)) w.toH1Function.toFun := by
    have e1 : r - ((J - 2 : ℕ) : ℤ) = r - J + 2 := by omega
    have e2 : -((J - 2 : ℕ) : ℤ) = -(J : ℤ) + 2 := by omega
    rw [e1, e2] at q4
    rw [← q4]
    exact excess_congr_ae _ (ae_restrict_of_ae_restrict_of_subset
      (compare_cube_mono (0 : Vec d) (by omega : r - (J : ℤ) + 2 ≤ r)) hae)
  rw [hfield] at p1
  refine ⟨ψ, p1, ?_, ?_, ?_⟩
  · rw [p2, hex, ← mul_add]
    exact mul_le_mul_of_nonneg_left t1 hη
  · rw [p3, chain_vecNorm_smul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left t3 hη
  · rw [p3, ← smul_sub, chain_vecNorm_smul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left t5 hη

end QuenchedIntermittency.QuadrupoleGrowth
