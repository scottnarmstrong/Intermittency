module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Main
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Law
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Boxes
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Covariance
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Mean

/-! # The quadrupole response of the tilted shells

Step D3 of `sections/13-bshells.tex` (lines 200–220): (e.bsD.resp) and (e.bsD.quad) for the mean
field of the single-shell tilt with the matrices `𝐀(z/|z|)` at the sites whose cells lie in
`□_L ∖ □_{r₀}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellTilt

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- The sites whose cells lie in the shell `□_L ∖ □_{r₀}` form a finite set, with at most
`D₀^{-d} 3^{dL}` elements. -/
theorem exists_shellSites (d r₀ L : ℕ) :
    ∃ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) ∧
      (Z.card : ℝ) ≤ ((spacing d : ℝ) ^ d)⁻¹ * ((3 : ℝ) ^ L) ^ d := by
  have hD := spacing_pos d
  have hD1 : (1 : ℝ) ≤ spacing d := by linarith only [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]
  have hfin : {z : Fin d → ℤ | siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀}.Finite := by
    refine (Set.finite_Icc (fun _ : Fin d ↦ -(3 ^ L : ℤ)) fun _ ↦ (3 ^ L : ℤ)).subset fun z hz ↦ ?_
    have hmem : site z ∈ siteCell z := fun i ↦
      ⟨by linarith only [hD1], by linarith only [hD1]⟩
    have h := (norm_of_mem_shell (hz hmem)).2
    have h1 (i : Fin d) : |z i| ≤ 3 ^ L := by
      have h2 := (norm_le_pi_norm (site z) i).trans h.le
      rw [Real.norm_eq_abs, site, abs_mul, abs_of_nonneg (by linarith only [hD1])] at h2
      have h3 : |(z i : ℝ)| ≤ (3 : ℝ) ^ L := by
        have h4 := le_mul_of_one_le_left (abs_nonneg (z i : ℝ)) hD1
        have h5 : (0 : ℝ) < 3 ^ L := by positivity
        linarith only [h2, h4, h5]
      exact_mod_cast h3
    exact ⟨fun i ↦ (abs_le.1 (h1 i)).1, fun i ↦ (abs_le.1 (h1 i)).2⟩
  refine ⟨hfin.toFinset, fun z ↦ hfin.mem_toFinset, ?_⟩
  set Z := hfin.toFinset with hZ
  have hsum : volume.real (⋃ z ∈ Z, siteCell z) = Z.card * (spacing d : ℝ) ^ d := by
    rw [measureReal_biUnion_finset (fun z _ w _ hzw ↦ disjoint_siteCell hzw)
      (fun z _ ↦ measurableSet_siteCell z) fun z _ ↦ (volume_siteCell_lt_top z).ne]
    simp only [volumeReal_siteCell, Finset.sum_const, nsmul_eq_mul]
  have hle : volume.real (⋃ z ∈ Z, siteCell z) ≤ ((3 : ℝ) ^ L) ^ d := by
    refine (measureReal_mono (Set.iUnion₂_subset fun z hz ↦
      ((hfin.mem_toFinset.1 hz).trans Set.sdiff_subset))
      (isBox_cube (0 : Vec d) L).isBounded.measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def, chain_volume_cube, zpow_natCast]
  rw [hsum] at hle
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hle

/-- **Step D3** for the mean field `f` of the tilted shell: (e.bsD.resp) and, if the shells contain
the scales `r - L, …, r - r₀ - M_d - J + J₀`, (e.bsD.quad). -/
theorem exists_tilt_quadrupole_response (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2), ∀ γ : ℝ, 0 < γ →
      γ ≤ 1 / 4 → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      ∀ β : ℝ, 0 < β → β ≤ 1 / 4 → ∀ r₀ J L : ℕ,
      quadR₀ d ≤ r₀ → quadJ₀ d + 4 ≤ J → r₀ + quadM d + J + 2 ≤ L →
      ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ f : Vec d → Mat d,
      (∀ x a b, f x a b = ∫ j : ShellField d, j x a b
        ∂shellTilt M β Z fun z ↦ angularMatrix ((vecNorm (site z))⁻¹ • site z)) →
      ∀ (r : ℤ) (I : Finset ℤ), I ⊆ Finset.Ioc (r - 3 * L - 3) r →
      ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) 0)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function
        (fun y ↦ matVecMul (stackedField f γ r I y) ξ) →
      cubeOscillation (cube (0 : Vec d) 0) 0 ψ.toH1Function.toFun +
          affineExcessScaled (-(J : ℤ) + 2) (cube (0 : Vec d) (-(J : ℤ) + 2))
            ψ.toH1Function.toFun ≤ C₃ * β * L * vecNorm ξ ∧
      ∀ hψ : MemLp ψ.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ)))),
        let s := affineSlope (cube (0 : Vec d) (-(J : ℤ)))
          (isBox_cube (0 : Vec d) (-(J : ℤ))).affineDomain (hψ.toLp _)
        vecNorm s ≤ C₃ * β * J * L * vecNorm ξ ∧
        (Finset.Icc (r - L) (r - r₀ - quadM d - J + quadJ₀ d) ⊆ I →
          vecNorm (s - (quadConst d * Real.log 3 / (spacing d : ℝ) ^ d *
              (β * integratedCovariance ρ hρ) * ((J : ℝ) - quadJ₀ d - 2) *
                effLength d r₀ J L) • matVecMul (quadStrain d) ξ) ≤
            C₃ * β * (L + β ^ 2 * J * L + ((3 : ℝ) ^ r₀)⁻¹ * L + J ^ 2 +
              γ * J * L * (L + J)) * vecNorm ξ) := by
  obtain ⟨C₁, hC₁, hfield⟩ := exists_meanField
  obtain ⟨C₂, hC₂, hmean⟩ := exists_mean_estimate d hd
  obtain ⟨Cd, hCd, hcov⟩ := integratedCovariance_spec d hd
  obtain ⟨K₁, hK₁, hresp⟩ := exists_stacked_response d
  obtain ⟨K₂, hK₂, hquad⟩ := exists_quadrupole_slope d hd
  set a := C₁ + Cd with ha
  have ha0 : 0 < a := by positivity
  refine ⟨K₁ * a + K₂ * (a + C₂), by positivity, ?_⟩
  intro cstar hcstar γ hγ hγ₁ M hM hRot ρ hρ β hβ hβ₁ r₀ J L hr₀ hJ hL Z hZ f hf r I hI ξ ψ hψ
  have hβ₂ : β ≤ 1 / 2 := by linarith only [hβ₁]
  have hA : ∀ z ∈ Z, IsTiltMatrix (angularMatrix ((vecNorm (site z))⁻¹ • site z)) :=
    fun z _ ↦ isTiltMatrix_angularMatrix (vecNorm_normalize_le _)
  obtain ⟨g, hg, hoff, hgb⟩ := hfield d M hM.2.2 Z _ hA β hβ.le hβ₂
  have hfg : f = fun x ↦ g x := funext fun x ↦ Matrix.ext fun a b ↦ (hf x a b).trans (hg x a b).symm
  have hcont (a b : Fin d) : Continuous fun x ↦ f x a b := by
    rw [hfg]
    open scoped Matrix.Norms.Elementwise in
    exact (ShellField.contDiff_two g).continuous.matrix_elem a b
  have hbound (x : Vec d) (i k : Fin d) : |f x i k| ≤ a * β := by
    rw [hfg]
    refine (abs_entry_le_matrixOperatorNorm _ i k).trans
      ((matrixOperatorNorm_le_shellWeight g x).trans ((hgb x).trans ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCd.le) hβ.le
  have hzero (w : Vec d) (hw : ∀ z ∈ Z, w ∉ siteCell z) : f w = 0 := by
    rw [hfg]
    exact hoff w fun z hz hwz ↦ hw z hz (siteBlock_subset_siteCell z hwz)
  have hsupp (x : Vec d) (hx : f x ≠ 0) : x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀ := by
    by_contra hxs
    exact hx (hzero x fun z hz hxz ↦ hxs ((hZ z).1 hz hxz))
  obtain ⟨-, -, -, hσ0, hσ1, -⟩ := hcov cstar hcstar γ hγ hγ₁ M hM hRot
  have hm : |β * integratedCovariance ρ hρ| ≤ a * β := by
    rw [abs_of_nonneg (mul_nonneg hβ.le hσ0), mul_comm]
    exact mul_le_mul_of_nonneg_right (hσ1.trans (le_add_of_nonneg_left hC₁.le)) hβ.le
  have hξ := vecNorm_nonneg ξ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hK : K₁ * a ≤ K₁ * a + K₂ * (a + C₂) := le_add_of_nonneg_right (by positivity)
  obtain ⟨h1, h2⟩ := hresp f (a * β) γ r₀ L J r I hcont hbound hsupp hγ.le (by omega)
    (fun k hk ↦ (Finset.mem_Ioc.1 (hI hk)).2) ξ ψ hψ
  refine ⟨h1.trans ?_, fun hψL ↦ ⟨(h2 hψL).trans ?_, fun hI' ↦ ?_⟩⟩
  · calc _ = K₁ * a * (β * L * vecNorm ξ) := by ring
      _ ≤ (K₁ * a + K₂ * (a + C₂)) * (β * L * vecNorm ξ) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  · calc _ = K₁ * a * (β * J * L * vecNorm ξ) := by ring
      _ ≤ (K₁ * a + K₂ * (a + C₂)) * (β * J * L * vecNorm ξ) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  · have hδ (z : Fin d → ℤ) (hz : z ∈ Z) (i k : Fin d) : |(∫ w in siteCell z, f w i k) -
        β * integratedCovariance ρ hρ * angularMatrix ((vecNorm (site z))⁻¹ • site z) i k| ≤
          C₂ * β ^ 3 := by
      simp only [hf]
      exact hmean cstar hcstar γ hγ hγ₁ M hM hRot Z _ hA β hβ.le hβ₂ z hz i k
    refine (hquad f (a * β) γ (β * integratedCovariance ρ hρ) (C₂ * β ^ 3) r₀ L J r I Z hcont
      hbound hm (by positivity) hγ.le hr₀ hJ hL hZ hzero hδ hI hI' ξ ψ hψ hψL).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hξ
    set E : ℝ := L + J ^ 2 + γ * J * L * (L + J) with hE
    have hE0 : 0 ≤ E := by positivity
    set T : ℝ := L + β ^ 2 * J * L + ((3 : ℝ) ^ r₀)⁻¹ * L + J ^ 2 + γ * J * L * (L + J) with hT
    have h3 : 0 ≤ ((3 : ℝ) ^ r₀)⁻¹ * L := by positivity
    have h4 : 0 ≤ β ^ 2 * J * L := by positivity
    have hT0 : 0 ≤ T := by positivity
    have h5 : E ≤ T := by linarith only [h3, h4, hE, hT]
    have h6 : β ^ 2 * J * L ≤ T := by linarith only [h3, hE0, hE, hT]
    calc _ = K₂ * β * (a * E + C₂ * (β ^ 2 * J * L)) := by ring
      _ ≤ K₂ * β * (a * T + C₂ * T) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h5 ha0.le) (mul_le_mul_of_nonneg_left h6 hC₂.le))
          (by positivity)
      _ = K₂ * (a + C₂) * (β * T) := by ring
      _ ≤ (K₁ * a + K₂ * (a + C₂)) * (β * T) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = _ := by ring

end QuenchedIntermittency.ShellQuadrupole
