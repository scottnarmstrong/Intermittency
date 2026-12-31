module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.TiltedMatrix
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Shell.CellSolution
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Field
import QuenchedIntermittency.Separation.DirMain.Energy
import QuenchedIntermittency.Separation.DirMain.Projection
import QuenchedIntermittency.Separation.Direction.Continuity

/-! # The response to the tilted field

Section 11, Step 1(ii). The mean `f^{(K)}` of the tilted shell satisfies the conclusions of the
lemma on the direction of the shifts, with the tilted strain matrix `𝐃^{(K)}` in place of the strain
matrix and with constants linear in `1 + K`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.Root AnomalousScaling.SubGaussian
open AnomalousScaling.TwoLevel QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderTilt

/-- The Dirichlet solution on `□_L` with forcing `f ξ`. If its one-shell matrix is within `S` of a
constant matrix `E` on `□_{-J}`, then its best affine fit there has slope `E ξ` and excess zero up to
a multiple of `S |ξ|`. -/
theorem exists_solution_affine_le (d : ℕ) [NeZero d] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ShellField d) (L : ℤ) (ξ : Vec d),
      ∃ w : H10Function (cube (0 : Vec d) L),
        IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
          w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
        ∀ (J : ℤ) (hJ : -J ≤ L) (E : Mat d) (S : ℝ), 0 ≤ S →
          (∀ x ∈ cube (0 : Vec d) (-J), ∀ a b,
            |oneShellMatrix (cube_isDomain (0 : Vec d) L) f x a b - E a b| ≤ S) →
          let V := cube (0 : Vec d) (-J)
          let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
            (chainA_cube_subset (0 : Vec d) hJ)
          vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J)) (u.memL2.toLp u.toFun) -
            matVecMul E ξ) + affineExcessScaled (-J) V u.toFun ≤ D * S * vecNorm ξ := by
  obtain ⟨D, hD, hfit⟩ := qidirC_projection d
  refine ⟨D * d, by positivity, fun f L ξ ↦ ?_⟩
  have hU := cube_isDomain (0 : Vec d) L
  have hell := isUniformlyElliptic_one (cube (0 : Vec d) L)
  obtain ⟨w, hgrad, hw⟩ := AnomalousScaling.Prelim.Shell.solutionGrad_from_cellRepresentative
    (compare_cube_domain (0 : Vec d) L).1 hU hell (oneShellForcing hU.2.1 f ξ) _
    (coeFn_oneShellForcing hU.2.1 f ξ)
  refine ⟨w, fun φ ↦ ?_, ?_⟩
  · refine Eq.trans ?_ (hw φ)
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact congrArg (vecDot · (φ.grad x)) (Matrix.one_mulVec (w.grad x))
  intro J hJ E S hS hE V u
  have hforce := (coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 f ξ)).trans
    ((coeFn_oneShellForcing hU.2.1 f ξ).mono fun _ hx ↦
      (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_ofVec _))
  have hΨ : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) L),
      w.grad x = matVecMul (oneShellMatrix hU f x) ξ :=
    hgrad.symm.trans ((solutionGrad_oneShell_ae hU hell f ξ _ hforce).trans
      (oneShellMatrix_mulVec_ae hU f ξ).symm)
  have hV : ∀ᵐ x ∂volume.restrict V, ∀ k, |u.grad x k - matVecMul E ξ k| ≤ d * (S * vecNorm ξ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (chainA_cube_subset (0 : Vec d) hJ) hΨ,
      ae_restrict_mem (cube_isDomain (0 : Vec d) (-J)).1.measurableSet] with x hx hxV k
    have h1 : u.grad x k - matVecMul E ξ k =
        ∑ b, (oneShellMatrix hU f x k b - E k b) * ξ b := by
      change w.grad x k - _ = _
      rw [hx]
      simp only [matVecMul, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∀ b ∈ Finset.univ, |(oneShellMatrix hU f x k b - E k b) * ξ b| ≤ S * vecNorm ξ :=
      fun b _ ↦ (abs_mul _ _).trans_le
        (mul_le_mul (hE x hxV k b) (compare_abs_le_vecNorm ξ b) (abs_nonneg _) hS)
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (mul_nonneg hS (vecNorm_nonneg ξ))
  exact (hfit (0 : Vec d) (-J) u _ h0 hV).trans_eq (by ring)

/-- **The tilted field and its response** (Section 11, Step 1(ii)). For `r ≥ r_*` and `K ≥ 0`, the
mean `f` of the shell tilted by `K 𝖷^{(r)}` is a shell field of size at most `C K`, supported in
`□_{r+2}`; the Dirichlet solution on `□_L` with forcing `f ξ` has small oscillation on `□_L`, and on
`□_{-J}` it is close to the linear function of slope `𝐃^{(K)} ξ`. -/
theorem exists_tiltedField_response (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (rstar : ℕ) (C : ℝ), Real.sqrt d ≤ 3 ^ rstar ∧ 0 < C ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)), IsModelZeroShellLaw cstar ρ →
      ∀ r : ℕ, rstar ≤ r → ∀ K : ℝ, 0 ≤ K →
      let X := truncatedStrain (d := d) cstar r
      let ν := ρ.toMeasure.tilted fun j ↦ K * X j
      ∃ f : ShellField d,
        (∀ x i m, Integrable (fun j : ShellField d ↦ j x i m) ν ∧ f x i m = ∫ j, j x i m ∂ν) ∧
        tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r + 2) ∧
        (∀ x, shellWeight 0 f x ≤ C * K) ∧
        ∀ (L : ℤ) (_hL : (r : ℤ) + 3 ≤ L), ∀ ξ : Vec d,
          ∃ w : H10Function (cube (0 : Vec d) L),
            IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
              w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
            cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
              C * K * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r - 2) / 2)) * vecNorm ξ ∧
            ∀ (J : ℤ) (_hJ : 0 ≤ J),
              let V := cube (0 : Vec d) (-J)
              let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
                (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
              vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J)) (u.memL2.toLp u.toFun) -
                matVecMul (tiltedStrainMatrix d cstar (deriv (cgf X ρ.toMeasure) K)) ξ) +
                affineExcessScaled (-J) V u.toFun ≤
                C * (1 + K) * ((3 : ℝ) ^ (-((d : ℝ) * r / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
                  vecNorm ξ := by
  obtain ⟨β, hβ, hpsi⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  obtain ⟨A, hA, hfield⟩ := exists_tiltedField d cstar hcstar
  obtain ⟨B, hB, hmatrix⟩ := exists_tiltedMatrix_error d cstar hcstar
  obtain ⟨D, hD, hsol⟩ := exists_solution_affine_le d
  obtain ⟨rstar, hrstar⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (by norm_num : (1 : ℝ) < 3)
  let N := schauderDirichletPoincareConst d * d
  have hN : 0 ≤ N := mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg d)
  refine ⟨rstar, A + N * A + D * B, hrstar.le, by positivity, ?_⟩
  intro ρ hρ r hr K hK X ν
  have hr' : Real.sqrt d ≤ 3 ^ r :=
    hrstar.le.trans (pow_le_pow_right₀ (by norm_num) hr)
  obtain ⟨f, hf, hsize, hzero, hsupp⟩ := hfield ρ hρ r hr' K hK
  refine ⟨f, hf, hsupp, fun x ↦ (hsize x).trans ?_, fun L hL ξ ↦ ?_⟩
  · have : 0 ≤ (N * A + D * B) * K := by positivity
    linarith only [this]
  obtain ⟨w, hw, hfit⟩ := hsol f L ξ
  refine ⟨w, hw, ?_, fun J hJ ↦ ?_⟩
  · refine (qidirC_energy (r := (r : ℤ) + 2) (by omega) (by positivity) f hsize hzero ξ w hw).trans ?_
    rw [show ((L : ℝ) - ((r : ℤ) + 2 : ℤ)) = (L : ℝ) - r - 2 by push_cast; ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (vecNorm_nonneg _)
    have : 0 ≤ (A + D * B) * K := by positivity
    change N * (A * K) ≤ _
    linarith only [this]
  · have hs : 0 ≤ (1 + (J : ℝ)) * (3 : ℝ) ^ (-J) := by
      have : (0 : ℝ) ≤ J := by exact_mod_cast hJ
      positivity
    set t := (3 : ℝ) ^ (-((d : ℝ) * r / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J) with ht
    have ht0 : 0 ≤ t := by positivity
    refine (hfit J (by omega) _ (B * (1 + K) * t) (by positivity) fun y hy a b ↦ ?_).trans ?_
    · have h := (hmatrix ρ hρ r K hK L J (by omega) hJ y hy a b).2
      obtain ⟨M, hM, -, rfl⟩ := hρ.2
      have hXm : Measurable X := measurable_truncatedStrain cstar r
      have hyL : y ∈ cube (0 : Vec d) L := chainA_cube_subset (0 : Vec d) (by omega) hy
      have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure
        (ShellField.zeroShellLaw M.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
      have hG := (memLp_tilt_density (identDistrib_truncatedStrain_neg M cstar r) hβ
        ((hpsi M M.gamma hM).2 r).1 K).1.comp_measurePreserving hmp
      have he := qidir_expect M M.gamma cstar hM (g := fun ω ↦ ω) measurable_id Measure.map_id L
        (((hXm.const_mul K).exp.div_const _).comp hmp.measurable) hG f (fun x k m ↦
          (hf x k m).2.trans (integral_tilted_zeroShellLaw M hXm
            (ShellField.measurable_eval_entry x k m) K)) a b y hyL
      rw [← he]
      refine le_of_eq_of_le ?_ h
      rw [integral_tilted_zeroShellLaw M hXm (measurable_oneShellMatrix _ hyL a b) K]
      rfl
    · refine mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _)
      have : 0 ≤ (A + N * A) * ((1 + K) * t) := by positivity
      linarith only [this]

end QuenchedIntermittency.OrderTilt
