module

public import QuenchedIntermittency.Separation.DirField.Field
public import QuenchedIntermittency.Separation.DirField.Strain
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import AnomalousScaling.Prelim.Defs.Seminorms
import QuenchedIntermittency.Separation.DirMain.Energy
import QuenchedIntermittency.Separation.DirMain.Matrix
import QuenchedIntermittency.Separation.DirMain.Projection
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Shell.CellSolution

/-! # The direction of the shifts

Lemma 10.2 (`08-separation.tex:42–53`). The energy bound exploits the support of the forcing, while
the strain approximation is read off from the weak gradient on the smaller cube.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

/-- Lemma 10.2. A unit Cameron–Martin direction supported within `□_{r₀+2}`
has uniformly bounded size and produces a zero-trace Poisson solution with small
large-cube oscillation and the stated strain approximation on every `□_{-J}`. -/
theorem qidir_direction (d : ℕ) [NeZero d] (cG : ℝ) (hcG : 0 < cG) :
    ∃ (rstar : ℕ) (C : ℝ), 0 < C ∧
    ∀ (Mg : ABKModel d) (γ : ℝ), IsShellModel Mg γ cG → IsRotationInvariant Mg →
      IsCentredGaussianProcess qicm_coord Mg.P.toMeasure →
      ∀ (r₀ : ℤ) (_hr : (rstar : ℤ) ≤ r₀),
        ∃ (f : ShellField d) (Z : ShellField d → ℝ)
          (hZ : MemLp Z 2 (ShellField.zeroShellLaw Mg.P).toMeasure),
          hZ.toLp Z ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure ∧
          (∫ j, Z j ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure) = 1 ∧
          (∀ x i m, f x i m = ∫ j, j x i m * Z j ∂(ShellField.zeroShellLaw Mg.P).toMeasure) ∧
          tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) ∧
          (∀ x, shellWeight 0 f x ≤ C) ∧
          ∀ (L : ℤ) (_hL : r₀ + 3 ≤ L), ∀ ξ : Vec d,
            ∃ w : H10Function (cube (0 : Vec d) L),
              IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
                w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
              cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
                C * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
              ∀ (J : ℤ) (_hJ : 2 ≤ J),
                let V := cube (0 : Vec d) (-J)
                let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
                  (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
                vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
                  (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
                  affineExcessScaled (-J) V u.toFun ≤
                  C * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
                    vecNorm ξ := by
  obtain ⟨rstar, A, hA, hmatrix⟩ := qidirC_matrix d cG hcG
  obtain ⟨B, hB, hfield⟩ := qidirB_exists_field d
  obtain ⟨D, hD, hfit⟩ := qidirC_projection d
  let R := (3 : ℝ) ^ ((d : ℝ) / 2)
  let K := schauderDirichletPoincareConst d * d * B
  let C := max B (max K (D * d * A * R))
  refine ⟨rstar + 1, C, hB.trans_le (le_max_left ..), fun Mg γ hM hI hg r₀ hr ↦ ?_⟩
  have hr' : (rstar : ℤ) ≤ r₀ - 1 := by push_cast at hr; omega
  obtain ⟨hgeom, hnorm, hstrain⟩ := hmatrix Mg γ hM hI (r₀ - 1) hr'
  obtain ⟨f, hZ, hgauss, hZ₂, hcov, hsize, hsupp⟩ :=
    hfield Mg γ cG hM hg (r₀ - 1) hgeom hnorm
  have hsupp' : ∀ x ∉ cube (0 : Vec d) (r₀ + 1), f x = 0 := by
    simpa only [show r₀ - 1 + 2 = r₀ + 1 by omega] using hsupp
  refine ⟨f, _, hZ, hgauss, hZ₂, hcov, ?_, fun x ↦ (hsize x).trans (le_max_left ..), ?_⟩
  · have hsub : Function.support (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 1) :=
      fun x hx ↦ by by_contra hn; exact hx (hsupp' x hn)
    have hclosed : closure (cube (0 : Vec d) (r₀ + 1)) ⊆
        {x | ‖x - (0 : Vec d)‖ ≤ (3 : ℝ) ^ (r₀ + 1) / 2} :=
      closure_minimal (fun x hx ↦ (mem_cube_iff_norm_sub_lt.1 hx).le)
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    intro x hx
    apply mem_cube_iff_norm_sub_lt.2
    exact (hclosed (closure_mono hsub hx)).trans_lt
      (div_lt_div_of_pos_right (zpow_lt_zpow_right₀ (by norm_num) (by omega)) two_pos)
  intro L hL ξ
  let U := cube (0 : Vec d) L
  let hU := cube_isDomain (0 : Vec d) L
  let g (x : Vec d) := matVecMul (f x) ξ
  obtain ⟨w, hwgrad, hw⟩ := AnomalousScaling.Prelim.Shell.solutionGrad_from_cellRepresentative
    (compare_cube_domain (0 : Vec d) L).1 hU (isUniformlyElliptic_one U)
      (oneShellForcing hU.2.1 f ξ) g (coeFn_oneShellForcing hU.2.1 f ξ)
  have hw' : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U w.toH1Function g := by
    intro φ
    change (∫ x in U, vecDot (matVecMul (1 : Mat d) (w.grad x)) (φ.grad x)) = _
    simp only [show ∀ a : Vec d, matVecMul (1 : Mat d) a = a from Matrix.one_mulVec]
    exact hw φ
  refine ⟨w, hw', ?_, ?_⟩
  · have hen := qidirC_energy (show r₀ + 1 ≤ L by omega) hB.le f hsize hsupp' ξ w hw'
    have hK : 0 ≤ K := by
      have := schauderDirichletPoincareConst_nonneg d
      dsimp only [K]
      positivity
    have hKC : K ≤ C := (le_max_left K _).trans (le_max_right B _)
    have hweight : (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - ((r₀ + 1 : ℤ) : ℝ)) / 2)) ≤
        (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [show (0 : ℝ) ≤ d by positivity]
    exact hen.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hKC hweight (by positivity) (hK.trans hKC)) (vecNorm_nonneg _))
  intro J hJ V u
  let e := matVecMul (qidirB_strain d cG) ξ
  let t := (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2))
  let s := (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)
  let S := A * R * (t + s)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
  have hs : 0 ≤ s := by
    have h : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    exact mul_nonneg (by linarith only [h]) (by positivity)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hA.le (zero_le_one.trans hR)) (add_nonneg ht hs)
  have hpow : (3 : ℝ) ^ (-((d : ℝ) * (r₀ - 1 : ℤ) / 2)) = R * t := by
    dsimp only [R, t]
    rw [← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have hentry (x : Vec d) (hx : x ∈ V) (a b : Fin d) :
      |oneShellMatrix hU f x a b - qidirB_strain d cG a b| ≤ S := by
    have h := hstrain f hcov hZ hZ₂ L J (by omega) hJ x hx a b
    change _ ≤ A * ((3 : ℝ) ^ (-((d : ℝ) * (r₀ - 1 : ℤ) / 2)) + s) at h
    rw [hpow] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_left hs hR)) hA.le).trans_eq ?_)
    dsimp only [S]
    ring
  have hcoord (x : Vec d) (hx : x ∈ V) (a : Fin d) :
      |matVecMul (oneShellMatrix hU f x) ξ a - e a| ≤ d * S * vecNorm ξ := by
    simp only [e, matVecMul, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _b : Fin d, S * vecNorm ξ := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul (hentry x hx a b) (compare_abs_le_vecNorm ξ b) (abs_nonneg _) hS
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hwψ : w.grad =ᵐ[volume.restrict U] fun x ↦ matVecMul (oneShellMatrix hU f x) ξ :=
    hwgrad.symm.trans ((solutionGrad_oneShell_ae hU (isUniformlyElliptic_one U) f ξ _
      ((coeFn_hilbertVectorL2ToVectorL2 _).trans
        ((coeFn_oneShellForcing hU.2.1 f ξ).mono fun _ hx ↦
          (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_ofVec _)))).trans
          (oneShellMatrix_mulVec_ae hU f ξ).symm)
  have hsub : V ⊆ U := chainA_cube_subset (0 : Vec d) (by omega)
  have hg' : ∀ᵐ x ∂volume.restrict V, ∀ k, |u.grad x k - e k| ≤ d * S * vecNorm ξ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwψ,
      ae_restrict_mem (cube_isDomain (0 : Vec d) (-J)).1.measurableSet] with x hx hxV k
    change |w.grad x k - e k| ≤ _
    rw [hx]
    exact hcoord x hxV k
  have hK' := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d by positivity) hS) (vecNorm_nonneg ξ)
  refine (hfit (0 : Vec d) (-J) u e hK' hg').trans ?_
  have hDC : D * d * A * R ≤ C := (le_max_right K _).trans (le_max_right B _)
  change D * (d * S * vecNorm ξ) ≤ C * (t + s) * vecNorm ξ
  calc
    _ = (D * d * A * R) * (t + s) * vecNorm ξ := by dsimp only [S]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (add_nonneg ht hs))
      (vecNorm_nonneg _)

end QuenchedIntermittency.Separation
