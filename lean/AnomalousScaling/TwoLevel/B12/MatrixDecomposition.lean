module

public import AnomalousScaling.TwoLevel.B12.MatrixTerms
import AnomalousScaling.TwoLevel.B12.ResponseGradient
import AnomalousScaling.TwoLevel.B12.Duality
import AnomalousScaling.TwoLevel.B12.FreshAverage
import AnomalousScaling.TwoLevel.B12.Pairings
import AnomalousScaling.TwoLevel.B12.UpperFit
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Frozen.eq_solution_iff

/-!
# Identification of the matrices in the two-level slope

The dipole expansion of each entry, split into the lower-shell terms and the
interactions of one lower and one upper shell (AZ 09:494–502), gives the
decomposition of the matrix in AZ Theorem 9.2(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

private theorem integral_shell_add_sum {z : Vec d} {l : ℤ}
    (j : ShellField d) (g : Vec d → Vec d) (hg : MemVectorL2 (cube z l) g)
    (ξ : Vec d) (J : Finset ℤ) (F : ℤ → Vec d → Vec d)
    (hF : ∀ k ∈ J, MemVectorL2 (cube z l) (F k)) :
    ∫ x in cube z l, vecDot (g x) (matVecMul (j x) (ξ + ∑ k ∈ J, F k x)) =
      (∫ x in cube z l, vecDot (g x) (matVecMul (j x) ξ)) +
        ∑ k ∈ J, ∫ x in cube z l, vecDot (g x) (matVecMul (j x) (F k x)) := by
  let T (x : Vec d) : Vec d →+ ℝ :=
    { toFun := fun v ↦ vecDot (g x) (matVecMul (j x) v)
      map_zero' := by simp [vecDot, matVecMul]
      map_add' := fun u v ↦ by
        change vecDot (g x) (matVecMul (j x) (u + v)) = _
        rw [show matVecMul (j x) (u + v) = matVecMul (j x) u + matVecMul (j x) v from
          Matrix.mulVec_add _ _ _, vecDot_add_right] }
  have hi {f : Vec d → Vec d} (hf : MemVectorL2 (cube z l) f) :
      IntegrableOn (fun x ↦ T x (f x)) (cube z l) :=
    integrableOn_vecDot_of_memVectorL2 hg (memLp_twoLevel_shell_mulVec j hf)
  change ∫ x in cube z l, T x (ξ + ∑ k ∈ J, F k x) =
    (∫ x in cube z l, T x ξ) + ∑ k ∈ J, ∫ x in cube z l, T x (F k x)
  simp_rw [map_add, map_sum]
  rw [integral_add (hi (memLp_two_const_cube z l ξ))
    (integrable_finsetSum J fun k hk ↦ hi (hF k hk)),
    integral_finsetSum J fun k hk ↦ hi (hF k hk)]

/-- The upper-shell matrix is the dipole expression for the fitted slope minus
the inner-cube average of the same response. -/
theorem upperShellTheta_entry_fit_sub_average [NeZero d] {b z : Vec d} {m l : ℤ}
    (hV : cube z l ⊆ cube b m) (I : Set (Vec d)) (hI : I ⊆ cube b m)
    (φ : Fin d → H10Function (cube b m))
    (hφ : ∀ r (v : H10Function (cube b m)),
      ∫ x in cube b m, vecDot ((φ r).toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) * vecDot (basisVec r) (x - z) * v x)
    {σ : ℝ} (hσ : 0 < σ) (j : ShellField d) (r s : Fin d) :
    let U := cube b m
    let V := cube z l
    let u := solutionZeroTrace U (cube_isDomain b m)
      (fun _ ↦ σ • (1 : Mat d)) (const_isUniformlyElliptic hσ U) 0
      ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m (basisVec s))).toLp _)
    let uV := ((Lp.memLp u.toL2).mono_measure (Measure.restrict_mono hV le_rfl)).toLp u.toL2
    (affineSlope V (cube_isDomain z l) uV -
      volumeAverageVec I (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u))) r =
      upperShellTheta σ (cube_isDomain b m) I (fun i ↦ (φ i).toH1Function.grad) j r s := by
  intro U V u uV
  let f := (memLp_twoLevel_shell_mulVec j (memLp_two_const_cube b m (basisVec s))).toLp _
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  have hU : IsOpenBoundedConvexDomain U := (isBox_cube b m).isDomain
  have hu : IsWeakSolution U a 0 f u := (eq_solution_iff _ _ _ _ _ _ _).1 rfl
  have h := vecDot_affineSlope_eq_dipole_forcing hU hV (basisVec r) (φ r) (hφ r) hσ hu
  simp only [vecDot_basisVec_left] at h
  have hf : (∫ x in U, vecDot ((φ r).toH1Function.grad x) (f x)) =
      twoLevelDipolePairing U (fun i ↦ (φ i).toH1Function.grad) j (fun l _ ↦ basisVec l) r s :=
    integral_congr_ae ((memLp_twoLevel_shell_mulVec j
      (memLp_two_const_cube b m (basisVec s))).coeFn_toLp.mono
      fun x hx ↦ congrArg (vecDot ((φ r).toH1Function.grad x)) hx)
  have hG := ae_restrict_of_ae_restrict_of_subset hI
    (twoLevel_shellResponse_gradient_ae hσ j (basisVec s))
  have he (A : Mat d) : matVecMul A (basisVec s) r = A r s :=
    congrFun (Matrix.mulVec_single_one A s) r
  have hI' : (∫ x in I, G x r) = σ⁻¹ * ∫ x in I, Fresh.oneShellMatrix (cube_isDomain b m) j x r s := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    change G x = σ⁻¹ • matVecMul (Fresh.oneShellMatrix (cube_isDomain b m) j x) (basisVec s) at hx
    rw [hx, Pi.smul_apply, smul_eq_mul, he]
  change affineSlope V (cube_isDomain z l) uV r -
    (volume I).toReal⁻¹ * (∫ x in I, G x r) = _
  rw [h, hf, hI']
  simp only [upperShellTheta, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, volumeAverageMat,
    volumeAverage]
  ring

/-- Almost-sure decomposition into the actual single-shell and cross-shell matrices. -/
theorem twoLinearSlope_ae_eq_shell_matrices (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ) (hc : c ≤ L)
    (i : pairIndex d n L' L m) :
    letI := neZero_of_model M
    let x := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let z := latticePt n i.1.2
    let U := cube x m
    let W := cube y L
    let V := cube z L'
    let I := cube y (L - 2)
    let D (r : Fin d) (p : Vec d) := 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot (basisVec r) (p - z)
    ∀ (φ : Fin d → H10Function U) (φ₁ : Fin d → H10Function W),
      (∀ r (v : H10Function U), ∫ p in U, vecDot ((φ r).toH1Function.grad p) (v.toH1Function.grad p) =
        ∫ p in V, D r p * v p) →
      (∀ r (v : H10Function W), ∫ p in W, vecDot ((φ₁ r).toH1Function.grad p) (v.toH1Function.grad p) =
        ∫ p in V, D r p * v p) →
      let g (r : Fin d) := (φ r).toH1Function.grad
      let g₁ (r : Fin d) := (φ₁ r).toH1Function.grad
      let Θ (k : ℤ) := if k ≤ L then lowerShellTheta (sigmaBar M c) U W g g₁
        else upperShellTheta (sigmaBar M L) (cube_isDomain x m) I g
      let B := crossShellSlope (sigmaBar M c) (sigmaBar M L) (cube_isDomain x m) W I g g₁
      ∀ᵐ ω ∂M.P.toMeasure, twoLinearSlope M hs c i ω =
        (∑ k ∈ Finset.Ioc c m, Θ k (ω k)) +
          ∑ k ∈ Finset.Ioc c L, ∑ k' ∈ Finset.Ioc L m, B (ω k) (ω k') := by
  intro x y z U W V I D φ φ₁ hφ hφ₁ g g₁ Θ B
  have := neZero_of_model M
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hWU : W ⊆ U :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hIU : I ⊆ U :=
    (subcube_subset_cube (x := 0) (k := L) (by omega) hs.2.2 (by simpa using i.2.1)).2.1
  let J := Finset.Ioc L m
  let K := Finset.Ioc c L
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic hσ U
  let ψ (s : Fin d) (j : ShellField d) := solutionZeroTrace U (cube_isDomain x m) a ha 0
    ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube x m (basisVec s))).toLp _)
  let G (s : Fin d) (j : ShellField d) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ψ s j))
  let R (j : ShellField d) (p : Vec d) := σ⁻¹ • Fresh.oneShellMatrix (cube_isDomain x m) j p
  have hG (s : Fin d) (j : ShellField d) :
      G s j =ᵐ[volume.restrict U] fun p r ↦ R j p r s :=
    (twoLevel_shellResponse_gradient_ae hσ j (basisVec s)).mono fun p hp ↦
      hp.trans ((Matrix.smul_mulVec _ _ _).symm.trans (Matrix.mulVec_single_one (R j p) s))
  have hT (s : Fin d) (j : ShellField d) :
      volumeAverageVec I (G s j) = fun r ↦ volumeAverageMat I (R j) r s :=
    funext fun r ↦ congrArg ((volume I).toReal⁻¹ * ·) (integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hIU (hG s j)).mono fun _ hp ↦ congrFun hp r))
  have he (r s : Fin d) : ∀ᵐ ω ∂M.P.toMeasure, twoLinearSlope M hs c i ω r s =
      (∑ k ∈ J, upperShellTheta σ (cube_isDomain x m) I g (ω k) r s) +
        (∑ k ∈ K, lowerShellTheta (sigmaBar M c) U W g g₁ (ω k) r s) +
          ∑ k ∈ K, ∑ k' ∈ J, B (ω k) (ω k') r s := by
    filter_upwards [vecDot_twoLinearSlope_ae_eq_shell_pairings M hs c hc i (basisVec s)
      (basisVec r) (φ r) (φ₁ r) (hφ r) (hφ₁ r),
      twoPsi_ae_eq_shell_sum M n L m hs.2.2 (basisVec s)] with ω hp hψ
    let u := twoPsi M n L m ω (basisVec s)
    let Gu := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
    have hGu : (Gu : Vec d → Vec d) =ᵐ[volume.restrict U] fun p ↦ ∑ k ∈ J, G s (ω k) p := by
      have h : Gu = ∑ k ∈ J, G s (ω k) := by
        simp only [Gu, show u = ∑ k ∈ J, ψ s (ω k) from hψ, G, map_sum]
      rw [h]
      exact Lp.coeFn_fun_finsetSum _ _
    have hξT : matVecMul (1 + blockFresh M hs i ω) (basisVec s) =
        basisVec s + ∑ k ∈ J, volumeAverageVec I (G s (ω k)) := by
      rw [add_matVecMul, show matVecMul (1 : Mat d) (basisVec s) = basisVec s from
        Matrix.one_mulVec _, matVecMul_blockFresh_eq_twoPsi_average]
      congr 1
      change twoPsi M n L m ω (basisVec s) = ∑ k ∈ J, ψ s (ω k) at hψ
      rw [hψ]
      exact map_sum (AddMonoidHom.mk' (fun w : ZeroTraceSobolev U ↦
        volumeAverageVec I (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)))
        (twoLevel_average_gradient_add hIU (cube_isDomain y (L - 2)).2.1.measure_lt_top.ne))
        (fun k ↦ ψ s (ω k)) J
    let P (j : ShellField d) (f : Vec d → Vec d) :=
      ∫ p in U, vecDot (g r p) (matVecMul (j p) (f p))
    let Q (j : ShellField d) (f : Vec d → Vec d) :=
      ∫ p in W, vecDot (g₁ r p) (matVecMul (j p) (f p))
    have hP (k : ℤ) : P (ω k) (fun p ↦ basisVec s + Gu p) =
        P (ω k) (fun _ ↦ basisVec s) + ∑ k' ∈ J, P (ω k) (G s (ω k')) :=
      (integral_congr_ae (hGu.mono fun p hp ↦ congrArg
        (fun v ↦ vecDot (g r p) (matVecMul (ω k p) (basisVec s + v))) hp)).trans
        (integral_shell_add_sum (ω k) _ (φ r).toH1Function.grad_memVectorL2 (basisVec s) J
          (fun k' ↦ G s (ω k')) (fun k' _ ↦ Lp.memLp (G s (ω k'))))
    have hQ (k : ℤ) : Q (ω k) (fun _ ↦ matVecMul (1 + blockFresh M hs i ω) (basisVec s)) =
        Q (ω k) (fun _ ↦ basisVec s) +
          ∑ k' ∈ J, Q (ω k) (fun _ ↦ volumeAverageVec I (G s (ω k'))) := by
      rw [hξT]
      exact integral_shell_add_sum (ω k) _ (φ₁ r).toH1Function.grad_memVectorL2 (basisVec s) J
        (fun k' _ ↦ volumeAverageVec I (G s (ω k')))
        (fun k' _ ↦ memLp_two_const_cube y L (volumeAverageVec I (G s (ω k'))))
    have hB (k k' : ℤ) : B (ω k) (ω k') r s = -(sigmaBar M c)⁻¹ *
        (P (ω k) (G s (ω k')) - Q (ω k) (fun _ ↦ volumeAverageVec I (G s (ω k')))) := by
      have h : P (ω k) (G s (ω k')) =
          twoLevelDipolePairing U g (ω k) (fun l p t ↦ R (ω k') p t l) r s :=
        integral_congr_ae ((hG s (ω k')).mono fun p hp ↦
          congrArg (fun v ↦ vecDot (g r p) (matVecMul (ω k p) v)) hp)
      rw [h, hT]
      rfl
    have hfit : (∑ k ∈ J, upperShellTheta σ (cube_isDomain x m) I g (ω k) r s) =
        _ := Finset.sum_congr rfl fun k _ ↦
      (upperShellTheta_entry_fit_sub_average (hVW.trans hWU) I hIU φ hφ hσ (ω k) r s).symm
    have hlo (k : ℤ) : lowerShellTheta (sigmaBar M c) U W g g₁ (ω k) r s = -(sigmaBar M c)⁻¹ *
        (P (ω k) (fun _ ↦ basisVec s) - Q (ω k) (fun _ ↦ basisVec s)) := rfl
    rw [vecDot_basisVec_left, vecDot_basisVec_left, Finset.sum_apply] at hp
    rw [show matVecMul (twoLinearSlope M hs c i ω) (basisVec s) r = twoLinearSlope M hs c i ω r s
      from congrFun (Matrix.mulVec_single_one _ s) r] at hp
    change twoLinearSlope M hs c i ω r s = _ - (sigmaBar M c)⁻¹ *
      ((∑ k ∈ K, P (ω k) (fun p ↦ basisVec s + Gu p)) -
        ∑ k ∈ K, Q (ω k) (fun _ ↦ matVecMul (1 + blockFresh M hs i ω) (basisVec s))) at hp
    rw [hp, hfit]
    simp only [hP, hQ, hB, hlo, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  filter_upwards [ae_all_iff.2 fun r ↦ ae_all_iff.2 fun s ↦ he r s] with ω hω
  have hsplit : Finset.Ioc c m = K ∪ J := (Finset.Ioc_union_Ioc_eq_Ioc hc hs.2.2).symm
  have hlo : (∑ k ∈ K, Θ k (ω k)) = ∑ k ∈ K, lowerShellTheta (sigmaBar M c) U W g g₁ (ω k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp only [Θ, ite_eq_left (Finset.mem_Ioc.1 hk).2]
  have hhi : (∑ k ∈ J, Θ k (ω k)) = ∑ k ∈ J, upperShellTheta σ (cube_isDomain x m) I g (ω k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [Θ, ite_eq_right (not_le_of_gt (Finset.mem_Ioc.1 hk).1), σ]
  rw [hsplit, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), hlo, hhi,
    add_comm (∑ k ∈ K, lowerShellTheta (sigmaBar M c) U W g g₁ (ω k))]
  ext r s
  simpa only [Matrix.add_apply, Matrix.sum_apply] using hω r s

end AnomalousScaling.TwoLevel
