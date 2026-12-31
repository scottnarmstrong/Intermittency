module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.HomogJ.Duality
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Homogenization.Book.Ch03.ABK26.FluxComparisonBridges
import Homogenization.Book.Ch03.ABK26.FluxComparisonDefinitions
import Homogenization.Deterministic.HomogenizationBlackBoxes.DualityPositiveBridge
import Homogenization.Sobolev.Fractional.CenteredCubeFractionalCZFullNorm
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualFieldPairing

/-!
# The constant-coefficient problem forced by a rough field

`(e.fo.constant)`, `sections/13-first-order.tex:137-142`: if `Z ∈ H¹₀(U)` solves
`-σΔZ = ∇·b`, then `3^{-t}‖Z‖_{L̲²(U)} ≤ C σ^{-1} 3^{-t/4}[b - (b)_U]_{B^{-1/4}_{2,2}(U)}`.
The source tests with the solution of `-Δw = φ` and uses the `H²` estimate. Here the dual norm of
`∇Z` is bounded by that of `b` through the fractional Calderón–Zygmund estimate for the adjoint
problem, and ABK26 (C.7) gives the `L²` bound.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- For `-σΔZ = ∇·b` in `□_l` with `Z ∈ H¹₀`, the smooth dual norm of `∇Z` is at most `C σ^{-1}`
times that of `b`. -/
private theorem homogJ_exists_dualENorm_grad_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (l : ℤ) (σ : ℝ), 0 < σ → ∀ (s : FractionalOrder)
      (Z : H10Function (openCubeSet (originCube d l)))
      (F b : CubeEuclideanLpField (originCube d l) FiniteLpExponent.two),
      F.toField = Z.toH1Function.grad →
      (∀ φ : H10Function (openCubeSet (originCube d l)),
        σ * ∫ y in openCubeSet (originCube d l),
            vecDot (Z.toH1Function.grad y) (φ.toH1Function.grad y) =
          -∫ y in openCubeSet (originCube d l), vecDot (b.toField y) (φ.toH1Function.grad y)) →
      cubeEuclideanNegativeWspSmoothDualENorm (originCube d l) s FiniteLpExponent.two F ≤
        C * ENNReal.ofReal σ⁻¹ *
          cubeEuclideanNegativeWspSmoothDualENorm (originCube d l) s FiniteLpExponent.two b := by
  set q := FiniteLpExponent.two.conjugate with hq
  obtain ⟨C, hCtop, hC⟩ := centeredCubeH10ScalarDivergence_fractional_cz_full d q
  obtain ⟨C', _, hC'⟩ := centeredCubeH10ScalarDivergence_fractional_cz d q
  refine ⟨C, hCtop, fun l σ hσ s Z F b hF hZ ↦ ?_⟩
  refine iSup_le fun u ↦ ?_
  obtain ⟨h, hh⟩ := u
  have hmem2 : MemLp h.toField 2 (normalizedCubeMeasure (originCube d l)) :=
    MemLp.of_eval fun i ↦ by
      simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using h.euclideanMemLp_two.eval_piLp i
  -- the adjoint problem
  obtain ⟨z, hz⟩ := exists_cubeDirichletDivergenceProblem_of_memLp_normalizedCubeMeasure hmem2
  let hLp : CubeEuclideanL2LpField (originCube d l) q :=
    { toField := h.toField
      euclideanMemLp := h.toCubeEuclideanWspField.euclideanMemLp
      euclideanMemL2 := h.euclideanMemLp_two }
  let hW : CubeEuclideanWspL2Field (originCube d l) s q :=
    { toField := h.toField
      euclideanMemLp := h.toCubeEuclideanWspField.euclideanMemLp
      euclideanMemWsp := h.toCubeEuclideanWspField.euclideanMemWsp
      euclideanMemL2 := h.euclideanMemLp_two }
  have hsol : IsCenteredCubeH10ScalarDivergenceSolution l 1 z hW.toLpTwo :=
    ABK26.CubeEuclideanL2LpField.to_centeredCubeH10ScalarDivergenceSolution l hLp z hz
  have hfull := hC l 1 s hW z one_pos hsol
  rw [ENNReal.ofReal_one, inv_one, mul_one] at hfull
  obtain ⟨gradW, hgradW, _⟩ := hC' l 1 s hW z one_pos hsol
  let G : CubeEuclideanWspL2Field (originCube d l) s q :=
    { toField := z.toH1Function.grad
      euclideanMemLp := hgradW ▸ gradW.euclideanMemLp
      euclideanMemWsp := hgradW ▸ gradW.euclideanMemWsp
      euclideanMemL2 := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux
        z.toH1Function.grad_memVectorL2 }
  have hG : cubeEuclideanWspFullENorm (originCube d l) s q G.toField ≤ C :=
    hfull.trans ((mul_le_mul_right hh C).trans_eq (mul_one C))
  -- testing the two equations with each other's solutions
  have hpair : cubeEuclideanNormalizedSmoothPairing F h =
      σ⁻¹ * cubeEuclideanNormalizedFieldPairing b G := by
    rw [cubeEuclideanNormalizedSmoothPairing, cubeEuclideanNormalizedFieldPairing,
      integral_normalizedCubeMeasure_eq_volumeAverage,
      integral_normalizedCubeMeasure_eq_volumeAverage, hF]
    unfold volumeAverage
    rw [mul_left_comm]
    refine congrArg _ ?_
    have h1 := hz Z
    have h2 := hZ z
    have hcomm : ∀ f g : Vec d → Vec d,
        ∫ y in openCubeSet (originCube d l), vecDot (f y) (g y) =
          ∫ y in openCubeSet (originCube d l), vecDot (g y) (f y) := fun f g ↦
      integral_congr_ae (.of_forall fun y ↦ vecDot_comm _ _)
    rw [hcomm Z.toH1Function.grad, h1] at h2
    rw [hcomm Z.toH1Function.grad h.toField, eq_inv_mul_iff_mul_eq₀ hσ.ne']
    change _ = ∫ y in openCubeSet (originCube d l), vecDot (b.toField y) (z.toH1Function.grad y)
    linarith only [h2]
  have hbG := ennreal_ofReal_abs_cubeEuclideanNormalizedFieldPairing_le
    (p := FiniteLpExponent.two) b G
  rw [hpair, abs_mul, abs_of_pos (inv_pos.2 hσ), ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  refine (mul_le_mul_right (hbG.trans (mul_le_mul_right hG _)) _).trans_eq ?_
  ring

/-- **`(e.fo.constant)`** (`13:140`) on a rotated cube `U = R(x + □_l)`, at every index
`s ≤ 1/2`: if `Z ∈ H¹₀(U)` solves `-σΔZ = ∇·b`, then
`3^{-l}‖Z‖_{L̲²(U)} ≤ C σ^{-1} 3^{-sl}[b - (b)_U]_{B^{-s}_{2,2}(U)}`. -/
theorem exists_l2_le_besovNegSeminorm_forcing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s ≤ 1 / 2 → ∀ σ : ℝ, 0 < σ →
      ∀ b : Vec d → Vec d, MemVectorL2 (rotCube R x l) b →
      ∀ Z : H10Function (rotCube R x l),
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (rotCube R x l) Z.toH1Function b →
        ENNReal.ofReal ((3 : ℝ) ^ (-l) *
            normalizedL2On (rotCube R x l) Z.toH1Function.toFun) ≤
          ENNReal.ofReal (C * σ⁻¹ * (3 : ℝ) ^ (-(s * l))) *
            besovNegSeminorm s R x l (fun y ↦ b y - volumeAverageVec (rotCube R x l) b) := by
  obtain ⟨Ccz, hCcz, Hcz⟩ := homogJ_exists_dualENorm_grad_le d
  obtain ⟨C7, hC7, H7⟩ := exists_l2_le_dualPairing_rotCube d
  set K : ℝ≥0∞ := Ccz * cubeEuclideanNegativeWspSmoothDualBesovConstant d with hK
  have hKt : K ≠ ∞ :=
    ENNReal.mul_ne_top hCcz.ne (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne
  refine ⟨C7 * (K.toReal + 1), by positivity,
    fun R hR x l s hs hs2 σ hσ b hb Z hZ ↦ ?_⟩
  set m := volumeAverageVec (rotCube R x l) b with hm
  set b0 : Vec d → Vec d := fun y ↦ b y - m with hb0
  set N := besovNegSeminorm s R x l b0 with hN
  have hC0 : 0 < C7 * (K.toReal + 1) * σ⁻¹ * (3 : ℝ) ^ (-(s * l)) :=
    mul_pos (mul_pos (by positivity) (inv_pos.2 hσ)) (Real.rpow_pos_of_pos three_pos _)
  rcases eq_or_ne N ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']
    exact le_top
  set Q := originCube d l with hQ
  have : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volume.restrict (rotCube R x l)) :=
    (measurePreserving_rigid hR x l).map_eq ▸
      Measure.isFiniteMeasure_map (volume.restrict (openCubeSet Q)) _
  have hb0L : MemVectorL2 (rotCube R x l) b0 := hb.sub (memLp_const m)
  set b' := rigidPullVec R x b0 with hb'
  have hb'L := memVectorL2_rigidPullVec hR hb0L
  set Z' := H10Function.rigidPull hR x l Z with hZ'
  have hZgrad : Z'.toH1Function.grad = rigidPullVec R x Z.toH1Function.grad :=
    funext fun y ↦ by
      rw [hZ', H10Function.rigidPull_toH1Function, H1Function.rigidPull_grad]
  -- the pulled-back equation, with the constant `(b)_U` removed from the forcing
  have heq : ∀ φ : H10Function (openCubeSet Q),
      σ * ∫ y in openCubeSet Q, vecDot (Z'.toH1Function.grad y) (φ.toH1Function.grad y) =
        -∫ y in openCubeSet Q, vecDot (b' y) (φ.toH1Function.grad y) := by
    intro φ
    have h := isDivFormWeakSolutionOn_rigidPull hR hZ φ
    have hconst : rigidPull R x (fun _ ↦ σ • (1 : Mat d)) = fun _ ↦ σ • (1 : Mat d) := by
      funext y
      change matTranspose R * (σ • (1 : Mat d)) * R = σ • (1 : Mat d)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthogonal_transpose_mul hR]
    have hmat : ∀ v : Vec d, matVecMul (σ • (1 : Mat d)) v = σ • v := fun v ↦
      matVecMul_scalarMatrix σ v
    have hgrad : (H1Function.rigidPull hR x l Z.toH1Function).grad = Z'.toH1Function.grad := by
      rw [hZ', H10Function.rigidPull_toH1Function]
    simp only [hconst, hmat, vecDot_smul_left, hgrad] at h
    rw [integral_const_mul] at h
    rw [h]
    congr 1
    set c := matVecMul (matTranspose R) m with hc
    have hsplit : ∀ y, vecDot (b' y) (φ.toH1Function.grad y) =
        vecDot (rigidPullVec R x b y) (φ.toH1Function.grad y) -
          vecDot c (φ.toH1Function.grad y) := fun y ↦ by
      have hy : b' y = rigidPullVec R x b y - c :=
        Matrix.mulVec_sub (matTranspose R) _ _
      rw [hy]
      exact sub_dotProduct _ _ _
    have hc0 : ∫ y in openCubeSet Q, vecDot c (φ.toH1Function.grad y) = 0 := by
      unfold vecDot
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [integral_const_mul,
          Algsuperdiff.Section4.Provider.ExcessDecay.integral_grad_coord_h10_eq_zero φ i,
          mul_zero]
      · exact fun i _ ↦
          ((φ.toH1Function.grad_memL2 i).integrable one_le_two).const_mul (c i)
    simp only [hsplit]
    rw [integral_sub (integrableOn_vecDot_of_memVectorL2 (memVectorL2_rigidPullVec hR hb)
        φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 (memLp_const c) φ.toH1Function.grad_memVectorL2),
      hc0, sub_zero]
  -- the dual norm of `∇Z`
  let S : FractionalOrder := ⟨s, hs, by linarith⟩
  let F : CubeEuclideanLpField Q FiniteLpExponent.two :=
    { toField := Z'.toH1Function.grad
      euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux
        Z'.toH1Function.grad_memVectorL2 }
  let bf : CubeEuclideanLpField Q FiniteLpExponent.two :=
    { toField := b'
      euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hb'L }
  set D := cubeEuclideanNegativeWspSmoothDualENorm Q S FiniteLpExponent.two F with hD
  have hDle : D ≤ ENNReal.ofReal ((K.toReal + 1) * σ⁻¹ * N.toReal) := by
    have h1 := Hcz l σ hσ S Z' F bf rfl heq
    have h2 := homogJ_dualENorm_le_besovNegSeminorm S bf
    change _ ≤ _ * besovNegSeminorm s 1 0 l b' at h2
    rw [hb', besovNegSeminorm_rigidPullVec hR s x l hb0L] at h2
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    have hKle : K ≤ ENNReal.ofReal (K.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hKt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal htop, ← hN]
    refine le_of_eq_of_le ?_ (mul_le_mul_left (mul_le_mul_left hKle _) _)
    rw [hK]
    ring
  have hB0 : 0 ≤ (K.toReal + 1) * σ⁻¹ * N.toReal :=
    mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hσ.le)) ENNReal.toReal_nonneg
  have h7 := H7 R hR x l s hs hs2 Z _ hB0 fun ψ hψ hψfin ↦ by
    set ψ' := rigidPullVec R x ψ with hψ'
    have hsemi : fracSeminorm s (openCubeSet Q) ψ' = fracSeminorm s (rotCube R x l) ψ := by
      have h := fracSeminorm_rigidPullVec hR s x 0 l ψ
      rwa [add_zero, cube_zero_eq] at h
    have hfull : fracFullNorm s l (openCubeSet Q) ψ' =
        fracFullNorm s l (rotCube R x l) ψ := by
      have h := fracFullNorm_rigidPullVec hR s x 0 l ψ
      rwa [add_zero, cube_zero_eq] at h
    have havg : volumeAverage (openCubeSet Q)
          (fun y ↦ vecDot (Z'.toH1Function.grad y) (ψ' y)) =
        volumeAverage (rotCube R x l) fun y ↦ vecDot (Z.toH1Function.grad y) (ψ y) := by
      have h := volumeAverage_dot_rigidPullVec hR x 0 l Z.toH1Function.grad ψ
      rw [add_zero, cube_zero_eq, ← hZgrad] at h
      exact h
    have hpair := ofReal_abs_average_le_dualENorm (Q := Q) S F (g := ψ')
      (memVectorL2_rigidPullVec hR hψ) (by
        change fracSeminorm s _ ψ' ≠ ∞
        rwa [hsemi])
    change ENNReal.ofReal |volumeAverage (openCubeSet Q)
        fun y ↦ vecDot (Z'.toH1Function.grad y) (ψ' y)| ≤
      D * ENNReal.ofReal (fracFullNorm s l (openCubeSet Q) ψ') at hpair
    rw [havg, hfull] at hpair
    have h := hpair.trans (mul_le_mul_left hDle _)
    rwa [← ENNReal.ofReal_mul hB0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 (fracFullNorm_nonneg _ _ _ _))] at h
  refine (ENNReal.ofReal_le_ofReal h7).trans_eq ?_
  conv_rhs => rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hC0.le]
  congr 1
  ring

end AnomalousScaling
