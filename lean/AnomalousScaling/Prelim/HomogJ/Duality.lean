module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import Homogenization.Book.Ch03.ABK26.FluxComparisonDefinitions
import Homogenization.Book.Ch03.ABK26.NegativeBesov

/-!
# The duality of ABK26 (C.12) on rotated cubes

AZ cites ABK26 (C.12) at `sections/05-preliminaries.tex:435` (with (C.3)),
`12-local-stability.tex:164`, `13-first-order.tex:142` and `13:154`: a pairing is at most a
positive fractional norm of one field times the negative Besov seminorm of the other. As AZ has no
positive Besov seminorm among its objects, the positive side is the full fractional norm
`‖G‖_{W̲^{s,2}(Q)} = 3^{-sl}‖G‖_{L̲²(Q)} + 𝔥_s(G;Q)`, which contains (C.3) and the term of the
mean.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch03
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The smooth dual norm of `W̲^{s,2}(□_l)` is controlled by AZ's `[F]_{B^{-s}_{2,2}(□_l)}`. -/
theorem homogJ_dualENorm_le_besovNegSeminorm {l : ℤ} (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d l) FiniteLpExponent.two) :
    cubeEuclideanNegativeWspSmoothDualENorm (originCube d l) s FiniteLpExponent.two F ≤
      cubeEuclideanNegativeWspSmoothDualBesovConstant d *
        besovNegSeminorm s.1 1 0 l F.toField := by
  refine (cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
    d _ s _ F).trans (mul_le_mul_right ?_ _)
  have hp : (FiniteLpExponent.two.exponent).toReal = 2 := ENNReal.toReal_ofNat 2
  have hsq : (besovNegSeminorm s.1 1 0 l F.toField ^ 2) ^ (2 : ℝ)⁻¹ =
      besovNegSeminorm s.1 1 0 l F.toField := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ABK26.cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy, hp, ← hsq,
    besovNegSeminorm_sq_eq_tsum_depthAverage]
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j ↦ ?_) (by norm_num)
  have hk : l - (j : ℤ) ≤ l := by lia
  have hdesc : descendantsAtScale (originCube d l) (l - j) =
      descendantsAtDepth (originCube d l) j := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) (by exact hk)]
    exact congrArg _ (show (l - (l - j)).toNat = j by lia)
  have hcard : (0 : ℝ) < (descendantsAtDepth (originCube d l) j).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
  have hnorm : ∀ v : Vec d, ‖v‖ ^ 2 ≤ vecNormSq v := fun v ↦ by
    have h : ‖v‖ ≤ Real.sqrt (vecNormSq v) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun i ↦ v i * v i) (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (vecNormSq_nonneg _))
  unfold ABK26.cubeEuclideanNegativeBesovDepthEnergy cubeBesovNegativeVectorDepthAverage
    descendantsAverage
  rw [hp, show (originCube d l).scale = l from rfl,
    Finset.sum_attach (descendantsAtScale (originCube d l) (l - j)) fun P ↦
      ENNReal.ofReal ‖cubeAverageVec P F.toField‖ ^ (2 : ℝ), hdesc,
    Real.rpow_eq_pow, show s.1 * 2 * ((l - j : ℤ) : ℝ) = 2 * s.1 * ((l - j : ℤ) : ℝ) by ring,
    mul_assoc, ENNReal.ofReal_mul (inv_nonneg.2 hcard.le), ENNReal.ofReal_inv_of_pos hcard,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ vecNormSq_nonneg _]
  refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun P _ ↦ ?_) _) _
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hnorm _)

/-- **ABK26 (C.12) on rotated cubes** (`p = q = 2`): `|⨍_Q F·G| ≤ C ‖G‖_{W̲^{s,2}(Q)}
[F]_{B^{-s}_{2,2}(Q)}`. -/
theorem exists_abs_average_dot_le_besovNegSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s < 1 → ∀ F G : Vec d → Vec d,
        MemVectorL2 (rotCube R x l) F → MemVectorL2 (rotCube R x l) G →
        fracSeminorm s (rotCube R x l) G ≠ ∞ →
        ENNReal.ofReal |volumeAverage (rotCube R x l) fun y ↦ vecDot (F y) (G y)| ≤
          ENNReal.ofReal (C * fracFullNorm s l (rotCube R x l) G) *
            besovNegSeminorm s R x l F := by
  set Cd := cubeEuclideanNegativeWspSmoothDualBesovConstant d with hCd
  have hCdt : Cd ≠ ∞ := (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne
  refine ⟨Cd.toReal + 1, by positivity, fun R hR x l s hs hs1 F G hF hG hfin ↦ ?_⟩
  set F' := rigidPullVec R x F with hF'
  set G' := rigidPullVec R x G with hG'
  have hF'L := memVectorL2_rigidPullVec hR hF
  have hG'L := memVectorL2_rigidPullVec hR hG
  let S : FractionalOrder := ⟨s, hs, hs1⟩
  let Ff : CubeEuclideanLpField (originCube d l) FiniteLpExponent.two :=
    { toField := F'
      euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hF'L }
  have hsemi : fracSeminorm s (openCubeSet (originCube d l)) G' =
      fracSeminorm s (rotCube R x l) G := by
    have h := fracSeminorm_rigidPullVec hR s x 0 l G
    rwa [add_zero, cube_zero_eq] at h
  have hfull : fracFullNorm s l (openCubeSet (originCube d l)) G' =
      fracFullNorm s l (rotCube R x l) G := by
    have h := fracFullNorm_rigidPullVec hR s x 0 l G
    rwa [add_zero, cube_zero_eq] at h
  have havg : volumeAverage (openCubeSet (originCube d l)) (fun y ↦ vecDot (F' y) (G' y)) =
      volumeAverage (rotCube R x l) fun y ↦ vecDot (F y) (G y) := by
    have h := volumeAverage_dot_rigidPullVec hR x 0 l F G
    rwa [add_zero, cube_zero_eq] at h
  have hpair := ofReal_abs_average_le_dualENorm (Q := originCube d l) S Ff (g := G') hG'L
    (by change fracSeminorm s _ G' ≠ ∞; rwa [hsemi])
  change ENNReal.ofReal |volumeAverage (openCubeSet (originCube d l))
      fun y ↦ vecDot (F' y) (G' y)| ≤
    _ * ENNReal.ofReal (fracFullNorm s l (openCubeSet (originCube d l)) G') at hpair
  rw [havg, hfull] at hpair
  have hdual := homogJ_dualENorm_le_besovNegSeminorm S Ff
  change _ ≤ Cd * besovNegSeminorm s 1 0 l F' at hdual
  rw [hF', besovNegSeminorm_rigidPullVec hR s x l hF] at hdual
  have hC : Cd ≤ ENNReal.ofReal (Cd.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hCdt]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hpair.trans ((mul_le_mul_left (hdual.trans (mul_le_mul_left hC _)) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), mul_right_comm]

end AnomalousScaling
