module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Prelim.HomogDet.Transport
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.FluxBesov
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingP2
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingSeminormScaling
import Homogenization.Book.Ch03.ABK26.FluxComparisonCZ
import Homogenization.Book.Ch03.Theorems.Duality
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Deterministic.WeakNormInterfaces.AECongruence
import Homogenization.Multiscale.NormalizedDomainCube
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound

/-!
# Comparison with `-σΔ` on one cube

AZ Lemma `l.pre.compare`(a), second display (`05:393–398`). The negative norm of
`∇(u - u₀)` comes from CoarseGraining's duality estimate from the flux defect, applied on the
cube itself; the flux defect is bounded in `Compare.FluxBesov`. The `L²` bound of `u - u₀`
is then ABK26 (C.7).
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The `B^{-s}_{2,2}` seminorm of the Sobolev library is at most `3^{sm}` times any bound for
the partial sums of the triadic seminorm. -/
private theorem compare_besovESeminorm_two_le {Q : TriadicCube d} (s : FractionalOrder)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) {B : ℝ}
    (hB : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q s.1 N F.toField ≤ B) :
    ABK26.cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s.1 * Q.scale) * B) := by
  set D : ℕ → ℝ := fun j ↦ cubeBesovNegativeVectorDepthSeminorm Q s.1 F.toField j with hD
  have hav : ∀ j, 0 ≤ cubeBesovNegativeVectorDepthAverage Q F.toField j := fun j ↦
    descendantsAverage_nonneg _ _ _ fun P _ ↦ vecNormSq_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  have h3 : 0 ≤ (3 : ℝ) ^ (s.1 * Q.scale) := Real.rpow_nonneg three_pos.le _
  have hp : (FiniteLpExponent.two.exponent).toReal = 2 := by
    change (2 : ℝ≥0∞).toReal = 2
    exact ENNReal.toReal_ofNat 2
  rw [ABK26.cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy, hp]
  have hsum : ∑' j, ABK26.cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F j ≤
      ENNReal.ofReal (((3 : ℝ) ^ (s.1 * Q.scale) * B) ^ 2) := by
    have hterm : ∀ j, ABK26.cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F j ≤
        ENNReal.ofReal (((3 : ℝ) ^ (s.1 * Q.scale) * D j) ^ 2) := by
      intro j
      have hk : Q.scale - (j : ℤ) ≤ Q.scale := by lia
      have hdesc : descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q hk]
        congr 1
        lia
      have hcard : (0 : ℝ) < (descendantsAtDepth Q j).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
      have hweight : Real.rpow 3 (s.1 * 2 * (((Q.scale - (j : ℤ) : ℤ)) : ℝ)) =
          ((3 : ℝ) ^ (s.1 * Q.scale) * (3 : ℝ) ^ (-s.1 * (j : ℝ))) ^ 2 := by
        rw [Real.rpow_eq_pow, ← Real.rpow_add three_pos, ← Real.rpow_mul_natCast three_pos.le]
        congr 1
        push_cast
        ring
      have hnorm : ∀ P : TriadicCube d, ‖cubeAverageVec P F.toField‖ ^ 2 ≤
          vecNormSq (cubeAverageVec P F.toField) := fun P ↦ by
        have h : ‖cubeAverageVec P F.toField‖ ≤ Ch02.vecNorm (cubeAverageVec P F.toField) := by
          refine (pi_norm_le_iff_of_nonneg (Ch02.vecNorm_nonneg _)).2 fun i ↦ ?_
          rw [Real.norm_eq_abs]
          refine abs_le_of_sq_le_sq ?_ (Ch02.vecNorm_nonneg _)
          rw [Ch02.vecNorm_sq_eq_vecNormSq, sq]
          exact Finset.single_le_sum (f := fun i ↦
            cubeAverageVec P F.toField i * cubeAverageVec P F.toField i)
            (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
        rw [← Ch02.vecNorm_sq_eq_vecNormSq]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      have hsumle : (descendantsAtScale Q (Q.scale - (j : ℤ))).attach.sum (fun P ↦
            ENNReal.ofReal ‖cubeAverageVec P.1 F.toField‖ ^
              (FiniteLpExponent.two.exponent).toReal) ≤
          ENNReal.ofReal (∑ P ∈ descendantsAtDepth Q j,
            vecNormSq (cubeAverageVec P F.toField)) := by
        rw [Finset.sum_attach (descendantsAtScale Q (Q.scale - (j : ℤ))) fun P ↦
          ENNReal.ofReal ‖cubeAverageVec P F.toField‖ ^
            (FiniteLpExponent.two.exponent).toReal, hdesc,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ vecNormSq_nonneg _]
        refine Finset.sum_le_sum fun P _ ↦ ?_
        rw [hp, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hnorm P)
      unfold ABK26.cubeEuclideanNegativeBesovDepthEnergy
      refine (mul_le_mul_right hsumle _).trans_eq ?_
      have hDsq : D j ^ 2 = ((3 : ℝ) ^ (-s.1 * (j : ℝ))) ^ 2 *
          (((descendantsAtDepth Q j).card : ℝ)⁻¹ *
            ∑ P ∈ descendantsAtDepth Q j, vecNormSq (cubeAverageVec P F.toField)) := by
        change ((3 : ℝ) ^ (-s.1 * (j : ℝ)) *
          Real.sqrt (cubeBesovNegativeVectorDepthAverage Q F.toField j)) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (hav j)]
        rfl
      rw [hp, hweight, hdesc, ← ENNReal.ofReal_natCast (descendantsAtDepth Q j).card,
        ← ENNReal.ofReal_inv_of_pos hcard, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hcard.le)), mul_pow _ (D j),
        hDsq]
      congr 1
      ring
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ)
      fun j _ _ ↦ sq_nonneg (D j)) ?_
    exact (Real.sqrt_le_left hB0).1 (hB N)
  refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two,
    ← Real.rpow_mul (mul_nonneg h3 hB0)]
  norm_num

/-- AZ Lemma `l.pre.compare`(a), second display: on `V = R(y+□_n)`, if `-∇·a∇u = ∇·g`,
`-σΔu₀ = ∇·g` and `u - u₀ ∈ H¹₀(V)`, then `3^{-n}‖u - u₀‖` and
`3^{-n/4}‖∇(u - u₀)‖_{H^{-1/4}}` are at most
`C ℰ_{1/16} σ^{-1/2}√ν‖∇u‖ + C ℰ_{s/8}(1+ℰ_{s/8}) σ⁻¹ 3^{sn} 𝔥_s(g)`. The negative norm is
stated as a pairing with every test field in `W̲^{1/4,2}(V)`. -/
theorem exists_compare_laplacian (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (y : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R y n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ x ∂volume.restrict (rotCube R y n),
        symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R y n) g →
        fracSeminorm s (rotCube R y n) g ≠ ∞ →
      ∀ u u₀ : H1Function (rotCube R y n),
        IsDivFormWeakSolutionOn a (rotCube R y n) u g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (rotCube R y n) u₀ g →
        (∃ w : H10Function (rotCube R y n), w.toH1Function.toFun
          =ᵐ[volume.restrict (rotCube R y n)] fun x ↦ u.toFun x - u₀.toFun x) →
      ∀ B : ℝ, B = C * (homogErrorS (1 / 16) R y n a σ * (Real.sqrt σ)⁻¹ *
            (Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R y n)
              fun x ↦ vecNormSq (u.grad x))) +
          homogErrorS (s / 8) R y n a σ * (1 + homogErrorS (s / 8) R y n a σ) * σ⁻¹ *
            ((3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R y n) g).toReal)) →
        (3 : ℝ) ^ (-n) * normalizedL2On (rotCube R y n) (fun x ↦ u.toFun x - u₀.toFun x) ≤ B ∧
        ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R y n) ψ →
          fracSeminorm (1 / 4) (rotCube R y n) ψ ≠ ∞ →
          |volumeAverage (rotCube R y n) (fun x ↦ vecDot (u.grad x - u₀.grad x) (ψ x))| ≤
            B * (3 : ℝ) ^ ((n : ℝ) / 4) * fracFullNorm (1 / 4) n (rotCube R y n) ψ := by
  obtain ⟨CF, hCF, HF⟩ := exists_compare_fluxBesov_le d hd hs hs8
  obtain ⟨Cdu, hCdu, Hdu⟩ := (fluxDefectDualityTheory d).exists_constant
  set K : ℝ := Cdu * (1 / 4 : ℝ)⁻¹ * ((3 / 32 : ℝ)⁻¹) ^ (2 : ℕ) * ((1 / 2 : ℝ) - 3 / 32)⁻¹ with hK
  have hK0 : 0 < K := by
    rw [hK]
    have : (0 : ℝ) < (1 / 2 : ℝ) - 3 / 32 := by norm_num
    positivity
  obtain ⟨CL, hCL, HL⟩ := exists_l2_le_dualPairing_rotCube d
  set Cd := (cubeEuclideanNegativeWspSmoothDualBesovConstant d).toReal with hCd
  have hCd0 : 0 ≤ Cd := ENNReal.toReal_nonneg
  have hC0 : 0 < (CL + 1) * Cd + 1 := by positivity
  refine ⟨((CL + 1) * Cd + 1) * K * CF, mul_pos (mul_pos hC0 hK0) hCF,
    fun R hR y n a ha ν hν has σ hσ g hg hfin u u₀ hu hu₀ hdiff Bd hBd ↦ ?_⟩
  set Q := originCube d n with hQ
  -- pull back to the centred cube
  have hpre : openCubeSet Q = (fun x ↦ matVecMul R (x + y)) ⁻¹' rotCube R y n := by
    have h := preimage_rigid_rotCube hR y 0 n
    rw [add_zero, cube_zero_eq] at h
    exact h.symm
  have hmp := measurePreserving_cubeMotion hR y hpre
  have ha' : IsUniformlyElliptic (openCubeSet Q) (rigidPull R y a) := ha.rigidPull hR hpre
  have has' : ∀ᵐ x ∂volume.restrict (openCubeSet Q),
      symmPart (rigidPull R y a x) = ν • (1 : Mat d) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae has] with x hx
    have h : symmPart (rigidPull R y a x) =
        matTranspose R * symmPart (a (matVecMul R (x + y))) * R := by
      have ht : matTranspose (rigidPull R y a x) =
          matTranspose R * matTranspose (a (matVecMul R (x + y))) * R := by
        change Matrix.transpose (Matrix.transpose R * a (matVecMul R (x + y)) * R) =
          Matrix.transpose R * Matrix.transpose (a (matVecMul R (x + y))) * R
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [symmPart_eq_smul_add_transpose, symmPart_eq_smul_add_transpose, ht, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      rfl
    rw [h, hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthogonal_transpose_mul hR]
  set u' : H1Function (openCubeSet Q) := H1Function.rigidPull hR y n u with hu'
  set v' : H1Function (openCubeSet Q) := H1Function.rigidPull hR y n u₀ with hv'
  have hugrad : u'.grad = rigidPullVec R y u.grad :=
    funext fun x ↦ H1Function.rigidPull_grad hR y n u x
  have hvgrad : v'.grad = rigidPullVec R y u₀.grad :=
    funext fun x ↦ H1Function.rigidPull_grad hR y n u₀ x
  set g' := rigidPullVec R y g with hg'
  have hpullL2 : ∀ φ : Vec d → Vec d, MemVectorL2 (rotCube R y n) φ →
      MemVectorL2 (openCubeSet Q) (rigidPullVec R y φ) := fun φ hφ ↦
    (Matrix.mulVecLin (matTranspose R)).toContinuousLinearMap.comp_memLp'
      (MemLp.comp_measurePreserving hφ hmp)
  have hsemi : ∀ (t : ℝ) (φ : Vec d → Vec d), fracSeminorm t (openCubeSet Q) (rigidPullVec R y φ) =
      fracSeminorm t (rotCube R y n) φ := fun t φ ↦ by
    have h := fracSeminorm_rigidPullVec hR t y 0 n φ
    rwa [add_zero, cube_zero_eq] at h
  have hsol : IsDivFormWeakSolutionOn (rigidPull R y a) (openCubeSet Q) u' g' :=
    isDivFormWeakSolutionOn_rigidPull hR hu
  have hconst : rigidPull R y (fun _ ↦ σ • (1 : Mat d)) = fun _ ↦ σ • (1 : Mat d) := by
    funext x
    change matTranspose R * (σ • (1 : Mat d)) * R = σ • (1 : Mat d)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthogonal_transpose_mul hR]
  have hsol₀ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (openCubeSet Q) v' g' := by
    have h := isDivFormWeakSolutionOn_rigidPull hR hu₀
    rwa [hconst] at h
  have herr : ∀ t : ℝ, homogErrorS t 1 0 n (rigidPull R y a) σ = homogErrorS t R y n a σ := by
    intro t
    have h1 : matVecMul (matTranspose (1 : Mat d)) y = y := by
      change Matrix.mulVec (Matrix.transpose (1 : Mat d)) y = y
      rw [Matrix.transpose_one, Matrix.one_mulVec]
    unfold homogErrorS
    rw [homogError_rigidPull (one_mem _), mul_one, h1, zero_add]
  have henergy : Real.sqrt ν * Real.sqrt (volumeAverage (openCubeSet Q)
        fun x ↦ vecNormSq (u'.grad x)) =
      Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R y n) fun x ↦ vecNormSq (u.grad x)) := by
    rw [← compare_sqrt_energy hν.le has', ← compare_sqrt_energy hν.le has, hugrad]
    exact congrArg Real.sqrt (volumeAverage_energy_rigidPull hR y n a u.grad)
  -- the flux defect
  set X := Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R y n) fun x ↦ vecNormSq (u.grad x))
    with hX
  set H := (3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R y n) g).toReal with hH
  set E₁ := homogErrorS (1 / 16) R y n a σ with hE₁
  set E := homogErrorS (s / 8) R y n a σ with hE
  set Φ := CF * (E₁ * Real.sqrt σ * X + E * (1 + E) * H) with hΦ
  have hflux : ∀ N : ℕ, cubeBesovNegativeVectorPartialSeminormTwo Q (3 / 32) N
      (fun x ↦ matVecMul (rigidPull R y a x) (u'.grad x) - σ • u'.grad x) ≤ Φ := fun N ↦ by
    have h := HF n (rigidPull R y a) ha' ν hν has' σ hσ g' (hpullL2 g hg)
      (by rw [hg', hsemi]; exact hfin) u' hsol N
    rwa [herr, herr, henergy, hg', hsemi] at h
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hFae : (F.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] rigidPull R y a := by
    filter_upwards [hF] with x hx
    rw [hx]
  have hcube : volume.restrict (cubeSet Q) = volume.restrict (openCubeSet Q) :=
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  set A0 := scalarComparator (d := d) hσ with hA0
  -- the comparison datum
  have hfluxL2 : MemVectorL2 (openCubeSet Q)
      fun x ↦ matVecMul (rigidPull R y a x) (u'.grad x) :=
    compare_memVectorL2_flux ha' u'.grad_memVectorL2
  have hσv : MemVectorL2 (openCubeSet Q) fun x ↦ σ • v'.grad x :=
    v'.grad_memVectorL2.const_smul σ
  have hsolen : IsSolenoidalOn (openCubeSet Q) (homogenizationComparisonFluxField Q F A0 u' v') := by
    intro φ
    have h1 := hsol φ
    have h2 := hsol₀ φ
    have hmat : ∀ x, matVecMul (σ • (1 : Mat d)) (v'.grad x) = σ • v'.grad x := fun x ↦
      matVecMul_scalarMatrix σ _
    simp only [hmat] at h2
    have hae : (fun x ↦ vecDot (homogenizationComparisonFluxField Q F A0 u' v' x)
          (φ.toH1Function.grad x)) =ᵐ[volume.restrict (openCubeSet Q)]
        fun x ↦ vecDot (matVecMul (rigidPull R y a x) (u'.grad x)) (φ.toH1Function.grad x) -
          vecDot (σ • v'.grad x) (φ.toH1Function.grad x) := by
      filter_upwards [hFae] with x hx
      have h : homogenizationComparisonFluxField Q F A0 u' v' x =
          matVecMul (rigidPull R y a x) (u'.grad x) - σ • v'.grad x := by
        unfold homogenizationComparisonFluxField
        rw [hx, hA0, scalarComparator_matrix]
        exact congrArg _ (matVecMul_scalarMatrix σ _)
      rw [h]
      exact sub_dotProduct _ _ _
    rw [integral_congr_ae hae, integral_sub
      (integrableOn_vecDot_of_memVectorL2 hfluxL2 φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hσv φ.toH1Function.grad_memVectorL2), h1, h2, sub_self]
  obtain ⟨w, hw⟩ := hdiff
  set w' : H10Function (openCubeSet Q) := H10Function.rigidPull hR y n w with hw'
  have hwae : w'.toH1Function.toFun =ᵐ[volume.restrict (openCubeSet Q)]
      fun x ↦ u.toFun (matVecMul R (x + y)) - u₀.toFun (matVecMul R (x + y)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hw] with x hx
    rw [hw', H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun]
    exact hx
  have htrace : w'.toH1Function.toFun =ᵐ[volume.restrict (openCubeSet Q)]
      fun x ↦ u'.toFun x - v'.toFun x := by
    filter_upwards [hwae] with x hx
    rw [hx, hu', hv', H1Function.rigidPull_toFun, H1Function.rigidPull_toFun]
  let datum : HomogenizationComparisonDatum Q F A0 :=
    { u := u'
      v := v'
      fluxComparisonSolenoidal := hsolen
      zeroTraceDifference := ⟨w', htrace⟩ }
  have hdu := Hdu (s := 1 / 4) (t := 3 / 32) (j := 0)
    (scalarComparator_isPositiveScalarMatrix hσ) datum (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  -- the right side of the duality estimate
  have hΦ0 : 0 ≤ Φ := (Real.sqrt_nonneg _).trans (hflux 0)
  have hrhs : dualityFromFluxDefectExponentLossRHS Cdu Q F A0 (1 / 4) (3 / 32) 0 u' ≤ K * Φ := by
    unfold dualityFromFluxDefectExponentLossRHS localizedHomogenizationFluxDefectAverage
    have h0 : ∀ f : TriadicCube d → ℝ, descendantsAverage Q 0 f = f Q := fun f ↦ by
      simp [descendantsAverage, descendantsAtDepth]
    rw [h0, Real.sqrt_sq (negativeSeminormTwo_nonneg _ _ _), ← hK]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    have hae : homogenizationComparisonFluxDefectFromGradient Q F A0 u'.grad
        =ᵐ[volume.restrict (cubeSet Q)]
        fun x ↦ matVecMul (rigidPull R y a x) (u'.grad x) - σ • u'.grad x := by
      rw [hcube]
      filter_upwards [hFae] with x hx
      unfold homogenizationComparisonFluxDefectFromGradient
      rw [hx, hA0, scalarComparator_matrix, sub_matVecMul]
      exact congrArg _ (matVecMul_scalarMatrix σ _)
    rw [cubeBesovNegativeVectorSeminormTwo_eq_of_ae_eq_on_cubeSet _ hae]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    exact hflux N
  set G : Vec d → Vec d := fun x ↦ u'.grad x - v'.grad x with hG
  set M := cubeBesovNegativeVectorSeminormTwo Q (1 / 4) G with hM
  have hM0 : 0 ≤ M := negativeSeminormTwo_nonneg _ _ _
  have hσM : σ * M ≤ K * Φ := by
    have hfield : homogenizationComparisonConstantGradientField A0 u' v' =
        fun x ↦ σ • G x := by
      funext x
      unfold homogenizationComparisonConstantGradientField
      rw [hA0, scalarComparator_matrix]
      exact matVecMul_scalarMatrix σ _
    have h : σ * M ≤ homogenizationComparisonNegativeBesovLHS Q F A0 (1 / 4) u' v' := by
      unfold homogenizationComparisonNegativeBesovLHS
      rw [hfield, cubeBesovNegativeVectorSeminormTwo_smul Q (1 / 4) hσ.le]
      exact le_add_of_nonneg_right (negativeSeminormTwo_nonneg _ _ _)
    exact h.trans (hdu.trans hrhs)
  have hMB : ((CL + 1) * Cd + 1) * M ≤ Bd := by
    have h : M ≤ σ⁻¹ * (K * Φ) := by
      rw [inv_mul_eq_div, le_div_iff₀' hσ]
      exact hσM
    have hsq : σ⁻¹ * Real.sqrt σ = (Real.sqrt σ)⁻¹ := by
      have h0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
      field_simp
      rw [Real.sq_sqrt hσ.le]
    refine (mul_le_mul_of_nonneg_left h hC0.le).trans_eq ?_
    rw [hBd, hΦ, ← hsq]
    ring
  have hGmem : MemVectorL2 (openCubeSet Q) G := u'.grad_memVectorL2.sub v'.grad_memVectorL2
  have hpart : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) N G ≤ M := fun N ↦ by
    refine le_csSup (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q
      (by norm_num) G (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet Q ?_)) ⟨N, rfl⟩
    unfold MemVectorL2 volumeMeasureOn
    rw [hcube]
    exact hGmem
  have hpairing : ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R y n) ψ →
      fracSeminorm (1 / 4) (rotCube R y n) ψ ≠ ∞ →
      |volumeAverage (rotCube R y n) (fun x ↦ vecDot (u.grad x - u₀.grad x) (ψ x))| ≤
        Cd * M * (3 : ℝ) ^ ((n : ℝ) / 4) * fracFullNorm (1 / 4) n (rotCube R y n) ψ := by
    intro ψ hψ hψfin
    let S : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
    let Gf : CubeEuclideanLpField Q FiniteLpExponent.two :=
      { toField := G
        euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hGmem }
    set ψ' := rigidPullVec R y ψ with hψ'
    have hfull : fracFullNorm (1 / 4) n (openCubeSet Q) ψ' =
        fracFullNorm (1 / 4) n (rotCube R y n) ψ := by
      have h := fracFullNorm_rigidPullVec hR (1 / 4) y 0 n ψ
      rwa [add_zero, cube_zero_eq] at h
    have hpair := ofReal_abs_average_le_dualENorm (Q := Q) S Gf (hpullL2 ψ hψ)
      (by rw [hsemi]; exact hψfin)
    have hdual := cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
      d Q S FiniteLpExponent.two Gf
    have hbesov := compare_besovESeminorm_two_le S Gf (B := M) hpart
    have h3n : 0 ≤ (3 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_nonneg three_pos.le _
    have hchain : cubeEuclideanNegativeWspSmoothDualENorm Q S FiniteLpExponent.two Gf ≤
        ENNReal.ofReal (Cd * ((3 : ℝ) ^ ((n : ℝ) / 4) * M)) := by
      have hscale : S.1 * (Q.scale : ℝ) = (n : ℝ) / 4 := by
        change (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) / 4
        ring
      rw [hscale] at hbesov
      refine hdual.trans ((mul_le_mul_right hbesov _).trans_eq ?_)
      rw [← ENNReal.ofReal_toReal
        (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne, ← hCd,
        ← ENNReal.ofReal_mul hCd0]
    have h0 : 0 ≤ Cd * ((3 : ℝ) ^ ((n : ℝ) / 4) * M) := mul_nonneg hCd0 (mul_nonneg h3n hM0)
    have hfinal := hpair.trans (mul_le_mul_left hchain _)
    rw [show S.1 = 1 / 4 from rfl, show Q.scale = n from rfl, hfull,
      ← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg h0 (fracFullNorm_nonneg _ _ _ _))] at hfinal
    have havg : volumeAverage (openCubeSet Q) (fun x ↦ vecDot (Gf.toField x) (ψ' x)) =
        volumeAverage (rotCube R y n) fun x ↦ vecDot (u.grad x - u₀.grad x) (ψ x) := by
      have e := volumeAverage_dot_rigidPullVec hR y 0 n (fun x ↦ u.grad x - u₀.grad x) ψ
      rw [add_zero, cube_zero_eq] at e
      rw [← e]
      have h : ∀ x, G x = rigidPullVec R y (fun z ↦ u.grad z - u₀.grad z) x := fun x ↦ by
        change u'.grad x - v'.grad x = _
        rw [hugrad, hvgrad]
        change (matTranspose R).mulVec _ - (matTranspose R).mulVec _ = (matTranspose R).mulVec _
        rw [← Matrix.mulVec_sub]
      exact congrArg _ (funext fun x ↦ congrArg (fun v ↦ vecDot v (ψ' x)) (h x))
    rw [havg] at hfinal
    refine hfinal.trans_eq ?_
    ring
  have h3n : 0 ≤ (3 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_nonneg three_pos.le _
  refine ⟨?_, fun ψ hψ hψfin ↦ (hpairing ψ hψ hψfin).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show Cd ≤ (CL + 1) * Cd + 1 by nlinarith only [hCL, hCd0]) hM0).trans hMB) h3n)
    (fracFullNorm_nonneg _ _ _ _))⟩
  -- the `L²` bound, ABK26 (C.7)
  have hgradae : w.toH1Function.grad =ᵐ[volume.restrict (rotCube R y n)]
      fun x ↦ u.grad x - u₀.grad x := by
    have h := Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq (rotCube_isDomain hR y n).1
      (u := w.toH1Function) (v := u + -u₀) (hw.trans (.of_forall fun x ↦ by
        simp only [H1Function.add_toFun, H1Function.neg_toFun]
        exact sub_eq_add_neg _ _))
    filter_upwards [h] with x hx
    rw [hx]
    simp only [H1Function.add_grad, H1Function.neg_grad]
    exact (sub_eq_add_neg _ _).symm
  have h := HL R hR y n (1 / 4) (by norm_num) (by norm_num) w
    (Cd * M * (3 : ℝ) ^ ((n : ℝ) / 4)) (mul_nonneg (mul_nonneg hCd0 hM0) h3n)
    fun ψ hψ hψfin ↦ by
      unfold volumeAverage
      refine le_of_eq_of_le (congrArg (fun I ↦ |_ * I|) (integral_congr_ae ?_))
        (hpairing ψ hψ hψfin)
      filter_upwards [hgradae] with x hx
      rw [hx]
  have hnorm : normalizedL2On (rotCube R y n) w.toH1Function.toFun =
      normalizedL2On (rotCube R y n) fun x ↦ u.toFun x - u₀.toFun x := by
    unfold normalizedL2On volumeAverage
    refine congrArg (fun I ↦ Real.sqrt (_ * I)) (integral_congr_ae ?_)
    filter_upwards [hw] with x hx
    rw [hx]
  have h1 : (3 : ℝ) ^ (-((1 / 4 : ℝ) * n)) * (3 : ℝ) ^ ((n : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add three_pos, show -((1 / 4 : ℝ) * n) + (n : ℝ) / 4 = 0 by ring,
      Real.rpow_zero]
  rw [hnorm] at h
  refine h.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (show CL * Cd ≤ (CL + 1) * Cd + 1 by nlinarith only [hCL, hCd0]) hM0).trans hMB))
  calc CL * (3 : ℝ) ^ (-((1 / 4 : ℝ) * n)) * (Cd * M * (3 : ℝ) ^ ((n : ℝ) / 4))
      = CL * Cd * M * ((3 : ℝ) ^ (-((1 / 4 : ℝ) * n)) * (3 : ℝ) ^ ((n : ℝ) / 4)) := by ring
    _ = CL * Cd * M := by rw [h1, mul_one]

end AnomalousScaling
