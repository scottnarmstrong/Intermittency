module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shell.Gradient
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Algsuperdiff.Section3.Cutoff.Summability
import Algsuperdiff.Section5.Support.ConstantInvariance
import AnomalousScaling.Common.SubGaussian.Moments

/-!
# The displays on one-shell matrices

AZ `06-fresh.tex:16–27`: the splitting (e.fr.split) of the fresh matrix into independent
symmetric one-shell terms, and the one-shell estimates (e.fr.point) and (e.fr.incr).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal RealInnerProductSpace Real Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

variable {d : ℕ} [NeZero d]

/-- Lemma 5.9(a) for the columns of the one-shell matrix of a cube. -/
private theorem exists_psi2Norm_oneShellMatrix_columns (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (b : Vec d) (i m : Fin d), ∀ x ∈ cube b l,
      psi2Norm (fun ω : ℤ → ShellField d ↦ oneShellMatrix (cube_isDomain b l) (ω k) x i m)
          M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) ∧
        ∀ y ∈ cube b l,
          psi2Norm (fun ω : ℤ → ShellField d ↦
              oneShellMatrix (cube_isDomain b l) (ω k) x i m -
                oneShellMatrix (cube_isDomain b l) (ω k) y i m) M.P.toMeasure ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (euclideanDist x y / (3 : ℝ) ^ k) *
              (1 + log⁺ ((3 : ℝ) ^ k / euclideanDist x y))) := by
  obtain ⟨C, hC, h⟩ := AnomalousScaling.Prelim.Shell.exists_shellGradient d
  refine ⟨C, hC, fun M γ cstar hM k l b i m x hx ↦ ?_⟩
  have hm : vecNorm (basisVec m : Vec d) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, one_pow]
    simp [vecNormSq, vecDot, basisVec_apply]
  obtain ⟨f, G, hf, hG, hpt, _⟩ := h M γ cstar hM k l b (basisVec m) hm
  have he (ω : ℤ → ShellField d) (z : Vec d) (hz : z ∈ cube b l) :
      oneShellMatrix (cube_isDomain b l) (ω k) z i m = G ω z i := by
    have hae := (hG ω).2.trans (solutionGrad_oneShell_ae (cube_isDomain b l) _ (ω k)
      (basisVec m) (f ω) (hf ω))
    have h := oneShellMatrix_mulVec_eqOn (cube_isDomain b l) (ω k) (basisVec m) (hG ω).1 hae hz
    refine Eq.trans ?_ (congrFun h i)
    simp [matVecMul, basisVec_apply]
  have hentry (v : Vec d) : ‖v i‖ ≤ ‖HilbertVec.ofVec v‖ :=
    PiLp.norm_apply_le (HilbertVec.ofVec v) i
  refine ⟨?_, fun y hy ↦ ?_⟩
  · refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (hpt x hx).2.1
    rw [he ω x hx]
    exact hentry _
  · have h := ((hpt x hx).2.2 y hy).1
    have hr : ((3 : ℝ) ^ k)⁻¹ * euclideanDist x y = euclideanDist x y / (3 : ℝ) ^ k :=
      inv_mul_eq_div _ _
    rw [hr, inv_div] at h
    refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans h
    rw [he ω x hx, he ω y hy]
    exact hentry (G ω x - G ω y)

/-- AZ (e.fr.point), `06-fresh.tex:19–23` (no restriction on the scale of the cube). -/
theorem exists_psi2Norm_oneShellMatrix_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (b : Vec d), ∀ x ∈ cube b l,
      psi2Norm (fun ω : ℤ → ShellField d ↦
          matrixOperatorNorm (oneShellMatrix (cube_isDomain b l) (ω k) x)) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShellMatrix_columns d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, fun M γ cstar hM k l b x hx ↦ ?_⟩
  rw [mul_assoc]
  refine psi2Norm_matrixOperatorNorm_le (fun i m ↦ ?_) fun i m ↦ (h M γ cstar hM k l b i m x hx).1
  exact (measurable_oneShellMatrix _ hx i m).comp (ShellField.measurable_shellCoordinate k)

/-- AZ (e.fr.incr), `06-fresh.tex:24–27` (for all points of the cube). -/
theorem exists_psi2Norm_oneShellMatrix_sub_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (b : Vec d), ∀ x ∈ cube b l, ∀ y ∈ cube b l,
      psi2Norm (fun ω : ℤ → ShellField d ↦
          matrixOperatorNorm (oneShellMatrix (cube_isDomain b l) (ω k) x -
            oneShellMatrix (cube_isDomain b l) (ω k) y)) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) *
          (Real.sqrt (vecNormSq (x - y)) / (3 : ℝ) ^ k) *
          (1 + log⁺ ((3 : ℝ) ^ k / Real.sqrt (vecNormSq (x - y))))) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShellMatrix_columns d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, fun M γ cstar hM k l b x hx y hy ↦ ?_⟩
  rw [show Real.sqrt (vecNormSq (x - y)) = euclideanDist x y from rfl]
  rw [mul_assoc ((d : ℝ) ^ 2), mul_assoc ((d : ℝ) ^ 2), mul_assoc ((d : ℝ) ^ 2)]
  refine psi2Norm_matrixOperatorNorm_le (fun i m ↦ ?_)
    fun i m ↦ (h M γ cstar hM k l b i m x hx).2 y hy
  exact ((measurable_oneShellMatrix _ hx i m).comp (ShellField.measurable_shellCoordinate k)).sub
    ((measurable_oneShellMatrix _ hy i m).comp (ShellField.measurable_shellCoordinate k))

omit [NeZero d] in
private theorem isOpenBoundedConvexDomain_oneShellCube (x : Vec d) (l : ℤ) :
    IsOpenBoundedConvexDomain (cube x l) := by
  have h := AnomalousScaling.isOpenBoundedConvexDomain_rotCube (d := d) (one_mem _) x l
  have h1 : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  rwa [rotCube, h1, Set.image_id] at h

/-- The zero-trace part of `F(V, ξ, (∑ j_k) ξ; σ I)` is `σ⁻¹` times the sum of the one-shell
solutions. -/
private theorem gradient_solutionZeroTrace_sum_shells (x : Vec d) (l : ℤ) (s : Finset ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) {σ : ℝ} (hσ : σ ≠ 0)
    (ha : IsUniformlyElliptic (cube x l) fun _ ↦ σ • (1 : Mat d)) (f : VectorL2 (cube x l))
    (hf : f =ᵐ[volume.restrict (cube x l)] fun y ↦ ∑ k ∈ s, matVecMul (ω k y) ξ) :
    ZeroTraceSobolev.gradient
        (solutionZeroTrace (cube x l) (cube_isDomain x l) (fun _ ↦ σ • (1 : Mat d)) ha ξ f) =
      σ⁻¹ • ∑ k ∈ s, oneShellGrad (cube_isDomain x l) (ω k) ξ := by
  let U := cube x l
  have hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := cube_isDomain x l
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  let W (k : ℤ) := solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 (ω k) ξ))
  have hsol : σ⁻¹ • ∑ k ∈ s, W k =
      solutionZeroTrace U hU (fun _ ↦ σ • (1 : Mat d)) ha ξ f := by
    refine (eq_solution_iff U hU _ ha ξ f _).2 fun v ↦ ?_
    let Dv := ZeroTraceSobolev.gradient v
    let q (y : Vec d) := hilbertVectorL2ToVectorL2 Dv y
    have hq (i : Fin d) : Integrable (fun y ↦ q y i) (volume.restrict U) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
        (Lp.memLp (hilbertVectorL2ToVectorL2 Dv))).integrable one_le_two
    have hq0 (i : Fin d) : ∫ y in U, q y i = 0 := by
      obtain ⟨w, _, hw⟩ := ZeroTraceSobolev.exists_h10Function
        (isOpenBoundedConvexDomain_oneShellCube x l) v
      rw [← Algsuperdiff.Section5.Support.setIntegral_grad_H10_eq_zero
        hU.2.1.measure_lt_top.ne w i]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 Dv,
        w.toH1Function.coeFn_gradToHilbertVectorL2] with y h1 h2
      change (hilbertVectorL2ToVectorL2 Dv y) i = _
      rw [h1, show Dv = w.toH1Function.gradToHilbertVectorL2 from hw.symm, h2]
      rfl
    have hpair (F : HilbertVectorL2 U) :
        Integrable (fun y ↦ vecDot (F y).toVec (q y)) (volume.restrict U) ∧
          ∫ y in U, vecDot (F y).toVec (q y) = ⟪F, Dv⟫ := by
      have h : (fun y ↦ vecDot (F y).toVec (q y)) =ᵐ[volume.restrict U]
          fun y ↦ ⟪F y, Dv y⟫ := by
        filter_upwards [coeFn_hilbertVectorL2ToVectorL2 Dv] with y hy
        rw [HilbertVec.inner_def, show q y = (Dv y).toVec from hy]
      exact ⟨(L2.integrable_inner F Dv).congr h.symm,
        (integral_congr_ae h).trans (L2.inner_def F Dv).symm⟩
    have hxi : Integrable (fun y ↦ vecDot ξ (q y)) (volume.restrict U) ∧
        ∫ y in U, vecDot ξ (q y) = 0 := by
      have hi (i : Fin d) : Integrable (fun y ↦ ξ i * q y i) (volume.restrict U) :=
        (hq i).const_mul _
      refine ⟨integrable_finsetSum _ fun i _ ↦ hi i, ?_⟩
      change ∫ y in U, ∑ i, ξ i * q y i = 0
      rw [integral_finsetSum _ fun i _ ↦ hi i]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hq0, mul_zero]
    have hgrad : ZeroTraceSobolev.gradient (σ⁻¹ • ∑ k ∈ s, W k) =
        σ⁻¹ • ∑ k ∈ s, ZeroTraceSobolev.gradient (W k) := by
      rw [map_smul, map_sum]
    have hae : ∀ᵐ y ∂volume.restrict U,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (σ⁻¹ • ∑ k ∈ s, W k)) y =
          σ⁻¹ • ∑ k ∈ s, (ZeroTraceSobolev.gradient (W k) y).toVec := by
      rw [hgrad, map_smul, map_sum]
      have h : ∀ᵐ y ∂volume.restrict U, ∀ k ∈ s,
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (W k)) y =
            (ZeroTraceSobolev.gradient (W k) y).toVec :=
        (ae_ball_iff s.countable_toSet).2 fun k _ ↦ coeFn_hilbertVectorL2ToVectorL2 _
      filter_upwards [h, Lp.coeFn_smul σ⁻¹
          (∑ k ∈ s, hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (W k))),
        Lp.coeFn_finsetSum s fun k ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (W k))]
        with y h1 h2 h3
      rw [h2, Pi.smul_apply, h3, Finset.sum_apply, Finset.sum_congr rfl h1]
    have hl : (∫ y in U, vecDot (matVecMul (σ • (1 : Mat d))
          (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (σ⁻¹ • ∑ k ∈ s, W k)) y))
          (q y)) = ∑ k ∈ s, ⟪ZeroTraceSobolev.gradient (W k), Dv⟫ := by
      have h : (fun y ↦ vecDot (matVecMul (σ • (1 : Mat d))
            (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (σ⁻¹ • ∑ k ∈ s, W k)) y))
            (q y)) =ᵐ[volume.restrict U] fun y ↦ σ * vecDot ξ (q y) +
              ∑ k ∈ s, vecDot (ZeroTraceSobolev.gradient (W k) y).toVec (q y) := by
        filter_upwards [hae] with y hy
        have hm : matVecMul (σ • (1 : Mat d))
            (ξ + σ⁻¹ • ∑ k ∈ s, (ZeroTraceSobolev.gradient (W k) y).toVec) =
              σ • ξ + ∑ k ∈ s, (ZeroTraceSobolev.gradient (W k) y).toVec := by
          rw [smul_matVecMul, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v from Matrix.one_mulVec,
            smul_add, smul_inv_smul₀ hσ]
        rw [hy, hm]
        change dotProduct (σ • ξ + ∑ k ∈ s, (ZeroTraceSobolev.gradient (W k) y).toVec) (q y) = _
        rw [add_dotProduct, smul_dotProduct, sum_dotProduct]
        rfl
      rw [integral_congr_ae h, integral_add (hxi.1.const_mul σ)
        (integrable_finsetSum _ fun k _ ↦ (hpair _).1), integral_const_mul, hxi.2, mul_zero,
        zero_add, integral_finsetSum _ fun k _ ↦ (hpair _).1]
      exact Finset.sum_congr rfl fun k _ ↦ (hpair _).2
    have hr : (∫ y in U, vecDot (f y) (q y)) =
        ∑ k ∈ s, ⟪oneShellForcing hU.2.1 (ω k) ξ, Dv⟫ := by
      have h : (fun y ↦ vecDot (f y) (q y)) =ᵐ[volume.restrict U]
          fun y ↦ ∑ k ∈ s, vecDot (oneShellForcing hU.2.1 (ω k) ξ y).toVec (q y) := by
        have h : ∀ᵐ y ∂volume.restrict U, ∀ k ∈ s,
            (oneShellForcing hU.2.1 (ω k) ξ y).toVec = matVecMul (ω k y) ξ :=
          (ae_ball_iff s.countable_toSet).2 fun k _ ↦
            (coeFn_oneShellForcing hU.2.1 (ω k) ξ).mono fun y hy ↦ by
              rw [hy, HilbertVec.toVec_ofVec]
        filter_upwards [hf, h] with y h1 h2
        change dotProduct (f y) (q y) = ∑ k ∈ s, dotProduct _ (q y)
        rw [h1, ← sum_dotProduct, Finset.sum_congr rfl h2]
      rw [integral_congr_ae h, integral_finsetSum _ fun k _ ↦ (hpair _).1]
      exact Finset.sum_congr rfl fun k _ ↦ (hpair _).2
    refine hl.trans (Eq.trans ?_ (congrArg Neg.neg hr).symm)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      AnomalousScaling.Prelim.Shell.solutionZeroTrace_id_inner hU (isUniformlyElliptic_one U) _ v
  rw [← hsol, map_smul, map_sum]
  rfl

/-- AZ (e.fr.split), `06-fresh.tex:16–18`, at every sequence of shells with a summable lower
tail. -/
theorem freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood (M : ABKModel d)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (x : Vec d) (l : ℤ) (g : ℕ)
    (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) :
    freshMatrix M x l g D hD ω = (sigmaBar M (l - g))⁻¹ •
      ∑ k ∈ Finset.Ioc (l - g) l,
        volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)) := by
  have hU := cube_isDomain (d := d) x l
  set σ := sigmaBar M (l - g) with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M (l - g)).2
  set s := Finset.Ioc (l - (g : ℤ)) l
  refine ((eq_freshMatrix_iff M x l g D hD ω _).2 fun ξ ↦ ?_).symm
  have hk (y : Vec d) : cutoffSum l ω y - cutoffSum (l - g) ω y = ∑ k ∈ s, ω k y := by
    simp only [cutoffSum, dite_eq_left hω]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ (by omega),
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hgrad := gradient_solutionZeroTrace_sum_shells x l s ω ξ hσ.ne'
    (const_isUniformlyElliptic hσ (cube x l)) ((memLp_freshForcing x l g ω ξ).toLp _)
    ((memLp_freshForcing x l g ω ξ).coeFn_toLp.trans (.of_forall fun y ↦ by
      change matVecMul (cutoffSum l ω y - cutoffSum (l - g) ω y) ξ = _
      rw [hk]
      exact Matrix.sum_mulVec s (fun k ↦ ω k y) ξ))
  have hae : ∀ᵐ y ∂volume.restrict D,
      solutionGrad (cube x l) hU (fun _ ↦ σ • (1 : Mat d))
          (const_isUniformlyElliptic hσ (cube x l)) ξ ((memLp_freshForcing x l g ω ξ).toLp _) y
        - ξ = σ⁻¹ • ∑ k ∈ s, matVecMul (oneShellMatrix hU (ω k) y) ξ := by
    refine ae_restrict_of_ae_restrict_of_subset hD.2.1 ?_
    have h : ∀ᵐ y ∂volume.restrict (cube x l), ∀ k ∈ s,
        hilbertVectorL2ToVectorL2 (oneShellGrad hU (ω k) ξ) y =
          matVecMul (oneShellMatrix hU (ω k) y) ξ :=
      (ae_ball_iff s.countable_toSet).2 fun k _ ↦ by
        filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellGrad hU (ω k) ξ),
          oneShellMatrix_mulVec_ae hU (ω k) ξ] with y h1 h2
        rw [h1, h2]
    filter_upwards [h, Lp.coeFn_smul σ⁻¹
        (∑ k ∈ s, hilbertVectorL2ToVectorL2 (oneShellGrad hU (ω k) ξ)),
      Lp.coeFn_finsetSum s fun k ↦ hilbertVectorL2ToVectorL2 (oneShellGrad hU (ω k) ξ)]
      with y h1 h2 h3
    rw [solutionGrad, add_sub_cancel_left, hgrad, map_smul, map_sum, h2, Pi.smul_apply, h3,
      Finset.sum_apply, Finset.sum_congr rfl h1]
  have hint (k : ℤ) (i m : Fin d) : IntegrableOn (fun y ↦ oneShellMatrix hU (ω k) y i m) D := by
    have : IsFiniteMeasure (volume.restrict (cube x l)) :=
      isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
    exact IntegrableOn.mono_set ((memLp_oneShellMatrix hU (ω k) i m).integrable one_le_two) hD.2.1
  have hσ' : (Annealed.sigmaBar M (l - g)).1 = σ := rfl
  funext i
  change _ = volumeAverageVec D (fun y ↦ solutionGrad (cube x l) hU (fun _ ↦ σ • (1 : Mat d))
    (const_isUniformlyElliptic hσ (cube x l)) ξ ((memLp_freshForcing x l g ω ξ).toLp _) y - ξ) i
  simp only [volumeAverageVec, volumeAverage]
  have h1 : (∫ y in D, (solutionGrad (cube x l) hU (fun _ ↦ σ • (1 : Mat d))
        (const_isUniformlyElliptic hσ (cube x l)) ξ ((memLp_freshForcing x l g ω ξ).toLp _) y
          - ξ) i) =
      σ⁻¹ * ∑ k ∈ s, ∑ m, (∫ y in D, oneShellMatrix hU (ω k) y i m) * ξ m := by
    have h2 (k : ℤ) : IntegrableOn (fun y ↦ ∑ m, oneShellMatrix hU (ω k) y i m * ξ m) D :=
      integrable_finsetSum _ fun m _ ↦ (hint k i m).mul_const _
    have h3 : ∀ᵐ y ∂volume.restrict D, (solutionGrad (cube x l) hU (fun _ ↦ σ • (1 : Mat d))
        (const_isUniformlyElliptic hσ (cube x l)) ξ ((memLp_freshForcing x l g ω ξ).toLp _) y
          - ξ) i = σ⁻¹ * ∑ k ∈ s, ∑ m, oneShellMatrix hU (ω k) y i m * ξ m := by
      filter_upwards [hae] with y hy
      rw [hy, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rfl
    rw [integral_congr_ae h3, integral_const_mul, integral_finsetSum _ fun k _ ↦ h2 k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ (hint k i m).mul_const _]
    exact Finset.sum_congr rfl fun m _ ↦ integral_mul_const _ _
  rw [h1, smul_matVecMul, Pi.smul_apply, smul_eq_mul,
    show matVecMul (∑ k ∈ s, volumeAverageMat D (oneShellMatrix hU (ω k))) ξ =
      ∑ k ∈ s, matVecMul (volumeAverageMat D (oneShellMatrix hU (ω k))) ξ from
      Matrix.sum_mulVec _ _ _, Finset.sum_apply, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ∑ m, ((volume D).toReal⁻¹ * ∫ y in D, oneShellMatrix hU (ω k) y i m) * ξ m = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _

/-- AZ (e.fr.split), `06-fresh.tex:16–18`. -/
theorem freshMatrix_eq_sum_oneShellMatrix (M : ABKModel d) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
      (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
      freshMatrix M x l g D hD ω = (sigmaBar M (l - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (l - g) l,
          volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)) :=
  (Cutoff.ae_lowerTailGood M).mono fun _ hω ↦
    freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω

/-- The one-shell terms of (e.fr.split) are independent (`06-fresh.tex:19`). -/
theorem iIndepFun_average_oneShellMatrix (M : ABKModel d) {U D : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hD : MeasurableSet D) (hDU : D ⊆ U)
    (hD0 : 0 < volume D) :
    iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) (i m : Fin d) ↦
      volumeAverageMat D (oneShellMatrix hU (ω k)) i m) M.P.toMeasure :=
  M.shellPrefix.independent.comp
    (fun _ j i m ↦ volumeAverageMat D (oneShellMatrix hU j) i m)
    fun _ ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
      measurable_average_oneShellMatrix hU hD hDU hD0 i m

/-- Each one-shell term of (e.fr.split) has the law of its negative (`06-fresh.tex:19`). -/
theorem map_neg_average_oneShellMatrix (M : ABKModel d) {U D : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hD : MeasurableSet D) (hDU : D ⊆ U)
    (hD0 : 0 < volume D) (k : ℤ) :
    Measure.map (fun (ω : ℤ → ShellField d) (i m : Fin d) ↦
        -volumeAverageMat D (oneShellMatrix hU (ω k)) i m) M.P.toMeasure =
      Measure.map (fun (ω : ℤ → ShellField d) (i m : Fin d) ↦
        volumeAverageMat D (oneShellMatrix hU (ω k)) i m) M.P.toMeasure := by
  let Y (ω : ℤ → ShellField d) (i m : Fin d) := volumeAverageMat D (oneShellMatrix hU (ω k)) i m
  have hY : Measurable Y := Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
    (measurable_average_oneShellMatrix hU hD hDU hD0 i m).comp
      (ShellField.measurable_shellCoordinate k)
  have hN : Measure.map (ShellField.negateSequence (d := d)) M.P.toMeasure = M.P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have he : (fun (ω : ℤ → ShellField d) (i m : Fin d) ↦
      -volumeAverageMat D (oneShellMatrix hU (ω k)) i m) = Y ∘ ShellField.negateSequence := by
    funext ω i m
    change _ = volumeAverageMat D (oneShellMatrix hU (ShellField.negateSequence ω k)) i m
    simp only [ShellField.negateSequence_apply, volumeAverageMat, volumeAverage,
      oneShellMatrix_negate, Matrix.neg_apply, integral_neg, mul_neg]
  rw [he, ← Measure.map_map hY ShellField.measurable_negateSequence, hN]

/-- Each one-shell term of (e.fr.split) is integrable and centred (`06-fresh.tex:19`). -/
theorem integral_average_oneShellMatrix_eq_zero (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) {U D : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hD : MeasurableSet D) (hDU : D ⊆ U)
    (hD0 : 0 < volume D) (k : ℤ) (i m : Fin d) :
    Integrable (fun ω : ℤ → ShellField d ↦
        volumeAverageMat D (oneShellMatrix hU (ω k)) i m) M.P.toMeasure ∧
      ∫ ω : ℤ → ShellField d,
        volumeAverageMat D (oneShellMatrix hU (ω k)) i m ∂M.P.toMeasure = 0 := by
  set X := fun ω : ℤ → ShellField d ↦ volumeAverageMat D (oneShellMatrix hU (ω k)) i m with hXdef
  have hX : Measurable X := (measurable_average_oneShellMatrix hU hD hDU hD0 i m).comp
    (ShellField.measurable_shellCoordinate k)
  have hint : Integrable X M.P.toMeasure := by
    obtain ⟨C, _, h⟩ := exists_psi2Norm_average_oneShellMatrix_le d
    have hψ : psi2Norm X M.P.toMeasure < ⊤ := by
      refine ((psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans
        (h M γ cstar hM k U hU D hD hDU hD0)).trans_lt ENNReal.ofReal_lt_top
      rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_eq_abs]
      exact abs_entry_le_matrixOperatorNorm (volumeAverageMat D (oneShellMatrix hU (ω k))) i m
    refine memLp_one_iff_integrable.1 (memLp_iff.2 ?_)
    rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top hX.aestronglyMeasurable,
      ENNReal.toReal_one]
    exact (eLpNorm'_le_psi2Norm le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ)
  refine ⟨hint, ?_⟩
  have h := congrArg (fun μ : Measure (Fin d → Fin d → ℝ) ↦ ∫ A, A i m ∂μ)
    (map_neg_average_oneShellMatrix M hU hD hDU hD0 k)
  have hY : Measurable fun (ω : ℤ → ShellField d) (i m : Fin d) ↦
      volumeAverageMat D (oneShellMatrix hU (ω k)) i m :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
      (measurable_average_oneShellMatrix hU hD hDU hD0 i m).comp
        (ShellField.measurable_shellCoordinate k)
  have hev : Measurable fun A : Fin d → Fin d → ℝ ↦ A i m :=
    (measurable_pi_apply m).comp (measurable_pi_apply i)
  have hYn : Measurable fun (ω : ℤ → ShellField d) (i m : Fin d) ↦
      -volumeAverageMat D (oneShellMatrix hU (ω k)) i m :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦
      ((measurable_average_oneShellMatrix hU hD hDU hD0 i m).comp
        (ShellField.measurable_shellCoordinate k)).neg
  rw [integral_map hYn.aemeasurable hev.aestronglyMeasurable,
    integral_map hY.aemeasurable hev.aestronglyMeasurable, integral_neg] at h
  change -(∫ ω, X ω ∂M.P.toMeasure) = ∫ ω, X ω ∂M.P.toMeasure at h
  linarith only [h]

end AnomalousScaling.Fresh
