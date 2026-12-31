module

public import AnomalousScaling.Prelim.Compare.Flux
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Frozen.existsUnique_isWeakSolution
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.CompareLaplacian
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm
import AnomalousScaling.Prelim.Pullback.Solution
import Homogenization.Book.Ch02.Theorems.HomogenizationError.InfinityOne

/-!
# The pairing bound on one cube

Clause (c) of `l.pre.compare` (`sections/05-preliminaries.tex:406-409`, proof `421-437`):
`|((a-σ)∇u)_V| ≤ C σ^{1/2} 𝔍^{1/2} ‖s^{1/2}∇u‖ + C ℰ(1+ℰ) 3^{sn} 𝔥_s(g;V)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The Dirichlet problem `-∇·a∇v = ∇·g`, `v ∈ H¹₀(U)`, for a uniformly elliptic field. -/
theorem compare_exists_dirichlet [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty) {a : CoeffField d} (ha : IsUniformlyElliptic U a) {g : Vec d → Vec d}
    (hg : MemVectorL2 U g) :
    ∃ v : H10Function U, IsDivFormWeakSolutionOn a U v.toH1Function g := by
  have hbd : Bornology.IsBounded U := hU.isBoundedDomain.isBounded
  obtain ⟨z, hz, -⟩ := existsUnique_isWeakSolution ⟨hU.isOpen, hbd, hne⟩ ha 0 (hg.toLp g)
  obtain ⟨v, -, hv⟩ := ZeroTraceSobolev.exists_h10Function hU z
  have hgrad : v.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)] with y h1 h2
    rw [h2, ← hv, h1]
    rfl
  refine ⟨v, fun φ ↦ ?_⟩
  have hφ : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (ZeroTraceSobolev.ofH10Function φ)) =ᵐ[volume.restrict U] φ.toH1Function.grad := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [φ.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2] with y h1 h2
    rw [h2, h1]
    rfl
  have h := hz (ZeroTraceSobolev.ofH10Function φ)
  refine (integral_congr_ae ?_).trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad, hφ] with y h1 h2
    rw [← h1, h2, zero_add]
  · filter_upwards [hg.coeFn_toLp, hφ] with y h1 h2
    exact congrArg₂ vecDot h1 h2

/-- **`l.pre.compare` (c)**: the pairing bound on one rotated cube. -/
theorem exists_compare_flux_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (rotCube R x n), symmPart (a y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x n) g →
        fracSeminorm s (rotCube R x n) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x n), IsDivFormWeakSolutionOn a (rotCube R x n) u g →
        vecNorm (volumeAverageVec (rotCube R x n)
            fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y) ≤
          C * Real.sqrt σ * Real.sqrt (coarseJ (rotCube R x n) a σ) *
              (Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R x n)
                fun y ↦ vecNormSq (u.grad y))) +
            C * homogErrorS (s / 8) R x n a σ * (1 + homogErrorS (s / 8) R x n a σ) *
              ((3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R x n) g).toReal) := by
  obtain ⟨C₁, hC₁, Hen⟩ := exists_energy_forced_rotCube d
  obtain ⟨C₂, hC₂, Hcmp⟩ := exists_comparison_rotCube d hd
  set K1 : ℝ := C₁ * s ^ (-3 : ℝ) with hK1
  set K2 : ℝ := C₂ * s ^ (-(3 / 2) : ℝ) with hK2
  obtain ⟨KP, hKP, HP⟩ := exists_l2_sub_average_le_fracSeminorm d
  have hK10 : 0 < K1 := mul_pos hC₁ (Real.rpow_pos_of_pos hs _)
  have hK20 : 0 < K2 := mul_pos hC₂ (Real.rpow_pos_of_pos hs _)
  have hKP0 : 0 ≤ KP := hKP.le
  refine ⟨3 + 6 * K1 + 2 * K2 * (KP + 1), by positivity,
    fun R hR x n a ha ν hν has σ hσ g hg hfin ↦ ?_⟩
  set V := rotCube R x n with hV
  intro u hu
  have hdom : IsOpenBoundedConvexDomain V := isOpenBoundedConvexDomain_rotCube hR x n
  have hne : V.Nonempty := (rotCube_isDomain hR x n).2.2
  have hvolV : (volume V).toReal = ((3 : ℝ) ^ n) ^ d := volume_toReal_rotCube hR x n
  have hvol : (volume V).toReal ≠ 0 := by rw [hvolV]; positivity
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hR x n).2.1.measure_lt_top.ne
  set E := homogErrorS (s / 8) R x n a σ with hE
  have hs8' : 0 < s / 8 := by linarith
  have hE0 : 0 ≤ E := homogErrorS_nonneg hs8' ..
  set H := (3 : ℝ) ^ (s * n) * (fracSeminorm s V g).toReal with hH
  have hH0 : 0 ≤ H := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  -- the solution with zero datum and its energy
  obtain ⟨v, hv⟩ := compare_exists_dirichlet hdom hne ha hg
  have h0frac : fracSeminorm s V (0 : H1Function V).grad = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot, H1Function.zero_grad]
  set Xv := Real.sqrt (volumeAverage V
    fun y ↦ vecDot (v.toH1Function.grad y) (matVecMul (a y) (v.toH1Function.grad y))) with hXv
  have hXv_le : Xv ≤ K1 * (2 * (1 + E) / Real.sqrt σ) * H := by
    have h := (Hen R hR x n a ha s hs (by linarith) g hg hfin).1 v.toH1Function 0 hv
      (show fracSeminorm s V (0 : H1Function V).grad ≠ ∞ by
        rw [h0frac]; exact ENNReal.zero_ne_top)
      ⟨v, .of_forall fun y ↦ (sub_zero _).symm⟩
    have hz : vecNorm (volumeAverageVec V (0 : H1Function V).grad) = 0 := by
      have : volumeAverageVec V (0 : H1Function V).grad = 0 := by
        funext i
        simp [volumeAverageVec, volumeAverage, H1Function.zero_grad]
      rw [this]
      exact norm_zero (E := EuclideanSpace ℝ (Fin d))
    rw [hz, h0frac, ENNReal.toReal_zero, mul_zero, add_zero, mul_zero, add_zero, ← hH,
      ← hK1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK10.le) hH0)
    obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
    have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
      norm_num [Ch02.MultiscaleExponent.IsAdmissible]
    have hlam : 0 < lowerEllipticity (s / 2) (.finite 2) R x n a := by
      rw [lowerEllipticity_eq hF]
      exact Ch02.lambdaSq_pos _ _ (by linarith) h2adm
    have hLam : 0 ≤ upperEllipticity (s / 2) (.finite 2) R x n a := by
      rw [upperEllipticity_eq hF]
      exact Ch02.LambdaSq_nonneg _ _ (by linarith) h2adm
    have hell := LocalStability.ellipticity_le_of_homogErrorS (r := s / 8) (τ := s / 2) (q := 2)
      (by linarith) hσ (.inl ⟨rfl, by linarith⟩) R x n a
    rw [← hE] at hell
    set lam := lowerEllipticity (s / 2) (.finite 2) R x n a
    have h1 : σ * lam⁻¹ ≤ (2 * (1 + E)) ^ 2 := by
      nlinarith only [hell, mul_nonneg (inv_nonneg.2 hσ.le) hLam]
    have h2 : (lam ^ (-(1 / 2) : ℝ)) ^ 2 = lam⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      norm_num [Real.rpow_neg_one]
    refine (sq_le_sq₀ (Real.rpow_nonneg hlam.le _) (by positivity)).1 ?_
    rw [h2, div_pow, Real.sq_sqrt hσ.le, le_div_iff₀ hσ, mul_comm]
    exact h1
  -- the adjoint problem
  set ψ : Vec d → Vec d := fun y ↦ g y - volumeAverageVec V g with hψ
  have hψL : MemVectorL2 V ψ := hg.sub (memLp_const _)
  have hψfrac : fracSeminorm s V ψ = fracSeminorm s V g := by
    simp only [fracSeminorm, hψ, sub_sub_sub_cancel_right]
  have hψnorm : (3 : ℝ) ^ (s * n) * fracFullNorm s n V ψ ≤ (KP + 1) * H := by
    have h : Real.sqrt (volumeAverage V fun y ↦ vecNormSq (ψ y)) ≤ KP * H := by
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
        (HP R hR x n s hs.le (by linarith) g hg)
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (mul_nonneg hKP.le (Real.rpow_nonneg three_pos.le _)), mul_assoc] at h'
      exact h'
    have h1 : (3 : ℝ) ^ (s * n) * (3 : ℝ) ^ (-(s * n)) = 1 := by
      rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
    rw [fracFullNorm, hψfrac, mul_add, ← mul_assoc, h1, one_mul, add_mul, one_mul, ← hH]
    exact add_le_add h le_rfl
  set Yv := volumeAverageVec V fun y ↦
    matVecMul (a y) (v.toH1Function.grad y) - σ • v.toH1Function.grad y with hYv
  have hunit : ∀ e : Vec d, vecNorm e = 1 → vecDot e Yv ≤ 2 * K2 * (KP + 1) * E * (1 + E) * H := by
    intro e he
    have hat := compare_isUniformlyElliptic_adjoint ha
    set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain e with hℓ
    have hℓg : ∀ y, ℓ.grad y = e :=
      H1Function.affineOnIsSobolevRegularDomain_grad hdom.isSobolevRegularDomain e
    have hconst : ∀ c : Vec d, ∀ φ : H10Function V, ∫ y in V, vecDot c (φ.toH1Function.grad y)
        = 0 := fun c φ ↦ IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      hdom.isSobolevRegularDomain hvol c φ
    have haeL : MemVectorL2 V fun y ↦ matVecMul (adjointCoeffField a y) e :=
      compare_memVectorL2_flux hat (memLp_const e)
    obtain ⟨z, hz⟩ := compare_exists_dirichlet hdom hne hat haeL
    set ws := ℓ + z.toH1Function with hws
    have hwsg : ∀ y, ws.grad y = e + z.toH1Function.grad y := fun y ↦ by
      rw [hws, ← hℓg y]
      rfl
    have hzL : MemVectorL2 V z.toH1Function.grad := z.toH1Function.grad_memVectorL2
    have hvL : MemVectorL2 V v.toH1Function.grad := v.toH1Function.grad_memVectorL2
    have hav := compare_memVectorL2_flux ha hvL
    have hatz := compare_memVectorL2_flux hat hzL
    have hint : ∀ {F G : Vec d → Vec d}, MemVectorL2 V F → MemVectorL2 V G →
        Integrable (fun y ↦ vecDot (F y) (G y)) (volume.restrict V) := fun hF hG ↦
      integrable_finsetSum _ fun i _ ↦ (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)
    have hws0 : IsDivFormWeakSolutionOn (adjointCoeffField a) V ws 0 := by
      intro φ
      have hφL : MemVectorL2 V φ.toH1Function.grad := φ.toH1Function.grad_memVectorL2
      have h : (fun y ↦ vecDot (matVecMul (adjointCoeffField a y) (ws.grad y))
            (φ.toH1Function.grad y)) = fun y ↦
          vecDot (matVecMul (adjointCoeffField a y) e) (φ.toH1Function.grad y) +
          vecDot (matVecMul (adjointCoeffField a y) (z.toH1Function.grad y))
            (φ.toH1Function.grad y) := funext fun y ↦ by
        rw [hwsg, matVecMul_add]
        simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [h, integral_add (hint haeL hφL) (hint hatz hφL), hz φ, add_neg_cancel]
      simp [vecDot]
    have hℓ0' : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) V ℓ 0 := by
      intro φ
      have h : ∀ y, matVecMul (σ • (1 : Mat d)) (ℓ.grad y) = σ • e := fun y ↦ by
        rw [hℓg]
        exact (Matrix.smul_mulVec σ 1 e).trans (by rw [Matrix.one_mulVec])
      simp only [h, hconst]
      simp [vecDot]
    have hbc : z.toH1Function.toFun =ᵐ[volume.restrict V] fun y ↦ ws.toFun y - ℓ.toFun y :=
      .of_forall fun y ↦ by
        change z.toH1Function.toFun y = (ℓ.toFun y + z.toH1Function.toFun y) - ℓ.toFun y
        ring
    -- the identity `e·(a∇v) = ⨍ (g - (g))·∇z`
    have hid : ∫ y in V, vecDot e (matVecMul (a y) (v.toH1Function.grad y)) =
        ∫ y in V, vecDot (z.toH1Function.grad y) (ψ y) := by
      have hadjoint : ∀ y (p q : Vec d), vecDot (matVecMul (adjointCoeffField a y) p) q =
          vecDot (matVecMul (a y) q) p := fun y p q ↦ by
        rw [show matVecMul (adjointCoeffField a y) p = Matrix.vecMul p (a y) from
          Matrix.mulVec_transpose _ _]
        exact (Matrix.dotProduct_mulVec p (a y) q).symm.trans (dotProduct_comm _ _)
      have hwsv : ∫ y in V, vecDot (matVecMul (a y) (v.toH1Function.grad y)) (ws.grad y) = 0 := by
        have h := hws0 v
        simp only [hadjoint] at h
        rw [h]
        simp [vecDot]
      have haez : Integrable (fun y ↦ vecDot e (matVecMul (a y) (v.toH1Function.grad y)))
          (volume.restrict V) := hint (memLp_const e) hav
      have hsplit : (fun y ↦ vecDot (matVecMul (a y) (v.toH1Function.grad y)) (ws.grad y)) =
          fun y ↦ vecDot e (matVecMul (a y) (v.toH1Function.grad y)) +
            vecDot (matVecMul (a y) (v.toH1Function.grad y)) (z.toH1Function.grad y) :=
        funext fun y ↦ by
          rw [hwsg]
          simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_comm]
      rw [hsplit, integral_add haez (hint hav hzL), hv z] at hwsv
      have hg1 : ∫ y in V, vecDot (g y) (z.toH1Function.grad y) =
          ∫ y in V, vecDot (z.toH1Function.grad y) (ψ y) := by
        have h : (fun y ↦ vecDot (g y) (z.toH1Function.grad y)) = fun y ↦
            vecDot (z.toH1Function.grad y) (ψ y) +
              vecDot (volumeAverageVec V g) (z.toH1Function.grad y) := funext fun y ↦ by
          simp only [vecDot, hψ, Pi.sub_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h, integral_add (hint hzL hψL) (hint (memLp_const _) hzL), hconst, add_zero]
      rw [← hg1]
      linarith only [hwsv]
    have hYe : vecDot e Yv =
        volumeAverage V fun y ↦ vecDot (z.toH1Function.grad y) (ψ y) := by
      have hvi : ∀ i, Integrable (fun y ↦
          (matVecMul (a y) (v.toH1Function.grad y) - σ • v.toH1Function.grad y) i)
          (volume.restrict V) := fun i ↦
        ((MemLp.eval hav i).integrable one_le_two).sub
          (((MemLp.eval hvL i).integrable one_le_two).const_mul σ)
      have h1 : vecDot e Yv = volumeAverage V fun y ↦ vecDot e
          (matVecMul (a y) (v.toH1Function.grad y) - σ • v.toH1Function.grad y) := by
        simp only [vecDot, hYv, volumeAverageVec, volumeAverage]
        rw [integral_finsetSum _ fun i _ ↦ (hvi i).const_mul (e i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul]
        ring
      have h2 : (fun y ↦ vecDot e
            (matVecMul (a y) (v.toH1Function.grad y) - σ • v.toH1Function.grad y)) = fun y ↦
          vecDot e (matVecMul (a y) (v.toH1Function.grad y)) -
            σ * vecDot e (v.toH1Function.grad y) := funext fun y ↦ by
        simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      have h3 : Integrable (fun y ↦ vecDot e (matVecMul (a y) (v.toH1Function.grad y)))
          (volume.restrict V) := hint (memLp_const e) hav
      have h4 : Integrable (fun y ↦ vecDot e (v.toH1Function.grad y)) (volume.restrict V) :=
        hint (memLp_const e) hvL
      rw [h1, h2, volumeAverage, volumeAverage, integral_sub h3 (h4.const_mul σ),
        integral_const_mul, hconst, mul_zero, sub_zero, hid]
    -- the comparison for the adjoint solution
    have hX := compare_energy_affine_le hR hat hσ e ws hws0
      ⟨z, .of_forall fun y ↦ by
        change z.toH1Function.toFun y = (ℓ.toFun y + z.toH1Function.toFun y) - vecDot e y
        have : ℓ.toFun y = vecDot e y :=
          H1Function.affineOnIsSobolevRegularDomain_apply _ _ y
        rw [this]
        ring⟩ hs8'
    rw [compare_homogErrorS_adjoint hR ha hs8' hσ, he, mul_one] at hX
    have hc := Hcmp R hR x n _ hat σ hσ s hs (by linarith) ws ℓ hws0 hℓ0' ⟨z, hbc⟩ ψ hψL
      (show fracSeminorm s V ψ ≠ ∞ by rw [hψfrac]; exact hfin)
    have hE1 : homogError (s / 2) .infinity (.finite 1) R x n (adjointCoeffField a) σ ≤ E := by
      obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR hat
      have h := homogenizationErrorOnCube_one_le_two_half F (originCube d n) (σ • (1 : Mat d))
        (s := s / 2) (by linarith)
      rw [show s / 2 / 2 = s / 4 by ring, ← homogError_eq hF, ← homogError_eq hF] at h
      refine h.trans ?_
      change homogErrorS (s / 4) R x n (adjointCoeffField a) σ ≤ E
      rw [compare_homogErrorS_adjoint hR ha (by linarith) hσ]
      exact homogErrorS_antitone hs8' (by linarith) ..
    have hE10 : 0 ≤ homogError (s / 2) .infinity (.finite 1) R x n (adjointCoeffField a) σ := by
      obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR hat
      rw [homogError_eq hF]
      exact Ch02.HomogenizationErrorOnCube_infinity_one_nonneg _ _ _ (by linarith)
    set E1 := homogError (s / 2) .infinity (.finite 1) R x n (adjointCoeffField a) σ
    set Xs := Real.sqrt (volumeAverage V fun y ↦
      vecDot (ws.grad y) (matVecMul (adjointCoeffField a y) (ws.grad y))) with hXs
    have hgw : (fun y ↦ vecDot (ws.grad y - ℓ.grad y) (ψ y)) =
        fun y ↦ vecDot (z.toH1Function.grad y) (ψ y) := funext fun y ↦ by
      rw [hwsg, hℓg, add_sub_cancel_left]
    rw [hgw] at hc
    have hff : 0 ≤ fracFullNorm s n V ψ := fracFullNorm_nonneg ..
    have h3s : (0 : ℝ) ≤ (3 : ℝ) ^ (s * n) := Real.rpow_nonneg three_pos.le _
    have h1 := (le_add_of_nonneg_right (abs_nonneg _)).trans hc
    have h2 : K2 * Real.sqrt σ * E1 * Xs * (3 : ℝ) ^ (s * n) * fracFullNorm s n V ψ ≤
        K2 * Real.sqrt σ * E * ((1 + 2 * E) * Real.sqrt σ) * ((KP + 1) * H) := by
      rw [mul_assoc _ ((3 : ℝ) ^ (s * n))]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity)) hX
        (Real.sqrt_nonneg _) (by positivity)) hψnorm (mul_nonneg h3s hff) (by positivity)
    have h4 : |volumeAverage V fun y ↦ vecDot (z.toH1Function.grad y) (ψ y)| ≤
        K2 * E * (1 + 2 * E) * ((KP + 1) * H) := by
      refine le_of_mul_le_mul_left (h1.trans (h2.trans_eq ?_)) hσ
      have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
      linear_combination (K2 * E * (1 + 2 * E) * ((KP + 1) * H)) * hsq
    rw [hYe]
    refine (le_abs_self _).trans (h4.trans ?_)
    have h5 : K2 * E * (1 + 2 * E) ≤ K2 * E * (2 * (1 + E)) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    exact (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring)
  have hYv_le : vecNorm Yv ≤ 2 * K2 * (KP + 1) * E * (1 + E) * H := by
    by_cases h0 : vecNorm Yv = 0
    · rw [h0]
      positivity
    have h1 : vecNorm ((vecNorm Yv)⁻¹ • Yv) = 1 := by
      have h : vecNorm ((vecNorm Yv)⁻¹ • Yv) = ‖(vecNorm Yv)⁻¹‖ * vecNorm Yv :=
        norm_smul (vecNorm Yv)⁻¹ (WithLp.toLp 2 Yv : EuclideanSpace ℝ (Fin d))
      have hn : 0 ≤ vecNorm Yv := norm_nonneg _
      rw [h, norm_inv, Real.norm_of_nonneg hn, inv_mul_cancel₀ h0]
    have h2 : vecDot Yv Yv = vecNorm Yv ^ 2 := by
      rw [vecNorm, EuclideanSpace.norm_sq_eq]
      simp [vecDot, sq]
    have h := hunit _ h1
    rwa [vecDot_smul_left, h2, sq, inv_mul_cancel_left₀ h0] at h
  -- conclusion
  have hsubg : ∀ y, (u - v.toH1Function).grad y = u.grad y - v.toH1Function.grad y := fun y ↦ by
    change u.grad y + (-v.toH1Function).grad y = _
    rw [H1Function.neg_grad]
    exact (sub_eq_add_neg _ _).symm
  have huv : IsDivFormWeakSolutionOn a V (u - v.toH1Function) 0 := by
    intro φ
    have hint : ∀ w : H1Function V, Integrable (fun y ↦
        vecDot (matVecMul (a y) (w.grad y)) (φ.toH1Function.grad y)) (volume.restrict V) :=
      fun w ↦ integrable_finsetSum _ fun i _ ↦
        (MemLp.eval (compare_memVectorL2_flux ha w.grad_memVectorL2) i).integrable_mul
          (MemLp.eval φ.toH1Function.grad_memVectorL2 i)
    have h : (fun y ↦ vecDot (matVecMul (a y) ((u - v.toH1Function).grad y))
          (φ.toH1Function.grad y)) = fun y ↦
        vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) -
          vecDot (matVecMul (a y) (v.toH1Function.grad y)) (φ.toH1Function.grad y) :=
      funext fun y ↦ by
        rw [hsubg, show matVecMul (a y) (u.grad y - v.toH1Function.grad y) =
          matVecMul (a y) (u.grad y) - matVecMul (a y) (v.toH1Function.grad y) from
            Matrix.mulVec_sub _ _ _]
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h, integral_sub (hint u) (hint _), hu φ, hv φ, sub_self]
    simp [vecDot]
  have h216 := compare_vecNorm_fluxDefect_le ha hσ _ huv
  have huL : MemVectorL2 V u.grad := u.grad_memVectorL2
  have hvL : MemVectorL2 V v.toH1Function.grad := v.toH1Function.grad_memVectorL2
  set Yu := volumeAverageVec V fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y with hYu
  have hsplitY : (volumeAverageVec V fun y ↦ matVecMul (a y) ((u - v.toH1Function).grad y) -
      σ • (u - v.toH1Function).grad y) = Yu - Yv := by
    funext i
    have hi : ∀ w : H1Function V, Integrable (fun y ↦
        (matVecMul (a y) (w.grad y) - σ • w.grad y) i) (volume.restrict V) := fun w ↦
      ((MemLp.eval (compare_memVectorL2_flux ha w.grad_memVectorL2) i).integrable
        one_le_two).sub (((w.gradMemL2 i).integrable one_le_two).const_mul σ)
    have h : (fun y ↦ (matVecMul (a y) ((u - v.toH1Function).grad y) -
          σ • (u - v.toH1Function).grad y) i) = fun y ↦
        (matVecMul (a y) (u.grad y) - σ • u.grad y) i -
          (matVecMul (a y) (v.toH1Function.grad y) - σ • v.toH1Function.grad y) i :=
      funext fun y ↦ by
        rw [hsubg, show matVecMul (a y) (u.grad y - v.toH1Function.grad y) =
          matVecMul (a y) (u.grad y) - matVecMul (a y) (v.toH1Function.grad y) from
            Matrix.mulVec_sub _ _ _]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [Pi.sub_apply, hYu, hYv]
    simp only [volumeAverageVec, volumeAverage]
    rw [h, integral_sub (hi u) (hi _), mul_sub]
  rw [hsplitY] at h216
  set Xu := Real.sqrt ν * Real.sqrt (volumeAverage V fun y ↦ vecNormSq (u.grad y)) with hXu
  have hXu0 : 0 ≤ Xu := by positivity
  have hXdiff : Real.sqrt (volumeAverage V fun y ↦ vecDot ((u - v.toH1Function).grad y)
        (matVecMul (a y) ((u - v.toH1Function).grad y))) ≤ 2 * (Xu + Xv) := by
    rw [compare_sqrt_energy hν.le has, hXv, compare_sqrt_energy hν.le has, hXu,
      ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hsqi : ∀ F : Vec d → Vec d, MemVectorL2 V F →
        Integrable (fun y ↦ vecNormSq (F y)) (volume.restrict V) := fun F hF ↦ by
      unfold vecNormSq vecDot
      exact integrable_finsetSum _ fun i _ ↦
        (MemLp.eval hF i).integrable_mul (MemLp.eval hF i)
    set A := volumeAverage V fun y ↦ vecNormSq (u.grad y) with hA
    set B := volumeAverage V fun y ↦ vecNormSq (v.toH1Function.grad y) with hB
    have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    have hD : (volumeAverage V fun y ↦ vecNormSq ((u - v.toH1Function).grad y)) ≤
        2 * A + 2 * B := by
      rw [hA, hB]
      simp only [volumeAverage]
      rw [mul_left_comm 2, mul_left_comm 2, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hsqi _ huL).const_mul 2) ((hsqi _ hvL).const_mul 2)]
      refine integral_mono (hsqi _ (u - v.toH1Function).grad_memVectorL2)
        (((hsqi _ huL).const_mul 2).add ((hsqi _ hvL).const_mul 2)) fun y ↦ ?_
      rw [hsubg]
      simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith only [sq_nonneg (u.grad y i + v.toH1Function.grad y i)]
    refine (Real.sqrt_le_left (by positivity)).2 (hD.trans ?_)
    nlinarith only [Real.sq_sqrt hA0, Real.sq_sqrt hB0, Real.sqrt_nonneg A, Real.sqrt_nonneg B,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B), hA0, hB0]
  have hJ0 : 0 ≤ coarseJ V a σ := coarseJ_nonneg ..
  have hJE : coarseJ V a σ ≤ E ^ 2 := coarseJ_le_homogErrorS_sq hR ha hs8' hσ
  set J := coarseJ V a σ
  have hsq2 : Real.sqrt (2 * σ * J) ≤ 3 / 2 * (Real.sqrt σ * Real.sqrt J) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hσ.le,
      Real.sq_sqrt hJ0]
    nlinarith only [mul_nonneg hσ.le hJ0]
  have hsqJ : Real.sqrt J ≤ E := (Real.sqrt_le_left hE0).2 hJE
  have hXv0 : 0 ≤ Xv := Real.sqrt_nonneg _
  have hmain : vecNorm (Yu - Yv) ≤
      3 * (Real.sqrt σ * Real.sqrt J) * Xu + 6 * K1 * E * (1 + E) * H := by
    have h1 := h216.trans (mul_le_mul hsq2 hXdiff (Real.sqrt_nonneg _) (by positivity))
    have h2 : Real.sqrt σ * Real.sqrt J * Xv ≤ 2 * K1 * E * (1 + E) * H := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hsqJ hsσ.le) hXv_le hXv0
        (by positivity)).trans_eq ?_
      field_simp
    linarith only [h1, h2]
  have htri : vecNorm Yu ≤ vecNorm (Yu - Yv) + vecNorm Yv := by
    have h := norm_add_le (WithLp.toLp 2 (Yu - Yv) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 Yv)
    rwa [← WithLp.toLp_add, sub_add_cancel] at h
  have hC3 : 3 * (Real.sqrt σ * Real.sqrt J) * Xu ≤
      (3 + 6 * K1 + 2 * K2 * (KP + 1)) * Real.sqrt σ * Real.sqrt J * Xu := by
    have h0 : 0 ≤ (6 * K1 + 2 * K2 * (KP + 1)) * (Real.sqrt σ * Real.sqrt J * Xu) := by
      positivity
    linarith only [h0]
  have hC4 : 6 * K1 * E * (1 + E) * H + 2 * K2 * (KP + 1) * E * (1 + E) * H ≤
      (3 + 6 * K1 + 2 * K2 * (KP + 1)) * E * (1 + E) * H := by
    have h0 : 0 ≤ 3 * (E * (1 + E) * H) := by positivity
    linarith only [h0]
  linarith only [htri, hmain, hYv_le, hC3, hC4]

end AnomalousScaling
