module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Response
public import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-!
# The coarse-grained flux inequality on one set

ABK26 (2.16) for a function which is `a`-harmonic on `U`, with the one-cube error `𝔍` of
`sections/05-preliminaries.tex:21-24`: `|((a-σ)∇w)_U| ≤ (2σ𝔍(U;a,σ))^{1/2} ‖s^{1/2}∇w‖`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support

namespace AnomalousScaling

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d}

/-- A bounded field maps `L²` gradients to `L²` fluxes. -/
theorem compare_memVectorL2_flux (ha : IsUniformlyElliptic U a) {F : Vec d → Vec d}
    (hF : MemVectorL2 U F) : MemVectorL2 U fun x ↦ matVecMul (a x) (F x) := by
  refine MemLp.of_eval fun i ↦ ?_
  change MemLp (fun x ↦ ∑ j, a x i j * F x j) 2 (volume.restrict U)
  exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (hF.eval j)

theorem compare_isUniformlyElliptic_adjoint (ha : IsUniformlyElliptic U a) :
    IsUniformlyElliptic U (adjointCoeffField a) := by
  refine ⟨fun i j ↦ ha.1 j i, ?_⟩
  obtain ⟨lam, hlam, h⟩ := ha.2
  refine ⟨lam, hlam, h.mono fun x hx ζ ↦ (hx ζ).trans_eq ?_⟩
  rw [show matVecMul (adjointCoeffField a x) ζ = Matrix.vecMul ζ (a x) from
    Matrix.mulVec_transpose _ _]
  exact (Matrix.dotProduct_mulVec _ _ _).trans (dotProduct_comm _ _)

/-- The values of `J` are bounded, uniformly for loads in a bounded set. -/
private theorem exists_responseJ_values_le (ha : IsUniformlyElliptic U a) (P Q : ℝ) :
    ∃ K : ℝ, ∀ p q : Vec d, (∀ i, |p i| ≤ P) → (∀ i, |q i| ≤ Q) →
      ∀ m ∈ responseJValueSet U p q a, m ≤ K := by
  obtain ⟨hmem, lam, hlam, hco⟩ := ha
  have hbd : ∀ i j, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict U, |a x i j| ≤ C := fun i j ↦ by
    refine ⟨(eLpNorm (fun x ↦ a x i j) ⊤ (volume.restrict U)).toReal, ?_⟩
    rw [eLpNorm_exponent_top (hmem i j).aestronglyMeasurable]
    have hfin : eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (hmem i j).aestronglyMeasurable]
      exact (hmem i j).eLpNorm_ne_top
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  choose C hC using hbd
  set M : Fin d → ℝ := fun j ↦ (∑ i, |P| * |C i j|) + |Q| with hM
  refine ⟨max 0 (∑ j, M j ^ 2 / (2 * lam)), fun p q hp hq m hm ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hm
  have hle : ∀ᵐ x ∂volume.restrict U,
      scalarResponseIntegrand U a p q u x ≤ ∑ j, M j ^ 2 / (2 * lam) := by
    filter_upwards [hco, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hC i j] with x hx hxC
    set ξ := u.toH1.grad x with hξ
    have hlin : -vecDot p (matVecMul (a x) ξ) + vecDot q ξ ≤ ∑ j, M j * |ξ j| := by
      have hsplit : -vecDot p (matVecMul (a x) ξ) + vecDot q ξ =
          ∑ j, (q j - ∑ i, p i * a x i j) * ξ j := by
        simp only [vecDot, matVecMul, Finset.mul_sum, sub_mul, Finset.sum_mul,
          Finset.sum_sub_distrib, mul_assoc]
        rw [Finset.sum_comm]
        ring
      rw [hsplit]
      refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [hM, add_comm]
      refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) ((hq j).trans (le_abs_self _))
      rw [abs_mul]
      exact mul_le_mul ((hp i).trans (le_abs_self _)) ((hxC i j).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    have hquad : lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ) := by
      rw [vecDot_matVecMul_symmPart]
      exact hx ξ
    have hsq : ∑ j, M j * |ξ j| - lam / 2 * vecNormSq ξ ≤ ∑ j, M j ^ 2 / (2 * lam) := by
      have habs : vecNormSq ξ = ∑ j, |ξ j| ^ 2 := by
        simp only [vecNormSq, vecDot, sq_abs]
        exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
      rw [habs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (lam * |ξ j| - M j)]
    change -((1 / 2 : ℝ) * vecDot ξ (matVecMul (symmPart (a x)) ξ))
      - vecDot p (matVecMul (a x) ξ) + vecDot q ξ ≤ _
    linarith only [hlin, hquad, hsq]
  by_cases hint : Integrable (scalarResponseIntegrand U a p q u) (volume.restrict U)
  · by_cases hvol : (volume U).toReal = 0
    · rw [volumeAverage, hvol, inv_zero, zero_mul]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hfin : volume U ≠ ⊤ := fun h ↦ hvol (by rw [h, ENNReal.toReal_top])
      have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
      have h := integral_mono_ae hint (integrable_const _) hle
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
      rw [volumeAverage, inv_mul_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol))]
      exact h
  · rw [volumeAverage, integral_undef hint, mul_zero]
    exact le_max_left _ _

/-- `J(U, σ^{-1/2}e, σ^{1/2}e; a) ≤ 𝔍(U; a, σ)` for a unit vector `e`. -/
private theorem responseJ_le_coarseJ (ha : IsUniformlyElliptic U a) {σ : ℝ} {e : Vec d}
    (he : vecNorm e = 1) :
    ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) a ≤ coarseJ U a σ := by
  have hcomp : ∀ (c : ℝ) (e : Vec d), vecNorm e = 1 → ∀ i, |(c • e) i| ≤ |c| := by
    intro c e he i
    have h : |e i| ≤ 1 := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)) i
      rw [Real.norm_eq_abs] at this
      exact this.trans_eq he
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  obtain ⟨K, hK⟩ := exists_responseJ_values_le ha |(Real.sqrt σ)⁻¹| |Real.sqrt σ|
  obtain ⟨K', hK'⟩ := exists_responseJ_values_le (compare_isUniformlyElliptic_adjoint ha)
    |(Real.sqrt σ)⁻¹| |Real.sqrt σ|
  have hbdd : BddAbove (coarseJValueSet U a σ) := by
    refine ⟨max (max K 0) (max K' 0), ?_⟩
    rintro m ⟨e', he', rfl⟩
    exact max_le_max
      (Real.sSup_le (fun m hm ↦ (hK _ _ (hcomp _ e' he') (hcomp _ e' he') m hm).trans
        (le_max_left _ _)) (le_max_right _ _))
      (Real.sSup_le (fun m hm ↦ (hK' _ _ (hcomp _ e' he') (hcomp _ e' he') m hm).trans
        (le_max_left _ _)) (le_max_right _ _))
  exact (le_max_left _ _).trans (le_csSup hbdd ⟨e, he, rfl⟩)

/-- **ABK26 (2.16)**: the flux defect of an `a`-harmonic function. -/
theorem compare_vecNorm_fluxDefect_le (ha : IsUniformlyElliptic U a) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function U) (hw : IsDivFormWeakSolutionOn a U w 0) :
    vecNorm (volumeAverageVec U fun x ↦ matVecMul (a x) (w.grad x) - σ • w.grad x) ≤
      Real.sqrt (2 * σ * coarseJ U a σ) *
        Real.sqrt (volumeAverage U fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x))) := by
  set Y := volumeAverageVec U fun x ↦ matVecMul (a x) (w.grad x) - σ • w.grad x with hY
  set X2 := volumeAverage U fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x)) with hX2
  have hJ0 : 0 ≤ coarseJ U a σ := coarseJ_nonneg ..
  by_cases hY0 : vecNorm Y = 0
  · rw [hY0]
    positivity
  have hYpos : 0 < vecNorm Y := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hY0)
  have hvol : (volume U).toReal ≠ 0 := fun h ↦ hY0 <| by
    have : Y = 0 := by
      funext i
      rw [hY, volumeAverageVec, volumeAverage, h, inv_zero, zero_mul, Pi.zero_apply]
    rw [this]
    exact norm_zero (E := EuclideanSpace ℝ (Fin d))
  have hfin : volume U ≠ ⊤ := fun h ↦ hvol (by rw [h, ENNReal.toReal_top])
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
  set e : Vec d := (vecNorm Y)⁻¹ • Y with he
  have hnormSq : vecNorm Y ^ 2 = vecDot Y Y := by
    rw [vecNorm, EuclideanSpace.norm_sq_eq]
    simp [vecDot, sq]
  have he1 : vecNorm e = 1 := by
    have h : vecNorm e = ‖(vecNorm Y)⁻¹‖ * vecNorm Y := by
      rw [he]
      exact norm_smul (vecNorm Y)⁻¹ (WithLp.toLp 2 Y : EuclideanSpace ℝ (Fin d))
    rw [h, norm_inv, Real.norm_of_nonneg hYpos.le, inv_mul_cancel₀ hY0]
  have heY : vecDot e Y = vecNorm Y := by
    rw [he, vecDot_smul_left, ← hnormSq, sq, inv_mul_cancel_left₀ hY0]
  have hgrad : ∀ i, MemLp (fun x ↦ w.grad x i) 2 (volume.restrict U) := fun i ↦ w.gradMemL2 i
  have hflux := compare_memVectorL2_flux ha (MemLp.of_eval hgrad)
  have hEint : Integrable (fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x)))
      (volume.restrict U) :=
    integrable_finsetSum _ fun i _ ↦ (hgrad i).integrable_mul (hflux.eval i)
  have hDint : ∀ i, Integrable (fun x ↦ (matVecMul (a x) (w.grad x) - σ • w.grad x) i)
      (volume.restrict U) := fun i ↦
    ((hflux.eval i).integrable one_le_two).sub
      (((hgrad i).integrable one_le_two).const_mul σ)
  have hpair : volumeAverage U (fun x ↦ vecDot e (matVecMul (a x) (w.grad x) - σ • w.grad x)) =
      vecNorm Y := by
    rw [← heY]
    simp only [vecDot, hY, volumeAverageVec, volumeAverage]
    rw [integral_finsetSum _ fun i _ ↦ (hDint i).const_mul (e i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    ring
  let h : AHarmonicFunction a U := ⟨w, w.isPotentialOn, fun φ ↦ by
    rw [hw φ]
    simp [vecDot]⟩
  have htest : ∀ t : ℝ, -(t ^ 2 / 2) * X2 - t * (Real.sqrt σ)⁻¹ * vecNorm Y ≤
      coarseJ U a σ := fun t ↦ by
    refine le_trans ?_ (responseJ_le_coarseJ ha he1)
    set S : ℝ := ∑ i, |e i| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hcomp : ∀ (c : ℝ) (i), |(c • e) i| ≤ |c| * S := fun c i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i ↦ |e i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
    obtain ⟨K, hK⟩ := exists_responseJ_values_le ha (|(Real.sqrt σ)⁻¹| * S) (|Real.sqrt σ| * S)
    refine le_csSup ⟨K, hK _ _ (hcomp _) (hcomp _)⟩ ⟨t • h, ?_⟩
    have hint : (fun x ↦ scalarResponseIntegrand U a ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
          (t • h) x) =ᵐ[volume.restrict U]
        fun x ↦ -(t ^ 2 / 2) * vecDot (w.grad x) (matVecMul (a x) (w.grad x)) -
          t * (Real.sqrt σ)⁻¹ * vecDot e (matVecMul (a x) (w.grad x) - σ • w.grad x) := by
      refine .of_forall fun x ↦ ?_
      have hg : (t • h).toH1.grad x = t • w.grad x := rfl
      have hsq : Real.sqrt σ = (Real.sqrt σ)⁻¹ * σ := by
        rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.2 hσ).ne', Real.mul_self_sqrt hσ.le]
      simp only [scalarResponseIntegrand, hg, vecDot_matVecMul_symmPart, matVecMul_smul,
        vecDot_smul_left, vecDot_smul_right]
      have hsub : vecDot e (matVecMul (a x) (w.grad x) - σ • w.grad x) =
          vecDot e (matVecMul (a x) (w.grad x)) - σ * vecDot e (w.grad x) := by
        simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      rw [hsub]
      linear_combination t * vecDot e (w.grad x) * hsq
    have hDe : Integrable (fun x ↦ vecDot e (matVecMul (a x) (w.grad x) - σ • w.grad x))
        (volume.restrict U) := integrable_finsetSum _ fun i _ ↦ (hDint i).const_mul (e i)
    unfold volumeAverage
    rw [integral_congr_ae hint, integral_sub (hEint.const_mul _) (hDe.const_mul _),
      integral_const_mul, integral_const_mul, hX2, ← hpair, volumeAverage, volumeAverage]
    ring
  have hX0 : 0 ≤ X2 := by
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    obtain ⟨lam, hlam, hco⟩ := ha.2
    exact hco.mono fun x hx ↦ (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hmain : vecNorm Y ^ 2 ≤ 2 * σ * coarseJ U a σ * X2 := by
    rcases eq_or_lt_of_le hX0 with hX | hX
    · exfalso
      have := htest (-(coarseJ U a σ + 1) * Real.sqrt σ / vecNorm Y)
      rw [← hX, mul_zero, zero_sub] at this
      have h1 : -(-(coarseJ U a σ + 1) * Real.sqrt σ / vecNorm Y * (Real.sqrt σ)⁻¹ *
          vecNorm Y) = coarseJ U a σ + 1 := by field_simp
      linarith only [this, h1]
    · have := htest (-(vecNorm Y / (Real.sqrt σ * X2)))
      have h1 : -((-(vecNorm Y / (Real.sqrt σ * X2))) ^ 2 / 2) * X2 -
          -(vecNorm Y / (Real.sqrt σ * X2)) * (Real.sqrt σ)⁻¹ * vecNorm Y =
          vecNorm Y ^ 2 / (2 * σ * X2) := by
        have h2 : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
        have h3 : vecNorm Y ^ 2 / (2 * σ * X2) =
            vecNorm Y ^ 2 / (2 * Real.sqrt σ ^ 2 * X2) := by rw [h2]
        rw [h3]
        field_simp
        ring
      rw [h1, div_le_iff₀ (by positivity)] at this
      linarith only [this]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hYpos.le]
  exact Real.sqrt_le_sqrt hmain

end AnomalousScaling
