module

public import Homogenization.Sobolev.WeakDerivatives
public import Algsuperdiff.Frozen.Section24.MatrixDerivativeNorm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Algsuperdiff.Section5.Support.LipschitzRepresentative
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Lipschitz constants from essential derivative bounds

On an open convex domain, the essential derivative controls differences of the
original continuous coefficient. This permits freezing at the radius dictated
by the derivative size in AZ Lemma 12.3.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open MeasureTheory Homogenization Filter
open Algsuperdiff.Section5.Support
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

private theorem reg_lip_scalar_hasWeakGradient {U : Set (Vec d)}
    {f : Vec d → ℝ} {M : ℝ≥0} (hf : LipschitzWith M f) :
    HasWeakGradientOn U f (fun x i ↦ lineDeriv ℝ f x (basisVec i)) := by
  intro i φ hφ hcφ hφU
  obtain ⟨C, hLip⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
  have heq := hf.integral_lineDeriv_mul_eq (μ := volume) hLip hcφ (basisVec i)
  have hφdiff (x : Vec d) : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by simp)).differentiableAt
  simp_rw [(hφdiff _).lineDeriv_eq_fderiv, map_neg, neg_mul, integral_neg] at heq
  have hleft : (∫ x in U, lineDeriv ℝ f x (basisVec i) * φ x ∂volume) =
      ∫ x, lineDeriv ℝ f x (basisVec i) * φ x ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hφx : φ x = 0 := Function.notMem_support.mp
      (fun hm ↦ hx (hφU (subset_tsupport _ hm)))
    rw [hφx, mul_zero]
  have hright : (∫ x in U, f x * fderiv ℝ φ x (basisVec i) ∂volume) =
      ∫ x, f x * fderiv ℝ φ x (basisVec i) ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun hm ↦ hx (hφU hm)), zero_apply, mul_zero]
  rw [hleft, hright]
  rw [show (fun x ↦ fderiv ℝ φ x (basisVec i) * f x) =
    (fun x ↦ f x * fderiv ℝ φ x (basisVec i)) by funext x; ring] at heq
  linarith

/-- An almost-everywhere bound on each derivative of a Lipschitz scalar field gives a
Lipschitz bound in the supremum metric on the original convex domain. -/
theorem reg_lipschitzOnWith_of_ae_fderiv_bound {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) {f : Vec d → ℝ}
    {M : ℝ≥0} (hf : LipschitzOnWith M f U) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ᵐ x ∂volume.restrict U, ∀ i : Fin d, |fderiv ℝ f x (basisVec i)| ≤ L) :
    LipschitzOnWith (Real.toNNReal ((d : ℝ) * L)) f U := by
  classical
  obtain ⟨g, hg, heg⟩ := hf.extend_real
  let G (x : Vec d) (i : Fin d) := lineDeriv ℝ g x (basisVec i)
  have hG : ∀ᵐ x ∂volume.restrict U, ‖G x‖ ≤ L := by
    filter_upwards [hD, ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume)),
      self_mem_ae_restrict hU.isOpen.measurableSet] with x hx hgd hxU
    refine (pi_norm_le_iff_of_nonneg hL).2 fun i ↦ ?_
    have he : f =ᶠ[𝓝 x] g := by
      filter_upwards [hU.isOpen.mem_nhds hxU] with y hy
      exact heg hy
    change ‖lineDeriv ℝ g x (basisVec i)‖ ≤ L
    rw [hgd.lineDeriv_eq_fderiv, ← he.fderiv_eq, Real.norm_eq_abs]
    exact hx i
  let G' : Vec d → Vec d := fun x ↦ if ‖G x‖ ≤ L then G x else 0
  have hGG' : G =ᵐ[volume.restrict U] G' := hG.mono fun x hx ↦ (ite_eq_left hx).symm
  have hweak : HasWeakGradientOn U g G' := by
    intro i φ hφ hcφ hφU
    have h := reg_lip_scalar_hasWeakGradient (U := U) hg i φ hφ hcφ hφU
    refine h.trans (congrArg Neg.neg (integral_congr_ae (hGG'.mono fun x hx ↦ ?_)))
    exact congrArg (fun u : Vec d ↦ u i * φ x) hx
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  have hmem : MemLpOn U 2 g := by
    obtain ⟨z, _⟩ := hne
    obtain ⟨R, hR⟩ := hU.isBoundedDomain.isBounded.subset_ball z
    refine (memLp_const (|g z| + (M : ℝ) * max R 0)).of_le
      (hg.continuous.aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict hU.isOpen.measurableSet] with x hx
    have hdist : dist (g x) (g z) ≤ (M : ℝ) * max R 0 := (hg.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left
      ((Metric.mem_ball.1 (hR hx)).le.trans (le_max_left _ _)) M.coe_nonneg)
    rw [Real.dist_eq] at hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg M.coe_nonneg (le_max_right _ _)))]
    calc |g x| ≤ |g x - g z| + |g z| := by
          simpa only [sub_add_cancel] using abs_add_le (g x - g z) (g z)
      _ ≤ _ := by linarith
  have hmem' (i : Fin d) : MemLpOn U 2 (fun x ↦ G' x i) := by
    have htop : MemLp (fun x ↦ G x i) ∞ volume := hg.memLp_lineDeriv (basisVec i)
    exact ((htop.mono_measure Measure.restrict_le_self).mono_exponent (by simp)).ae_eq
      (hGG'.mono fun x hx ↦ congrFun hx i)
  have hG' (x : Vec d) : ‖G' x‖ ≤ L := by
    by_cases hx : ‖G x‖ ≤ L
    · simpa only [G', ite_eq_left hx] using hx
    · simp [G', hx, hL]
  obtain ⟨g', hg', hgg'⟩ := exists_lipschitzWith_representative_of_hasWeakGradientOn
    hU hne hL hmem hmem' hweak hG'
  have heq : Set.EqOn f g' U := heg.trans
    (Measure.eqOn_open_of_ae_eq hgg' hU.isOpen hg.continuous.continuousOn hg'.continuous.continuousOn)
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hg' x y

/-- The derivative price for the scalar part is the essential supremum of its Euclidean
gradient, and the price for the skew part uses the existing matrix derivative norm. -/
theorem reg_coefficientLipschitz_of_fderiv [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    {α : Vec d → ℝ} {K : Vec d → Mat d} {A B : ℝ≥0}
    (hα : LipschitzOnWith A α U) (hK : LipschitzOnWith B K U) :
    let a := essSup (fun x ↦ ENNReal.ofReal (euclideanNorm
      (fun i ↦ fderiv ℝ α x (basisVec i)))) (volume.restrict U)
    let k := essSup (fun x ↦ ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x)))
      (volume.restrict U)
    a ≠ ⊤ ∧ k ≠ ⊤ ∧
      LipschitzOnWith (Real.toNNReal ((d : ℝ) * a.toReal)) α U ∧
      ∀ i j : Fin d, LipschitzOnWith (Real.toNNReal ((d : ℝ) * k.toReal)) (fun x ↦ K x i j) U := by
  intro a k
  have hb (i : Fin d) : ‖basisVec i‖ = (1 : ℝ) :=
    by simp [basisVec, Pi.norm_single]
  have hamax : ∀ x ∈ U, euclideanNorm (fun i ↦ fderiv ℝ α x (basisVec i)) ≤ (d : ℝ) * A := by
    intro x hx
    refine (euclideanNorm_le_dimension_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg d))
    refine (pi_norm_le_iff_of_nonneg A.coe_nonneg).2 fun i ↦ ?_
    exact ((fderiv ℝ α x).le_opNorm _).trans (by
      rw [hb, mul_one]
      exact norm_fderiv_le_of_lipschitzOn ℝ (hU.isOpen.mem_nhds hx) hα)
  have hkmax : ∀ x ∈ U, matrixDerivativeNorm (fderiv ℝ K x) ≤ (d : ℝ) ^ 2 * B := by
    intro x hx
    exact (matrixDerivativeNorm_le_sq_mul_norm _).trans (mul_le_mul_of_nonneg_left
      (norm_fderiv_le_of_lipschitzOn ℝ (hU.isOpen.mem_nhds hx) hK) (sq_nonneg _))
  have haTop : a ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (essSup_le_of_ae_le (ENNReal.ofReal ((d : ℝ) * A)) ?_)
    filter_upwards [self_mem_ae_restrict hU.isOpen.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hamax x hx)
  have hkTop : k ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le (ENNReal.ofReal ((d : ℝ) ^ 2 * B)) ?_)
    filter_upwards [self_mem_ae_restrict hU.isOpen.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hkmax x hx)
  refine ⟨haTop, hkTop, reg_lipschitzOnWith_of_ae_fderiv_bound hU hne hα ENNReal.toReal_nonneg ?_, ?_⟩
  · filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal
      (euclideanNorm (fun i ↦ fderiv ℝ α x (basisVec i)))) (μ := volume.restrict U)] with x hx
    intro i
    have hx' := ENNReal.toReal_mono haTop hx
    have hnn : 0 ≤ euclideanNorm (fun i ↦ fderiv ℝ α x (basisVec i)) := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofReal hnn] at hx' 
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (fun i ↦ fderiv ℝ α x (basisVec i)) i).trans
      ((norm_le_euclideanNorm _).trans hx')
  · intro i j
    let e : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i)
    have hentry : LipschitzOnWith B (fun x ↦ K x i j) U := by
      intro x hx y hy
      refine (edist_le_pi_edist (K x i) (K y i) j).trans ?_
      exact (edist_le_pi_edist (K x) (K y) i).trans (hK hx hy)
    refine reg_lipschitzOnWith_of_ae_fderiv_bound hU hne hentry ENNReal.toReal_nonneg ?_
    filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal
      (matrixDerivativeNorm (fderiv ℝ K x))) (μ := volume.restrict U),
      hK.ae_differentiableWithinAt (μ := volume) hU.isOpen.measurableSet,
      self_mem_ae_restrict hU.isOpen.measurableSet] with x hx hdiff hxU
    intro p
    have hD := (e.hasFDerivAt.comp x (hdiff.differentiableAt (hU.isOpen.mem_nhds hxU)).hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ K x i j) x = e.comp (fderiv ℝ K x) at hD
    have hx' := ENNReal.toReal_mono hkTop hx
    rw [ENNReal.toReal_ofReal (matrixDerivativeNorm_nonneg _)] at hx'
    rw [hD]
    exact (abs_entry_apply_le_matrixDerivativeNorm (fderiv ℝ K x) p i j).trans hx'

end

end AnomalousScaling.LocalStability.Reg
