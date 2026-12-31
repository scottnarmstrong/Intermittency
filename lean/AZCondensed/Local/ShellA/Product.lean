module

public import AZCondensed.Local.ShellA.Fractional
import Homogenization.Sobolev.W1p.BasicLemmas
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The mixed norm of a smooth coefficient applied to a smooth field -/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem exists_smooth_fracFullNorm_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)}, IsOpenBoundedConvexDomain U →
      U.Nonempty → ∀ (L : ℤ) (F : Vec d → HilbertVec d), ContDiff ℝ 1 F →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ x ∈ U, ‖F x‖ ≤ A ∧ ∀ u, ‖fderiv ℝ F x u‖ ≤ B * euclideanNorm u) →
      Prelim.fracFullNorm L U (fun x ↦ (F x).toVec) ≤ ENNReal.ofReal (C * (A + (3 : ℝ) ^ L * B)) := by
  obtain ⟨C, hC, hfrac⟩ := exists_fracFullNorm_le_w1infty d
  refine ⟨C, hC, ?_⟩
  intro U hU hne L F hF A B hA hB h
  let f (i : Fin d) : W1pFunction U ⊤ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU
      ((EuclideanSpace.proj i).contDiff.comp hF)
  let P (x : Vec d) : HilbertVec d →L[ℝ] HilbertVec d :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (fun i j ↦ (f i).grad x j : Mat d))
  have he (x : Vec d) (u : HilbertVec d) : P x u = fderiv ℝ F x u.toVec := by
    have hg (i j : Fin d) : (f i).grad x j = (fderiv ℝ F x (basisVec j)) i := by
      change fderiv ℝ ((EuclideanSpace.proj i : HilbertVec d → ℝ) ∘ F) x (basisVec j) = _
      have hδ := ((EuclideanSpace.proj i).hasFDerivAt (x := F x)).comp x
        (hF.differentiable (by norm_num) x).hasFDerivAt
      rw [hδ.fderiv]
      rfl
    have hu : u.toVec = ∑ j : Fin d, u j • basisVec j := by
      ext i
      classical
      simp [basisVec, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    apply PiLp.ext
    intro i
    change (∑ j : Fin d, (f i).grad x j * u j) = (fderiv ℝ F x u.toVec) i
    rw [hu, map_sum]
    simp only [hg, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hlim (x : Vec d) (hx : x ∈ U) : ‖P x‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro u
    rw [he]
    simpa only [euclideanNorm_eq_norm_ofVec, HilbertVec.ofVec_toVec] using (h x hx).2 u.toVec
  have hess {E : Type} [NormedAddCommGroup E] (g : Vec d → E) {b : ℝ}
      (hb : 0 ≤ b) (hg : ∀ x ∈ U, ‖g x‖ ≤ b) :
      (eLpNorm g ⊤ (volume.restrict U)).toReal ≤ b := by
    by_cases hm : AEStronglyMeasurable g (volume.restrict U)
    · rw [eLpNorm_exponent_top hm]
      have hv := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict U)
        (ae_restrict_of_forall_mem hU.isOpen.measurableSet hg)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal hb)
    · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
      exact hb
  have hf := hfrac hU hne f L
  change Prelim.fracFullNorm L U (fun x ↦ (F x).toVec) ≤ ENNReal.ofReal
    (C * ((eLpNorm F ⊤ (volume.restrict U)).toReal + (3 : ℝ) ^ L * (eLpNorm P ⊤ (volume.restrict U)).toReal)) at hf
  refine hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
  exact add_le_add (hess F hA fun x hx ↦ (h x hx).1)
    (mul_le_mul_of_nonneg_left (hess P hB hlim) (by positivity))

/-- The product rule controls the scaled fractional norm by the product of the
two scaled value-and-derivative bounds. Derivatives are measured on Euclidean
unit vectors. This is the smooth estimate used in the proof of Lemma 7.1. -/
theorem exists_fracFullNorm_clm_apply_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)}, IsOpenBoundedConvexDomain U →
      U.Nonempty → ∀ (L : ℤ) (K : Vec d → HilbertVec d →L[ℝ] HilbertVec d)
      (v : Vec d → HilbertVec d), ContDiff ℝ 1 K → ContDiff ℝ 1 v →
      ∀ a₀ a₁ b₀ b₁ : ℝ, 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ b₀ → 0 ≤ b₁ →
      (∀ x ∈ U, ‖K x‖ ≤ a₀ ∧ ∀ u, ‖fderiv ℝ K x u‖ ≤ a₁ * euclideanNorm u) →
      (∀ x ∈ U, ‖v x‖ ≤ b₀ ∧ ∀ u, ‖fderiv ℝ v x u‖ ≤ b₁ * euclideanNorm u) →
      Prelim.fracFullNorm L U (fun x ↦ (K x (v x)).toVec) ≤ ENNReal.ofReal
        (C * ((a₀ + (3 : ℝ) ^ L * a₁) * (b₀ + (3 : ℝ) ^ L * b₁))) := by
  obtain ⟨C, hC, hsmooth⟩ := exists_smooth_fracFullNorm_le d
  refine ⟨C, hC, ?_⟩
  intro U hU hne L K v hK hv a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ hKa hvb
  let F (x : Vec d) := K x (v x)
  have hF : ContDiff ℝ 1 F := hK.clm_apply hv
  have hbound (x : Vec d) (hx : x ∈ U) :
      ‖F x‖ ≤ a₀ * b₀ ∧
        ∀ u, ‖fderiv ℝ F x u‖ ≤ (a₀ * b₁ + a₁ * b₀) * euclideanNorm u := by
    have hKx := hKa x hx
    have hvx := hvb x hx
    refine ⟨((K x).le_opNorm _).trans (mul_le_mul hKx.1 hvx.1 (norm_nonneg _) ha₀), ?_⟩
    intro u
    dsimp [F]
    rw [fderiv_clm_apply (hK.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]
    change ‖K x (fderiv ℝ v x u) + (fderiv ℝ K x u) (v x)‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add
      (((K x).le_opNorm _).trans (mul_le_mul hKx.1 (hvx.2 u) (norm_nonneg _) ha₀))
      (((fderiv ℝ K x u).le_opNorm _).trans
        (mul_le_mul (hKx.2 u) hvx.1 (norm_nonneg _) (mul_nonneg ha₁ (euclideanNorm_nonneg _))))).trans_eq (by ring))
  refine (hsmooth hU hne L F hF (by positivity) (by positivity) hbound).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hcross : 0 ≤ ((3 : ℝ) ^ L) ^ 2 * a₁ * b₁ := by positivity
  nlinarith only [hcross]

end AZCondensed.Local
