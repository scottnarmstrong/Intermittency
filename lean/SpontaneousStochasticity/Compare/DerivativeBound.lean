module

public import SpontaneousStochasticity.Compare.DerivativeExtraction
public import SpontaneousStochasticity.Compare.DifferenceMoments

/-! # The spatial derivative estimate for the comparison gradient -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Homogenization.Book.Ch02 Grad MeasureTheory Filter EuclideanProjection
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_quotient_const_add (hP : ShellLaw d gamma cstar P)
    (y : Vec d) (δ : ℝ) (e : HilbertVec d) (F : ShellGradientL2 P) :
    comparisonDifferenceQuotient hP y δ (Lp.const 2 P.toMeasure e + F) =
      comparisonDifferenceQuotient hP y δ F := by
  let c : ShellGradientL2 P := Lp.const 2 P.toMeasure e
  have hc : comparisonPullback hP y c = c := by
    apply Lp.ext
    have he := Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e)
    filter_upwards [ae_comparisonPullback hP y c, he,
      (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp he] with j h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  change δ⁻¹ • (comparisonPullback hP y (c + F) - (c + F)) = _
  rw [map_add, hc, add_sub_add_left_eq_sub]
  rfl

private theorem comparison_hessian_moment (Z : Fin d → ShellGradientL2 P) {M : ℝ≥0}
    (hZ : ∀ i, eLpNorm (⇑(Z i)) 32 P.toMeasure ≤ M) :
    eLpNorm (fun j => matrixFrobeniusNorm (fun k i => Z i j k : Mat d)) 32 P.toMeasure ≤
      (d : ℝ≥0∞) ^ 2 * M := by
  let X (j : ShellSequence d) := matrixFrobeniusNorm (fun k i => Z i j k : Mat d)
  let Y (j : ShellSequence d) := ∑ _k : Fin d, ∑ i : Fin d, ‖Z i j‖
  have hm : Measurable X := by
    unfold X matrixFrobeniusNorm matrixFrobeniusNormSq
    have hc (i k : Fin d) : Measurable (fun j => Z i j k) :=
      ((continuous_apply k).comp (HilbertVec.continuousLinearEquivVec d).continuous).measurable.comp
        (Lp.stronglyMeasurable (Z i)).measurable
    exact (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
      (hc i k).pow_const _).sqrt
  have hXY (j : ShellSequence d) : ‖X j‖ ≤ Y j := by
    have hn : 0 ≤ X j := matrixFrobeniusNorm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (matrixFrobeniusNorm_le_sum_abs_entries _).trans
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => HilbertVec.abs_apply_le_norm _ _)
  have h1 : (1 : ℝ≥0∞) ≤ 32 := by norm_num
  have hin (k : Fin d) : eLpNorm (fun j => ∑ i : Fin d, ‖Z i j‖) 32 P.toMeasure ≤
      ∑ i : Fin d, eLpNorm (⇑(Z i)) 32 P.toMeasure := by
    have he : (fun j => ∑ i : Fin d, ‖Z i j‖) = ∑ i : Fin d, fun j => ‖Z i j‖ := by
      funext j
      rw [Finset.sum_apply]
    rw [he]
    exact (eLpNorm_sum_le h1).trans_eq (Finset.sum_congr rfl fun i _ =>
      eLpNorm_norm _ (Lp.aestronglyMeasurable (Z i)))
  have ht : eLpNorm Y 32 P.toMeasure ≤ ∑ k : Fin d, ∑ i : Fin d, eLpNorm (⇑(Z i)) 32 P.toMeasure := by
    have he : Y = ∑ _k : Fin d, fun j => ∑ i : Fin d, ‖Z i j‖ := by
      funext j
      rw [Finset.sum_apply]
    rw [he]
    exact (eLpNorm_sum_le h1).trans (Finset.sum_le_sum fun k _ => hin k)
  refine (eLpNorm_mono_real hm.aestronglyMeasurable hXY).trans (ht.trans ?_)
  refine (Finset.sum_le_sum fun _k _ => Finset.sum_le_sum fun i _ => hZ i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]

/-- Comparison gradients have a stationary spatial weak derivative with
the order-32 moment and the scale stated in item (ii). The hypotheses
are l.stationary.riesz (Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm)
and `l.stationary.riesz` (euclidean) (Riesz.euclideanGradientProjectionLpNorm_le_norm64). -/
theorem comparisonGradient_derivative_bound_cond
    (hProjection : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (_hd : 2 ≤ d) (_hP : ShellLaw d gamma cstar P) {p : ℝ}, 2 ≤ p →
      ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
        let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
          eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
            eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
        MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
          eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
            C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure)
    (hEuclidean : ∀ {d : ℕ} (hd : 2 ≤ d) {p : ℝ}, 2 ≤ p → p ≤ 64 →
      (⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
        eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
          eLpNorm (⇑f.1) (ENNReal.ofReal p) volume) ≤ ‖euclideanGradientProjection64 hd‖ₑ)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (sign : ℝ) (hs : |sign| = 1) (e : Vec d), vecNorm e = 1 →
              let G := comparisonGradient hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
              ∃ Z : Fin d → ShellGradientL2 P,
                (∀ᵐ j ∂P.toMeasure, ∀ (i k : Fin d) (N : ℕ+),
                  HasWeakPartialDerivOn (triadicCube d N) i
                    (fun x => shellRealization (⇑G) j x k) (fun x => shellRealization (⇑(Z i)) j x k)) ∧
                eLpNorm (fun j => matrixFrobeniusNorm (fun k i => Z i j k : Mat d)) 32 P.toMeasure ≤
                  ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))) := by
  obtain ⟨g0, C0, hg0, hg032, hC0, hb⟩ :=
    comparisonCorrector_difference_eLpNorm_le_cond hProjection hEuclidean d cstar hcstar hd
      hL hpsi hzero
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨g0, (d : ℝ) ^ 2 * C0, hg0, hg032, by positivity, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter sign hs e he G
  let M : ℝ := C0 * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))
  let F := comparisonCorrector hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
  have h (i : Fin d) := exists_comparison_spatial_derivative hP G i
    (r := (3 : ℝ) ^ (m + h0) / 2) (by positivity) (Real.toNNReal M)
    (fun δ hδ hδr => by
      change eLpNorm (⇑(comparisonDifferenceQuotient hP (δ • basisVec i) δ
        (Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F))) 32 P.toMeasure ≤ _
      rw [comparison_quotient_const_add]
      exact hb gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 hh hquarter sign hs e he i δ hδ hδr)
  choose Z _ hZ hderiv using h
  refine ⟨Z, ae_all_iff.mpr hderiv, (comparison_hessian_moment Z hZ).trans_eq ?_⟩
  rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  dsimp only [M]
  congr 1
  ring

end SpontaneousStochasticity.Compare
