module

public import SpontaneousStochasticity.Interfaces.Reversal
import SpontaneousStochasticity.Reversal.WeakMoments
import SpontaneousStochasticity.AnnealedMoments.Displacement
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Transfer of the annealed radial moment to the inviscid law -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The selected sign acts measurably on the sign-invariant sample subtype. -/
theorem measurable_reversalSignedSample {d : ℕ} {A : Set (ShellSequence d)}
    (hA : SignInvariant A) (negative : Bool) :
    Measurable (Interfaces.Reversal.reversalSignedSample hA negative) := by
  cases negative
  · exact measurable_id
  · exact (ShellField.measurable_negateSequence.comp measurable_subtype_coe).subtype_mk

private noncomputable def reversalViscosity (n : ℕ) : {v : ℝ // 0 < v} :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

private theorem reversalViscosity_tendsto :
    Tendsto (fun n => (reversalViscosity n).1) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The annealed radial bound in sections/09-fixed-time.tex:321 at every stated order.
Weak convergence suffices by Portmanteau and Fatou's lemma. -/
theorem limitAnnealedRadialMoment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (negative : Bool) (t : ℝ≥0), 0 < t → ∀ (p : ℝ), 1 ≤ p →
              p ≤ c * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) →
              let law := fun j : A => (L (Interfaces.Reversal.reversalSignedSample hL.1 negative j) 0).toMeasure
              (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (euclideanNorm (w t)) ^ (2 * p) ∂(law j) ∂μ) ^
                (2 * p)⁻¹ ≤
                ENNReal.ofReal (C * Real.sqrt p * inviscidSpreadingLength hg hcstar t) := by
  obtain ⟨c, C, g0, hc, hC, hg0, hmom⟩ :=
    AnnealedMoments.viscous_annealed_displacement_moment d hd cstar hcstar
  refine ⟨⟨g0, hg0⟩, c, C, hc, hC, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL μ negative t ht p hp hpr law
  let s := Interfaces.Reversal.reversalSignedSample hL.1 negative
  let a : A → OmegaReg d gamma := fun j => ⟨(s j).1, hAreg (s j).2⟩
  let F (n : ℕ) (j : A) := viscous (a j) (reversalViscosity n)
  have he (j : A) : a j = if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩
        else ⟨j.1, hAreg j.2⟩ := by cases negative <;> rfl
  have ha : Measurable a :=
    (measurable_subtype_coe.comp (measurable_reversalSignedSample hL.1 negative)).subtype_mk
  have hF (n : ℕ) : @Measurable _ _ inferInstance (borel (PathLaw d)) (fun j => F n j 0) := by
    have hu (j : A) : F n j = Viscous.livePathLawFor hd hg (a j) (reversalViscosity n) :=
      Viscous.isViscousPathFamily_unique hd (hV (a j) (reversalViscosity n))
        (Viscous.livePathLawFor_isViscousPathFamily hd hg (a j) (reversalViscosity n))
    simp_rw [hu]
    exact (Viscous.measurable_uncurry_viscousPathLaw hd hg (reversalViscosity n)).comp
      (ha.prodMk measurable_const)
  have hlim (j : A) : Tendsto (fun n => F n j 0) atTop (𝓝 (L (s j) 0)) :=
    tendsto_reversal_viscousPathLaw hL (s j) 0 reversalViscosity_tendsto
  let f (w : ContinuousPath (Vec d)) := euclideanNorm (w t) ^ (2 * p)
  have hpower : 0 ≤ 2 * p := by positivity
  have hf : Continuous f :=
    (AnnealedMoments.continuous_annealed_displacement t).rpow_const (fun _ => Or.inr hpower)
  have hf0 : 0 ≤ f := fun w => Real.rpow_nonneg (euclideanNorm_nonneg (w t)) _
  let M (n : ℕ) := ∫⁻ j, ∫⁻ w, ENNReal.ofReal (f w) ∂(F n j 0).toMeasure ∂μ
  let B (r : ℝ) := ENNReal.ofReal (C * Real.sqrt p * r)
  have hle (n : ℕ) : M n ^ (2 * p)⁻¹ ≤ B (intrinsicScale (reversalViscosity n).1 cstar gamma t) := by
    have hFn (j : A) : IsViscousPathFamily hg
        (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩)
          (reversalViscosity n) (F n j) := he j ▸ hV (a j) (reversalViscosity n)
    simpa only [one_div] using
      hmom gamma hgamma P hP (reversalViscosity n) hL.2.1 hL.2.2.1 hAreg negative (F n) hFn t ht p hp hpr
  have h2p : 0 < 2 * p := by positivity
  have hMle (n : ℕ) : M n ≤ B (intrinsicScale (reversalViscosity n).1 cstar gamma t) ^ (2 * p) :=
    (ENNReal.rpow_inv_le_iff h2p).1 (hle n)
  have hB : Continuous (fun r => B r ^ (2 * p)) :=
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hBl := (hB.tendsto _).comp ((tendsto_reversal_intrinsicScale t hg hcstar).comp reversalViscosity_tendsto)
  apply (ENNReal.rpow_inv_le_iff h2p).2
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg _) hpower]
  exact (reversal_lintegral_le_liminf μ hF hlim hf hf0).trans
    ((liminf_le_liminf (Eventually.of_forall hMle)).trans (hBl.liminf_eq.le))

end SpontaneousStochasticity.Reversal
