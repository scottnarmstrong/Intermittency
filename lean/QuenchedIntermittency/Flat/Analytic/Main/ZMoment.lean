module

public import QuenchedIntermittency.Flat.Analytic.Main.AffineMoment
public import QuenchedIntermittency.Flat.Analytic.Main.DefectMoment
public import IntermittentField.Inviscid.PreA.Parameters
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Inviscid.PreA.MomentsE
import SpontaneousStochasticity.Shell.Actions
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatD_Z

/-! # The uniform first moment in Proposition 9.2(a)

Fatou's lemma passes the uniform bound on the viscosity sequence to the
lower limit. The countable set of tests plays no role in the bound itself.
-/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d] {γ cstar : ℝ}

/-- The nonnegative variable in (e.flat.Z) is measurable. -/
theorem qiflatD_measurable_Z (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 α varsigma : ℝ) (kC L : ℕ)
    {S : Set (Fin d → qiLittleHolder d)} (hS : S.Countable) :
    Measurable (qiflatD_Z M hP ν C1 α varsigma kC L S) := by
  have hX := Measurable.of_discrete (α := ℕ) (f := fun n ↦
    ENNReal.ofReal ((3 : ℝ) ^ ((1 - α) * (n : ℝ) / 2)))
  exact (((ivpre_measurable_R M ν).ennreal_ofReal.add
    (qiflatD_measurable_defect ν (Annealed.sigmaBar _ _).2 S hS)).add
    (hX.comp (ivpre_measurable_X M hP ν C1 α kC))).add
    ((Finset.measurable_sum _ fun i _ ↦ qiflatD_measurable_affineError ν L i).const_mul _)

/-- The good-viscosity test controls each term used in Steps 1, 3 and 6. -/
theorem qiflatD_Z_controls (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 α varsigma : ℝ) (kC L : ℕ)
    (S : Set (Fin d → qiLittleHolder d)) (ω : ℤ → ShellField d) {lam : ℝ}
    (h : qiflatD_Z M hP ν C1 α varsigma kC L S ω ≤ ENNReal.ofReal lam) :
    let s := (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ)
    let a := coeffField ν.1 0 ω
    ivpre_R M ν ω ≤ lam ∧
    qiflatS1_E S s (Annealed.sigmaBar _ _).2 a
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ≤ ENNReal.ofReal lam ∧
    (3 : ℝ) ^ ((1 - α) * (ivpre_X M hP ν C1 α kC ω : ℝ) / 2) ≤ lam ∧
    ENNReal.ofReal ((3 : ℝ) ^ (varsigma * (L : ℝ))) * ∑ i, qiflatD_affineError ν L ω i ≤
      ENNReal.ofReal lam := by
  intro s a
  unfold qiflatD_Z at h
  have hR : ENNReal.ofReal (ivpre_R M ν ω) ≤ ENNReal.ofReal lam :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans h))
  have hl : 0 ≤ lam := (ENNReal.ofReal_pos.1 (lt_of_lt_of_le
    (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (ivpre_one_le_R M ν ω))) hR)).le
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hl).1 hR,
    le_add_self.trans (le_self_add.trans (le_self_add.trans h)),
    (ENNReal.ofReal_le_ofReal_iff hl).1 (le_add_self.trans (le_self_add.trans h)),
    le_add_self.trans h⟩

private theorem qiflatD_lintegral_le_one_add_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂μ) ≤ 1 + ∫⁻ ω, f ω ^ (16 : ℝ) ∂μ := by
  have he : (∫⁻ ω, 1 + f ω ^ (16 : ℝ) ∂μ) = 1 + ∫⁻ ω, f ω ^ (16 : ℝ) ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [← he]
  refine lintegral_mono fun ω ↦ ?_
  rcases le_or_gt (f ω) 1 with h | h
  · exact h.trans le_self_add
  · exact ((ENNReal.rpow_one _).symm.le.trans
      (ENNReal.rpow_le_rpow_of_exponent_le h.le (by norm_num))).trans le_add_self

/-- The estimates in Proposition 9.2(a), at the separation-depth parameters
of the *intermittent field* moment theorem. The bound is uniform over all positive viscosities, the
removed-shell depth and the countable tests. -/
theorem qiflatD_Z_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (C1 : ℝ) (hC1 : 2 ≤ C1) (kC : ℕ) (hkC : 11 ≤ kC) :
    ∃ (varsigma : ℝ), varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
      ∀ (S : Set (Fin d → qiLittleHolder d)), S.Countable → S ⊆ qiflatS1_ball d →
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (L : ℕ),
      let hP := ivbridge_shellLaw M hM hcstar
      let Z := fun n ↦ qiflatD_Z M hP (ν n) C1 (ivpre_alpha Creg γ) varsigma kC L S
      Measurable (fun ω ↦ liminf (fun n ↦ Z n ω) atTop) ∧
      (∀ n, (∫⁻ ω, Z n ω ∂M.P.toMeasure) ≤ B) ∧
      (∫⁻ ω, liminf (fun n ↦ Z n ω) atTop ∂M.P.toMeasure) ≤ B := by
  obtain ⟨varsigma, hv, C, γD, hC, hγD, HD⟩ := qiflatD_affineError_moment d cstar hcstar
  obtain ⟨Ctail, hCt, H⟩ := ivpre_moments_E d cstar hcstar C1 hC1 kC hkC
  refine ⟨varsigma, hv, Ctail, hCt, fun Creg hCr ↦ ?_⟩
  obtain ⟨γP, hγP, _, _, HP⟩ := H Creg hCr
  refine ⟨min γD γP, lt_min hγD hγP, ?_⟩
  intro γ hγ hsmall
  obtain ⟨hα, HB⟩ := HP γ hγ (hsmall.trans (min_le_right _ _))
  obtain ⟨B, _, hB, _, HB⟩ := HB 1
  let A := (d : ℝ≥0∞) * ENNReal.ofReal C
  refine ⟨B + (1 + B) + B + A, by finiteness, ?_⟩
  intro M hM hrot S hSm hS ν L hP Z
  let μ := M.P.toMeasure
  have hm n := qiflatD_measurable_Z M hP (ν n) C1 (ivpre_alpha Creg γ) varsigma kC L hSm
  have HZ (n : ℕ) : (∫⁻ ω, Z n ω ∂μ) ≤ B + (1 + B) + B + A := by
    let v := ν n
    let α := ivpre_alpha Creg γ
    let X := ivpre_X M hP v C1 α kC
    let R := fun ω ↦ ENNReal.ofReal (ivpre_R M v ω)
    let E := fun ω ↦ ivpre_E M v (ShellField.negateSequence ω)
    let D := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ ((1 - α) * (X ω : ℝ) / 2))
    let J := fun ω : ℤ → ShellField d ↦ ∑ i, qiflatD_affineError v L ω i
    let r : ℝ := (3 : ℝ) ^ (varsigma * (L : ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hJ : (∫⁻ ω, J ω ∂μ) ≤ d * ENNReal.ofReal (C * r⁻¹) := by
      rw [lintegral_finsetSum _ (fun i _ ↦ qiflatD_measurable_affineError v L i)]
      calc
        _ ≤ ∑ _i : Fin d, ENNReal.ofReal (C * r⁻¹) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← neg_mul]
          exact HD γ hγ (hsmall.trans (min_le_left _ _)) M hM v L i
        _ = _ := by simp
    obtain ⟨hBv, _⟩ := HB M hM hrot v
    rw [show (fun ω ↦ R ω ^ (1 : ℝ)) = R from funext fun _ ↦ ENNReal.rpow_one _] at hBv
    have hR : (∫⁻ ω, R ω ∂μ) ≤ B := le_self_add.trans (le_self_add.trans (le_self_add.trans hBv))
    have hE : (∫⁻ ω, E ω ∂μ) ≤ 1 + B := by
      refine (qiflatD_lintegral_le_one_add_moment E).trans (add_le_add_right ?_ _)
      change (∫⁻ ω, (ivpre_E M v (ShellField.negateSequence ω)) ^ (16 : ℝ) ∂μ) ≤ B
      rw [(SpontaneousStochasticity.Shell.measurePreserving_negate hP).lintegral_comp
        ((ivpre_measurable_E M v).pow_const _)]
      exact le_add_self.trans (le_self_add.trans (le_self_add.trans hBv))
    have hD : (∫⁻ ω, D ω ∂μ) ≤ B := by
      refine (lintegral_mono (g := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (4 * (1 - α) * (X ω : ℝ))))
        (fun ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))).trans
        (le_add_self.trans (le_self_add.trans hBv))
      have hn : 0 ≤ (1 - α) * (X ω : ℝ) := mul_nonneg (sub_nonneg.2 hα.2.le) (Nat.cast_nonneg _)
      linarith only [hn]
    have hremove : (∫⁻ ω, ENNReal.ofReal r * J ω ∂μ) ≤ A := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ qiflatD_measurable_affineError v L i)]
      refine (mul_le_mul_right hJ _).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul hr.le, show r * (C * r⁻¹) = C by field_simp]
    obtain ⟨hregm, hfull, _⟩ := ivbridge_regEvent_properties M hM hcstar
    refine (lintegral_mono_ae (g := fun ω ↦ R ω + E ω + D ω + ENNReal.ofReal r * J ω) ?_).trans ?_
    · filter_upwards [(mem_ae_iff_prob_eq_one hregm).2 hfull] with ω hω
      exact add_le_add_left (add_le_add_left
        (add_le_add_right (qiflatD_defect_le_localizedError M v hω hS) _) _) _
    · have hRm := (ivpre_measurable_R M v).ennreal_ofReal
      have hEm := (ivpre_measurable_E M v).comp ShellField.measurable_negateSequence
      have hDm : Measurable D := (Measurable.of_discrete (α := ℕ)
        (f := fun n ↦ ENNReal.ofReal ((3 : ℝ) ^ ((1 - α) * (n : ℝ) / 2)))).comp
          (ivpre_measurable_X M hP v C1 α kC)
      change Measurable R at hRm
      change Measurable E at hEm
      have hRE := lintegral_add_left (μ := μ) hRm E
      have hRED := lintegral_add_left (μ := μ) (hRm.add hEm) D
      have hsum := lintegral_add_left (μ := μ) ((hRm.add hEm).add hDm)
        (fun ω ↦ ENNReal.ofReal r * J ω)
      simp only [Pi.add_apply] at hRED hsum
      rw [hsum, hRED, hRE]
      exact add_le_add (add_le_add (add_le_add hR hE) hD) hremove
  exact ⟨Measurable.liminf hm, HZ, (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (.of_forall HZ))⟩

end QuenchedIntermittency.Flat
