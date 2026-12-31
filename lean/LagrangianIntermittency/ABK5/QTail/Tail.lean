module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Exports.LagrangianP2QTail
public import LagrangianIntermittency.ABK5.Translation.QEvent

/-!
# The tail of the complement of `Q`

The proof of ABK26 Proposition 5.2 bounds the probability that the good event `Q(y + □_n, ε)` fails by the
sum over the scales `L` of the site tails `P[B_L]`, each `≤ exp(-r 3^{5L/4})` with `r = c ε² γ⁻¹ |log γ|⁻⁶ / 2`
(`10:68`, `12:74`). This module reruns that union bound from Superdiffusion's public ingredients (the cover
`compl_qEvent_subset_iUnion_siteBadEventFive`, the site tails `measureReal_siteBadEventFive_le_v2` with the
moments `s5_error_moment_bound` and `s5_regularity_moment_bound_v2`, and the geometric sum
`tsum_exp_mul_three_pow_le`) and transports it from `y = 0` to every `y` by the translation invariance of the
law (`liabkloc_qEvent_translate`).
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open Homogenization MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem measurableSet_qEvent_aux (M : ABKModel d) (Creg Cinj : ℝ) (n : ℤ) (y : Vec d) (ep : ℝ) :
    MeasurableSet (qEvent M Creg Cinj n y ep) :=
  (measurableSet_goodCubeEvent M Creg n y ep).inter (measurableSet_largeScaleEvent M n y _)

/-- **The tail of `Qᶜ`** (ABK26 Proposition 5.2's proof; `10:68`). There are `γ₁` and `Creg₀`, depending on
`d, c*` only, such that for every `Creg ≥ Creg₀` and every threshold constant `CA > 0` there are `Cfl, c > 0`
with: for `γ ≤ γ₁`, `ε ∈ [Cfl √γ |log γ|^{7/2}, 1/4]`, every scale `n` and every centre `y`,
`P[Qᶜ] ≤ 2 exp(−c ε² γ⁻¹ |log γ|⁻⁶)`, where `Q = qEvent M Creg CA n y ε`.
The constants `Cfl, c` depend on `CA` (they must: `Q` shrinks to a null set as `CA → ∞`); `Creg` is
chosen before `CA`, and `Q` grows with `Creg`, so one may take `Creg` as the maximum of this `Creg₀` and any
other regularity constant. -/
theorem llqtail_package (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma1 Creg0 : ℝ, 0 < gamma1 ∧ 0 < Creg0 ∧ ∀ Creg : ℝ, Creg0 ≤ Creg → ∀ CA : ℝ, 0 < CA →
      ∃ Cfl c : ℝ, 0 < Cfl ∧ 0 < c ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma1 →
      ∀ ep : ℝ, ep ∈ Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) →
      ∀ (n : ℤ) (y : Vec d),
        (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M Creg CA n y ep)ᶜ ≤
          2 * ENNReal.ofReal (Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
            |Real.log M.gamma| ^ (-6 : ℤ)))) := by
  obtain ⟨gE, CE, hgE, hCE, hmomE⟩ := Algsuperdiff.Frozen.Section4.s5_error_moment_bound d cstar hcstar
  obtain ⟨gX, creg, CX, hgX, hcreg, hCX, hmomX⟩ :=
    Algsuperdiff.Frozen.Section4.s5_regularity_moment_bound_v2 d cstar hcstar
  refine ⟨min gE gX, CX, lt_min hgE hgX, hCX, fun Creg hCreg CA hCA => ?_⟩
  have hcS : 0 < siteTailConstV2 CE creg CA := siteTailConstV2_pos hCE hcreg hCA
  refine ⟨siteEpsLowerConstV2 d (siteTailConstV2 CE creg CA) CA 0 CE, siteTailConstV2 CE creg CA / 2,
    siteEpsLowerConstV2_pos d hCA hCE.le, half_pos hcS, ?_⟩
  intro M hcs hg ep hep n y
  set cS := siteTailConstV2 CE creg CA with hcSdef
  have hepPos := pos_of_epsLowerV2 M hCA hCE.le hep.1
  have hr := log_three_le_siteBadRateSqV2_of_epsLower M hcS hCA hCE.le hep.1
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hrpos : 0 < siteBadRateSqV2 M cS ep := hlog3.trans_le hr
  have hsite : ∀ L : ℕ, (Cutoff.cutoffSampleLaw M).toMeasure
      (siteBadEventFive M CX (siteThresholdConst CA) ep n L 0) ≤
      ENNReal.ofReal (Real.exp (-(siteBadRateSqV2 M cS ep * (3 : ℝ) ^ L))) := by
    intro L
    have h := measureReal_siteBadEventFive_le_v2 M hcS hCE hcreg hCX hCA hepPos hep.2
      (siteTailConstV2_le_error CE creg CA) (siteTailConstV2_le_range CE creg CA)
      (siteTailConstV2_le_regularity CE creg CA) (siteTailConstV2_le_shell CE creg CA)
      (two_exp_mul_sqrt_mul_rpow_le_of_epsLowerV2 M hCA hep.1)
      (hmomE M hcs (hg.trans (min_le_left _ _))) (hmomX M hcs (hg.trans (min_le_right _ _)))
      (one_le_siteMarkovExponentV2_of_epsLower M hcS hCA hCE.le hep.1) hr
      (one_le_siteThresholdConst_mul_of_epsLowerV2 M hCA hCE.le hep.1) n L 0
    have hpow : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ (sitePathExponent * (L : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := one_lt_sitePathExponent.le
      nlinarith only [this, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 ?_
    exact h.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hpow hrpos.le)))
  have hzero : (Cutoff.cutoffSampleLaw M).toMeasure
      (qEvent M CX CA n (0 : Vec d) ep)ᶜ ≤
      2 * ENNReal.ofReal (Real.exp (-(siteBadRateSqV2 M cS ep))) := by
    have hcover := compl_qEvent_subset_iUnion_siteBadEventFive M (Creg := CX) (Cinj := CA)
      (C0 := siteThresholdConst CA) n 0 (siteThresholdConst_pos hCA).le hepPos.le
      (siteThresholdConst_mul_geometric CA).le
    have h0 : rescaledLatticePoint n (0 : Fin d → ℤ) = 0 := by
      unfold rescaledLatticePoint
      funext j
      simp
    rw [h0] at hcover
    calc (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M CX CA n (0 : Vec d) ep)ᶜ
        ≤ (Cutoff.cutoffSampleLaw M).toMeasure
            (⋃ L : ℕ, siteBadEventFive M CX (siteThresholdConst CA) ep n L 0) := measure_mono hcover
      _ ≤ ∑' L : ℕ, (Cutoff.cutoffSampleLaw M).toMeasure
            (siteBadEventFive M CX (siteThresholdConst CA) ep n L 0) := measure_iUnion_le _
      _ ≤ ∑' L : ℕ, ENNReal.ofReal (Real.exp (-(siteBadRateSqV2 M cS ep * (3 : ℝ) ^ L))) :=
          ENNReal.tsum_le_tsum hsite
      _ = ENNReal.ofReal (∑' L : ℕ, Real.exp (-(siteBadRateSqV2 M cS ep * (3 : ℝ) ^ L))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
            (summable_exp_mul_three_pow hrpos)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(siteBadRateSqV2 M cS ep))) :=
          ENNReal.ofReal_le_ofReal (tsum_exp_mul_three_pow_le
            ((Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3)).trans (by linarith only [hr, hlog3]))
            hrpos)
      _ = 2 * ENNReal.ofReal (Real.exp (-(siteBadRateSqV2 M cS ep))) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp
  have hQ : (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M CX CA n y ep)ᶜ =
      (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M CX CA n (0 : Vec d) ep)ᶜ := by
    have hpre : (qEvent M CX CA n y ep)ᶜ =
        Cutoff.translateCutoffSample y ⁻¹' (qEvent M CX CA n (0 : Vec d) ep)ᶜ := by
      ext omega
      have := ABK5.liabkloc_qEvent_translate M CX CA n y 0 ep omega
      rw [add_zero] at this
      simp only [Set.mem_compl_iff, Set.mem_preimage, this]
    rw [hpre, ← Measure.map_apply (Cutoff.measurable_translateCutoffSample y)
      (measurableSet_qEvent_aux M CX CA n 0 ep).compl,
      Cutoff.map_translateCutoffSample_cutoffSampleLaw]
  have hmono : (qEvent M Creg CA n y ep)ᶜ ⊆ (qEvent M CX CA n y ep)ᶜ := by
    refine Set.compl_subset_compl.2 (Set.inter_subset_inter_left _ ?_)
    exact goodCubeEvent_mono M n y hCreg le_rfl
  refine (measure_mono hmono).trans ?_
  rw [hQ]
  refine hzero.trans (le_of_eq ?_)
  congr 2
  simp only [siteBadRateSqV2, siteMarkovExponentV2]
  ring_nf

/-- **Law invariance under `ω ↦ −ω`.** The reflected failure event of any measurable event has the same
probability: `P[{ω | −ω ∉ Q}] = P[Qᶜ]` (the second half of *Lagrangian intermittency*'s `Q`-conditions at
`±ω`, `10:68`). -/
theorem llqtail_neg (M : ABKModel d) (Creg CA : ℝ) (n : ℤ) (y : Vec d) (ep : ℝ) :
    (Cutoff.cutoffSampleLaw M).toMeasure
        {omega | Cutoff.negateCutoffSample omega ∉ qEvent M Creg CA n y ep} =
      (Cutoff.cutoffSampleLaw M).toMeasure (qEvent M Creg CA n y ep)ᶜ := by
  have := Measure.map_apply (Cutoff.measurable_negateCutoffSample (d := d))
    (measurableSet_qEvent_aux M Creg CA n y ep).compl (μ := (Cutoff.cutoffSampleLaw M).toMeasure)
  rw [Cutoff.map_negateCutoffSample_cutoffSampleLaw] at this
  exact this.symm

end LagrangianIntermittency
