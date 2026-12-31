module

public import SpontaneousStochasticity.Chain.Parameters
public import SpontaneousStochasticity.Chain.StoppingChain
public import SpontaneousStochasticity.Frozen.Defs.AnnealedPathLaw
import SpontaneousStochasticity.AnnealedMoments.Tail

/-! # The finite-viscosity annealed displacement bound -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MarkovProcess MeasureTheory
open Localexit
open scoped ENNReal NNReal

/-- Evaluating the annealed law on a measurable set averages its quenched probabilities. -/
theorem chain_annealed_apply {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {S : Set (ContinuousPath (Vec d))} (hS : MeasurableSet S) :
    (annealedPathLaw P hA hfull L hL).toMeasure S =
      ∫⁻ j : A, (L j 0).toMeasure S ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  let f : ContinuousPath (Vec d) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  calc
    _ = ∫⁻ w, f w ∂(annealedPathLaw P hA hfull L hL).toMeasure :=
      (lintegral_indicator_one hS).symm
    _ = ∫⁻ j : A, (∫⁻ w, f w ∂(L j 0).toMeasure)
        ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) :=
      AnnealedMoments.lintegral_annealedPathLaw P hA hfull hL hf
    _ = _ := lintegral_congr fun _ => lintegral_indicator_one hS

private theorem chain_cost_arithmetic (delta₁ delta₂ p₀ b₀ : ℝ)
    (hδ₁ : 0 < delta₁) (hδ₂ : 0 < delta₂) (hp : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hb : 0 < b₀)
    (s : ℝ) (hs : b₀ ≤ s) :
    let N := ⌊s / delta₂⌋₊
    let N' := ⌈s / delta₁⌉₊
    let C := (delta₂⁻¹ + b₀⁻¹) - Real.log p₀ * (delta₂⁻¹ + delta₁⁻¹ + b₀⁻¹)
    Real.exp (-C * s) ≤ Real.exp (-((N : ℝ) + 1)) * p₀ ^ (N + N') := by
  intro N N' C
  have hs₀ : 0 ≤ s := hb.le.trans hs
  have hN : (N : ℝ) ≤ s / delta₂ := Nat.floor_le (by positivity)
  have hN' : (N' : ℝ) ≤ s / delta₁ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hb' : (1 : ℝ) ≤ s / b₀ := (le_div_iff₀ hb).mpr (by rwa [one_mul])
  have hlog : Real.log p₀ ≤ 0 := (Real.log_neg hp.1 hp.2).le
  have hpow : p₀ ^ (N + N') = Real.exp (((N + N' : ℕ) : ℝ) * Real.log p₀) := by
    rw [Real.exp_nat_mul, Real.exp_log hp.1]
  rw [hpow, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add]
  have h₀ : (N : ℝ) + 1 ≤ (delta₂⁻¹ + b₀⁻¹) * s := by
    rw [add_mul, mul_comm delta₂⁻¹ s, mul_comm b₀⁻¹ s, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact add_le_add hN hb'
  have h₁ : (N : ℝ) + (N' : ℝ) ≤ (delta₂⁻¹ + delta₁⁻¹ + b₀⁻¹) * s := by
    rw [add_mul, add_mul, mul_comm delta₂⁻¹ s, mul_comm delta₁⁻¹ s, mul_comm b₀⁻¹ s,
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
    linarith only [hN, hN', hb']
  have h₂ := mul_le_mul_of_nonpos_right h₁ hlog
  dsimp only [C]
  nlinarith only [h₀, h₂]

/-- At every positive viscosity at most (D), the annealed lower bound holds
with constants chosen before the model and the viscosity. -/
theorem chainAnnealed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (C b₀ v δ₁ δ₂ p₀ : ℝ),
      0 < C ∧ 0 < b₀ ∧ 0 < v ∧ 0 < δ₁ ∧ δ₁ < δ₂ ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      b₀ = 2 * δ₂ + 8 * Real.sqrt d * δ₂ ∧ v = 1 / (16 * δ₂) ∧
        ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ g.1)
          {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d gamma cstar P),
        let gr : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans g.2.2⟩
        let D := Real.sqrt (cstar / gamma)
        ∀ (nu : {v : ℝ // 0 < v}), nu.1 ≤ D →
          ∀ (A : Set (ShellSequence d)) (hAr : A ⊆ OmegaReg d gamma)
            (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
            (L : A → Vec d → PathLaw d),
            (∀ j, IsViscousPathFamily gr ⟨j.1, hAr j.2⟩ nu (L j)) →
            ∀ (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
              (e : Vec d), euclideanNorm e = 1 →
                ∀ T : ℝ≥0, b₀ ≤ D * T →
                  let N := ⌊D * (T : ℝ) / δ₂⌋₊
                  let N' := ⌈D * (T : ℝ) / δ₁⌉₊
                  let q := ENNReal.ofReal (Real.exp (-((N : ℝ) + 1)) * p₀ ^ (N + N'))
                  ENNReal.ofReal (Real.exp (-C * D * T)) ≤ q ∧
                    q ≤ (annealedPathLaw P hA hfull L hMeas).toMeasure
                      (chainDirectionalEvent e T (v * D * T)) := by
  obtain ⟨g, δ₁, δ₂, p₀, hδ₁, hδ, hp, hparam⟩ := chainParameters d hd cstar hcstar
  have hδ₂ := hδ₁.trans hδ
  let b₀ := 2 * δ₂ + 8 * Real.sqrt d * δ₂
  let v := 1 / (16 * δ₂)
  let C := (δ₂⁻¹ + b₀⁻¹) - Real.log p₀ * (δ₂⁻¹ + δ₁⁻¹ + b₀⁻¹)
  have hb : 0 < b₀ := by dsimp only [b₀]; positivity
  have hpLog := Real.log_neg hp.1 hp.2
  have hC : 0 < C := by
    refine sub_pos.mpr (lt_of_lt_of_le ?_ (by positivity : 0 ≤ δ₂⁻¹ + b₀⁻¹))
    exact mul_neg_of_neg_of_pos hpLog (by positivity)
  refine ⟨g, C, b₀, v, δ₁, δ₂, p₀, hC, hb, by dsimp only [v]; positivity,
    hδ₁, hδ, hp, rfl, rfl, ?_⟩
  intro gamma hg P hP gr D nu hnu A hAr hA hfull L hL hMeas e he T hT N N' cost
  have hcost := chain_cost_arithmetic δ₁ δ₂ p₀ b₀ hδ₁ hδ₂ hp hb (D * T) hT
  refine ⟨ENNReal.ofReal_le_ofReal (by simpa only [C, mul_assoc] using hcost), ?_⟩
  let S := chainDirectionalEvent e T (v * D * T)
  let q := ENNReal.ofReal p₀ ^ (N + N')
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg.1)
  obtain ⟨E, hEr, hE, hmass, hgood⟩ := hparam hg hP nu hnu e he T hT
  let E' : Set A := ((↑) : A → ShellSequence d) ⁻¹' E
  have hE' : MeasurableSet E' := measurable_subtype_coe hE
  have hSq (j : A) (hj : j ∈ E') : q ≤ (L j 0).toMeasure S := by
    have hg' := hgood ⟨j.1, hj⟩ (L j) (hL j)
    obtain ⟨K, hMarkov⟩ := (hL j).1
    obtain ⟨hprob, hsub⟩ := chainStopping (L j) hMarkov D δ₁ δ₂ p₀ hD hδ₁ hδ₂
      e he T hT hg'
    exact hprob.trans (measure_mono hsub)
  have hmass' : ENNReal.ofReal (Real.exp (-((N : ℝ) + 1))) ≤ μ E' := by
    change _ ≤ P.toMeasure.comap ((↑) : A → ShellSequence d) E'
    rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
    have hEq : ((↑) : A → ShellSequence d) '' E' = E ∩ A := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    rw [hEq, Set.inter_comm, Measure.measure_inter_eq_of_ae ((mem_ae_iff_prob_eq_one hA).mpr hfull)]
    exact hmass
  rw [chain_annealed_apply P hA hfull hMeas (isClosed_chainDirectionalEvent _ _ _).measurableSet]
  dsimp only [cost]
  calc
    _ = ENNReal.ofReal (Real.exp (-((N : ℝ) + 1))) * q := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hp.1.le]
    _ ≤ μ E' * q := mul_le_mul' hmass' le_rfl
    _ = ∫⁻ j : A, E'.indicator (fun _ => q) j ∂μ := by
      rw [lintegral_indicator hE', lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono
      intro j
      by_cases hj : j ∈ E'
      · rw [Set.indicator_of_mem hj]
        exact hSq j hj
      · rw [Set.indicator_of_notMem hj]
        exact zero_le

end SpontaneousStochasticity.Chain
