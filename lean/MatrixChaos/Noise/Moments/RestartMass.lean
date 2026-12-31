module

public import MatrixChaos.Noise.Moments.Energy
public import MatrixChaos.Separable.Restart.Noise
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Common.FieldLaw.Field
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Common.Euler.MomentsQ.Increment
public import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! The subcritical mass bound transported to the spatial scale of a restarted band. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The band has an (L^q) mass bound on a translated and rescaled copy of a fixed
bounded test set, uniformly in the split time and center. -/
theorem exists_eLpNorm_noiseBandMass_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0) (hE : IsJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (hsub : energyExponent d σS2 β * q < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ B : ℝ≥0, ∀ (s u : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d))
      (ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsJointVersion (Separable.isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk).1) β ER →
      let Y (ω : Ω) := ∫ x in (fun x => Real.exp (s : ℝ) • (x - x₀)) ⁻¹' A,
        frobNorm (ER u ω (Real.exp (s : ℝ) • x)) ^ 2
      MemLp Y (ENNReal.ofReal q) P ∧ eLpNorm Y (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (Real.exp (-(d : ℝ) * s + tensorC σS2 σΩ2 * β ^ 2 * u)) * B := by
  obtain ⟨B, hB⟩ := exists_eLpNorm_noiseEnergyMass_le hd hS hΩ hk hβ hE hq hq' hsub hA hAb
  refine ⟨B, fun s u x₀ ER hER => ?_⟩
  let k := SatisfiesK2.satisfiesK1 hd hk
  let C := Real.exp (s : ℝ)
  let V := EuclideanSpace ℝ (Fin d)
  let W (ω : Ω) (z : V) := ER u ω (C • (x₀ + Real.exp (-(s : ℝ)) • z))
  have hW : Measurable (Function.uncurry W) :=
    (hER.1 u).comp (f := fun z : Ω × V => (z.1, C • (x₀ + Real.exp (-(s : ℝ)) • z.2)))
      (by fun_prop)
  have hmE : Measurable (fun ω z => E u ω z) :=
    .of_eval fun z => (hE.1 u).comp measurable_prodMk_right
  have hmW : Measurable W := .of_eval fun z => hW.comp measurable_prodMk_right
  have hId : IdentDistrib W (fun ω z => E u ω z) P P := by
    refine identDistrib_of_fdd hmW.aemeasurable hmE.aemeasurable (fun T => ?_)
    have hm : Measurable (fun U : (ℝ≥0 × V → Matrix (Fin d) (Fin d) ℝ) =>
        fun z : T => U (u, z.1)) := .of_eval fun z => measurable_pi_apply (u, z.1)
    have H := (Separable.identDistrib_sepChaos_restart_center hX k β s x₀).comp hm
    refine (IdentDistrib.of_ae_eq H.aemeasurable_fst ?_).symm.trans
      (H.trans (IdentDistrib.of_ae_eq H.aemeasurable_snd ?_))
    · filter_upwards [ae_all_iff.2 fun z : T => hER.2 u (C • (x₀ + Real.exp (-(s : ℝ)) • z.1))]
        with ω hω
      exact funext fun z => (hω z).symm
    · filter_upwards [ae_all_iff.2 fun z : T => hE.2 u z.1] with ω hω
      exact funext fun z => (hω z).symm
  let : StandardBorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
  have hlaw := identDistrib_integral_field hW (hE.1 u) hId (volume.restrict A)
    (k := fun z : V × Matrix (Fin d) (Fin d) ℝ => frobNorm z.2 ^ 2)
    ((by simpa only [Real.rpow_two] using (continuous_frobNorm_rpow (d := d) (q := 2)
      (by norm_num)).measurable : Measurable fun M : Matrix (Fin d) (Fin d) ℝ =>
        frobNorm M ^ 2).comp measurable_snd)
  let f (ω : Ω) := ∫ z in A, frobNorm (W ω z) ^ 2
  have hf : MemLp f (ENNReal.ofReal q) P := hlaw.memLp_iff.2 (hB u).1
  let J := Real.exp (-(d : ℝ) * s)
  have hy (ω : Ω) :
      (∫ x in (fun x => C • (x - x₀)) ⁻¹' A, frobNorm (ER u ω (C • x)) ^ 2) =
        J * f ω := by
    let g (z : V) := A.indicator (fun z => frobNorm (W ω z) ^ 2) z
    have hg (x : V) : ((fun x => C • (x - x₀)) ⁻¹' A).indicator
        (fun x => frobNorm (ER u ω (C • x)) ^ 2) x = g (C • (x - x₀)) := by
      have hx : Real.exp (-(s : ℝ)) • (C • (x - x₀)) = x - x₀ := by
        rw [smul_smul, show C = Real.exp (s : ℝ) from rfl, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_smul]
      by_cases h : C • (x - x₀) ∈ A
      · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ (fun x => C • (x - x₀)) ⁻¹' A from h),
          g, W, hx, add_sub_cancel]
      · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ (fun x => C • (x - x₀)) ⁻¹' A from h), g]
    rw [← integral_indicator (hA.preimage (by fun_prop : Measurable fun x : V => C • (x - x₀))),
      show ((fun x => C • (x - x₀)) ⁻¹' A).indicator
        (fun x => frobNorm (ER u ω (C • x)) ^ 2) = fun x => g (C • (x - x₀)) from funext hg]
    simp_rw [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun x => g (C • x)) (-x₀),
      Measure.integral_comp_smul_of_nonneg volume g C (hR := Real.exp_nonneg _),
      finrank_euclideanSpace_fin]
    dsimp only [C, J, f, g]
    rw [← Real.exp_nat_mul, ← Real.exp_neg, neg_mul, smul_eq_mul, integral_indicator hA]
  let Y (ω : Ω) := ∫ x in (fun x => C • (x - x₀)) ⁻¹' A, frobNorm (ER u ω (C • x)) ^ 2
  change MemLp Y (ENNReal.ofReal q) P ∧ eLpNorm Y (ENNReal.ofReal q) P ≤ _
  rw [show Y = fun ω => J * f ω from funext hy]
  refine ⟨hf.const_mul J, ?_⟩
  change eLpNorm (J • f) (ENNReal.ofReal q) P ≤ _
  rw [eLpNorm_const_smul, hlaw.eLpNorm_eq, ← ofReal_norm,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB u).2 bot_le

end MatrixChaos.Noise
