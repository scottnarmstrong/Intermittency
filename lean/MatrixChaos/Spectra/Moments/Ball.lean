module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Energy.Bands.Ball
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The integer-time ball moments of the determinant-normalized flow (Lemma 12.6(i)). -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

open Energy

universe uLaw

variable {d : ℕ}

private theorem energyLimit_momentRate_eq (hd : 2 ≤ d) [NeZero d]
    (σS2 σΩ2 β p : ℝ) :
    momentRate d hd (energyExponent d σS2 β) p =
      β ^ 2 * tensorAExp d σS2 σΩ2 p + β ^ 2 * tensorH σS2 σΩ2 / 2 * p := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd2 : (0 : ℝ) < d + 2 := by linarith
  have hdm : (0 : ℝ) < d - 1 := sub_pos.mpr hd1
  unfold momentRate qrDrift spectraK energyExponent tensorAExp tensorA tensorB tensorH tensorC
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  field_simp
  ring

/-- The ball supremum of a spatially continuous random field is measurable. -/
theorem energyLimit_ballSup_measurable {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hm : ∀ y, Measurable fun ω => F ω y) (hc : ∀ ω, Continuous (F ω))
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable fun ω => bandsBallSup (F ω) x ρ := by
  have : Nonempty (Metric.ball x ρ) := ⟨⟨x, Metric.mem_ball_self hρ⟩⟩
  let z := TopologicalSpace.denseSeq (Metric.ball x ρ)
  have he (ω : Ω) : bandsBallSup (F ω) x ρ = ⨆ j, F ω (z j) := by
    rw [bandsBallSup, ← iSup_subtype'' (Metric.ball x ρ) (F ω)]
    exact (bands_iSup_dense (TopologicalSpace.denseRange_denseSeq _)
      ((hc ω).comp continuous_subtype_val)).symm
  simp only [he]
  exact Measurable.iSup fun j => hm (z j)

private theorem energyLimit_matrixOpNorm_exp_smul (c : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixOpNorm (Real.exp c • A) = Real.exp c * matrixOpNorm A := by
  simp [matrixOpNorm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem energyLimit_ballSup_scaled_le {p D c : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    (hOp : ∀ A : Matrix (Fin d) (Fin d) ℝ, matrixOpNorm A ≤ D * frobNorm A)
    (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    bandsBallSup (fun y => ENNReal.ofReal (matrixOpNorm (Real.exp c • F y) ^ p)) x ρ ≤
      ENNReal.ofReal ((Real.exp c * D) ^ p) * bandsBallSup (fun y => bandsNorm (F y)) x ρ ^ p := by
  refine iSup₂_le fun y hy => ?_
  dsimp only
  rw [energyLimit_matrixOpNorm_exp_smul]
  have hnonneg : 0 ≤ matrixOpNorm (F y) := norm_nonneg _
  have hle : Real.exp c * matrixOpNorm (F y) ≤ (Real.exp c * D) * frobNorm (F y) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hOp _) (Real.exp_nonneg _)
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (mul_nonneg (Real.exp_nonneg _) hnonneg) hle hp.le)).trans ?_
  rw [Real.mul_rpow (mul_nonneg (Real.exp_nonneg _) hD) (frobNorm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hD) _),
    ← ENNReal.ofReal_rpow_of_nonneg (frobNorm_nonneg _) hp.le]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (le_iSup₂ (f := fun z (_ : z ∈ Metric.ball x ρ) => bandsNorm (F z)) y hy) hp.le)

private theorem energyLimit_lintegral_of_ballNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : Ω → ℝ≥0∞) {p m B a t : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hB : 0 ≤ B) (hG : eLpNorm' G p P ^ m ≤ ENNReal.ofReal (B * Real.exp (a / p * t * m))) :
    ∫⁻ ω, G ω ^ p ∂P ≤ ENNReal.ofReal (B ^ (p / m) * Real.exp (a * t)) := by
  have hexponent : (a / p * t * m) * (p / m) = a * t := by
    field_simp [hp.ne', hm.ne']
  have h := ENNReal.rpow_le_rpow hG (div_nonneg hp.le hm.le)
  have hm_cancel : m * (p / m) = p := by field_simp [hm.ne']
  rw [← ENNReal.rpow_mul, hm_cancel,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB (Real.exp_nonneg _))
      (div_nonneg hp.le hm.le), Real.mul_rpow hB (Real.exp_nonneg _),
    ← Real.exp_mul, hexponent] at h
  simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one] using h

private theorem energyLimit_measurable_scaledBall {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : Measurable (fun z : Ω × EuclideanSpace ℝ (Fin d) => F z.1 z.2))
    (hc : ∀ ω, Continuous (F ω)) {c p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable fun ω => bandsBallSup
      (fun y => ENNReal.ofReal (matrixOpNorm (Real.exp c • F ω y) ^ p)) x ρ := by
  let f (A : Matrix (Fin d) (Fin d) ℝ) := ENNReal.ofReal (matrixOpNorm (Real.exp c • A) ^ p)
  have hf : Continuous f := by
    unfold f
    simp only [energyLimit_matrixOpNorm_exp_smul]
    have hprod : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => Real.exp c * matrixOpNorm A :=
      continuous_energyPair_matrixOpNorm.const_mul _
    exact ENNReal.continuous_ofReal.comp (hprod.rpow_const (fun _ => Or.inr hp.le))
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hmf : Measurable f := hf.measurable
  have hm (y : EuclideanSpace ℝ (Fin d)) : Measurable (fun ω => F ω y) :=
    hF.comp (measurable_id.prodMk measurable_const)
  exact energyLimit_ballSup_measurable (F := fun ω y => f (F ω y))
    (fun y => hmf.comp (hm y)) (fun ω => hf.comp (hc ω)) x hρ

private theorem energyLimit_scaledBall_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (F : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) {p D B a c : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D)
    (hOp : ∀ A : Matrix (Fin d) (Fin d) ℝ, matrixOpNorm A ≤ D * frobNorm A)
    (hF : (∫⁻ ω, bandsBallSup (fun y => bandsNorm (F ω y)) x ρ ^ p ∂P) ≤
      ENNReal.ofReal (B * Real.exp a)) :
    ∫⁻ ω, bandsBallSup (fun y => ENNReal.ofReal (matrixOpNorm (Real.exp c • F ω y) ^ p)) x ρ ∂P ≤
      ENNReal.ofReal ((D ^ p * B) * Real.exp (c * p + a)) := by
  apply (lintegral_mono fun ω => energyLimit_ballSup_scaled_le (c := c) hp hD hOp (F ω) x ρ).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hF).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hD) _)]
  apply congrArg ENNReal.ofReal
  rw [Real.mul_rpow (Real.exp_nonneg _) hD, ← Real.exp_mul, Real.exp_add]
  ring

/-- Lemma 12.6(i), the uniform ball supremum estimate for every positive moment order. -/
theorem energyLimit_ball_moments (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    ∀ p : ℝ, 0 < p → ∀ lam : ℝ, 1 ≤ lam → ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        IsJointVersion hX β E' → (∀ t ω, Continuous (E' t ω)) →
        ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
          let M := fun ω => ⨆ y ∈ Metric.ball x (lam * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω y) ^ p)
          AEMeasurable M P ∧
            ∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal (C * Real.exp (momentRate d hd v p * n)) := by
  let _ : NeZero d := ⟨by omega⟩
  intro v p hp lam hlam
  classical
  by_cases hk : ∃ φ, SatisfiesK2 k₀ 1 φ
  · obtain ⟨φ₀, hk₀⟩ := hk
    obtain ⟨B, hB, hball⟩ := bandsLp_ball_rpow_estimate hd hS hΩ hp hk₀ β lam hlam
    obtain ⟨D, hD, hOp⟩ := bands_exists_opNorm_le (d := d)
    let m := min 1 p
    have hm : 0 < m := lt_min zero_lt_one hp
    let C₀ := D ^ p * B ^ (p / m)
    have hC₀ : 0 ≤ C₀ := by positivity
    refine ⟨1 + C₀, by positivity, ?_⟩
    intro φ hφ Ω _ P _ X hX E' hE hc n x
    let ρ := lam * Real.exp (-(n : ℝ))
    have hρ : 0 < ρ := mul_pos (zero_lt_one.trans_le hlam) (Real.exp_pos _)
    let a := β ^ 2 * tensorAExp d σS2 σΩ2 p
    let c := β ^ 2 * tensorH σS2 σΩ2 * n / 2
    let G (ω : Ω) := bandsBallSup (fun y => bandsNorm (E' n ω y)) x ρ
    have hG := (hball (hX := hX) hE hc n x lam (zero_lt_one.trans_le hlam) le_rfl).1
    have hGp := energyLimit_lintegral_of_ballNorm (P := P) G hp hm hB hG
    have hrate : c * p + a * n = momentRate d hd v p * n := by
      change _ = momentRate d hd (energyExponent d σS2 β) p * n
      rw [energyLimit_momentRate_eq]
      unfold c a
      ring
    let H (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :=
      ENNReal.ofReal (matrixOpNorm (Real.exp c • E' n ω y) ^ p)
    change AEMeasurable (fun ω => bandsBallSup (H ω) x ρ) P ∧
      (∫⁻ ω, bandsBallSup (H ω) x ρ ∂P) ≤ _
    refine ⟨(energyLimit_measurable_scaledBall (p := p) (c := c) (hE.1 n) (hc n)
      hp x hρ).aemeasurable, ?_⟩
    refine (energyLimit_scaledBall_lintegral_le (c := c) (E' n) x ρ hp hD hOp hGp).trans ?_
    rw [hrate]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one : C₀ ≤ 1 + C₀) (Real.exp_nonneg _))
  · exact ⟨1, zero_lt_one, fun φ hφ => (hk ⟨φ, hφ⟩).elim⟩

end MatrixChaos
