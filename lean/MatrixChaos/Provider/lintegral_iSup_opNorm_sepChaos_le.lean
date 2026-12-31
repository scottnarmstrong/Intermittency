module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.tensorAExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Energy.Bands.Ball
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Proof of `MatrixChaos.lintegral_iSup_opNorm_sepChaos_le`: Lemma 9.1: the spatial supremum and oscillation bounds
for the separable chaos on an integer band. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

open MatrixChaos.Energy

variable {d : ℕ}

private theorem bands_lintegral_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q D a : ℝ} (hq : 0 < q) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hOp : ∀ A : Matrix (Fin d) (Fin d) ℝ, matrixOpNorm A ≤ D * frobNorm A)
    (F : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (hF : eLpNorm' (fun ω => bandsBallSup (fun y => bandsNorm (F ω y)) x ρ) q P ≤
      ENNReal.ofReal a) :
    ∫⁻ ω, ⨆ y ∈ Metric.ball x ρ, ENNReal.ofReal (matrixOpNorm (F ω y) ^ q) ∂P ≤
      ENNReal.ofReal ((D * a) ^ q) := by
  let f (ω : Ω) := bandsBallSup (fun y => ENNReal.ofReal (matrixOpNorm (F ω y))) x ρ
  let g (ω : Ω) := bandsBallSup (fun y => bandsNorm (F ω y)) x ρ
  have hdom (ω : Ω) : f ω ≤ ENNReal.ofReal D * g ω := by
    refine iSup₂_le fun y hy => (ENNReal.ofReal_le_ofReal (hOp (F ω y))).trans ?_
    rw [ENNReal.ofReal_mul hD]
    exact mul_le_mul' le_rfl
      (le_iSup₂ (f := fun z (_ : z ∈ Metric.ball x ρ) => bandsNorm (F ω z)) y hy)
  have he : eLpNorm' f q P ≤ ENNReal.ofReal D * eLpNorm' g q P := by
    exact eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul' (c := D.toNNReal)
      (ae_of_all _ hdom) hq
  have hbound := he.trans (mul_le_mul' le_rfl hF)
  rw [← ENNReal.ofReal_mul hD] at hbound
  have hi := (bandsLp_le_iff hq f (ENNReal.ofReal (D * a))).1 hbound
  have hpow (A : Matrix (Fin d) (Fin d) ℝ) :
      ENNReal.ofReal (matrixOpNorm A) ^ q = ENNReal.ofReal (matrixOpNorm A ^ q) :=
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) hq.le
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD ha) hq.le] at hi
  simpa only [f, bandsBallSup_rpow hq, hpow] using hi

/-- Lemma 9.1, the spatial supremum and oscillation bounds on an integer band. -/
theorem lintegral_iSup_opNorm_sepChaos_le (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {q : ℝ}
    (hq : 1 ≤ q) :
    ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsJointVersion hX β E' → (∀ t ω, Continuous (E' t ω)) →
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ ω, ⨆ y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (E' n ω y) ^ q) ∂P ≤
          ENNReal.ofReal (C * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 q * n)) ∧
        ∫⁻ ω, ⨆ y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (E' n ω y - E' n ω x) ^ q) ∂P ≤
          ENNReal.ofReal (C * r ^ q * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 q * n)) := by
  classical
  by_cases hk₂ : ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ
  · obtain ⟨φ₀, hφ₀⟩ := hk₂
    obtain ⟨B, hB, hball⟩ := bandsLp_ball_estimate hd hS hΩ hq hφ₀ β
    obtain ⟨D, hD, hOp⟩ := bands_exists_opNorm_le (d := d)
    refine ⟨(D * B) ^ q, ?_⟩
    intro φ hφ Ω _ P _ X hX E' hE hc n x r hr hr1
    let θ := β ^ 2 * tensorAExp d σS2 σΩ2 q / q
    let ρ := r * Real.exp (-(n : ℝ))
    let a := Real.exp (θ * n)
    have ha : 0 ≤ a := Real.exp_nonneg _
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hgrowth : a ^ q = Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 q * n) := by
      unfold a θ
      rw [← Real.exp_mul]
      congr 1
      field_simp [hq0.ne']
    obtain ⟨hs, hdif⟩ := hball (hX := hX) hE hc n x r hr hr1
    have hs' := bands_lintegral_opNorm_le hq0 hD (mul_nonneg hB ha) hOp (E' n) x ρ hs
    have hdif' := bands_lintegral_opNorm_le hq0 hD (mul_nonneg (mul_nonneg hB hr.le) ha)
      hOp (fun ω y => E' n ω y - E' n ω x) x ρ hdif
    have h₁ : (D * (B * a)) ^ q = (D * B) ^ q * a ^ q := by
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hD hB) ha]
    have h₂ : (D * (B * r * a)) ^ q = (D * B) ^ q * r ^ q * a ^ q := by
      rw [← mul_assoc, ← mul_assoc, Real.mul_rpow (mul_nonneg (mul_nonneg hD hB) hr.le) ha,
        Real.mul_rpow (mul_nonneg hD hB) hr.le]
    exact ⟨by simpa only [h₁, hgrowth, ρ] using hs', by simpa only [h₂, hgrowth, ρ] using hdif'⟩
  · exact ⟨0, fun φ hφ => (hk₂ ⟨φ, hφ⟩).elim⟩

end MatrixChaos.Provider
