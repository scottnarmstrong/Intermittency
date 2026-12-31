module

public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # `L¹` bounds for products of matrices

`sections/06-pf-brownian.tex:21`. The non-centred part `½ a_{j+1} Δ_j R_j Π_j` of the Stratonovich
step is small in `L¹`: `Δ_j R_j` is bounded by Cauchy-Schwarz and `Π_j` is independent of it.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open MatrixChaos.EulerL2

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem measurableMul₂_matrix : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) :=
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  inferInstance

theorem measurable_frobNorm' : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M) := by
  simpa using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable

/-- Cauchy-Schwarz in the form `E|XY| ≤ (s E|X|² + E|Y|²/s)/2`. -/
theorem itoEx_integral_frobNorm_mul_le {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hXm : Measurable X)
    (hYm : Measurable Y) (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω => frobNorm (X ω * Y ω)) P ∧
      ∫ ω, frobNorm (X ω * Y ω) ∂P ≤ (s * energy P X + energy P Y / s) / 2 := by
  have := measurableMul₂_matrix (d := d)
  have hfX := integrable_sq_frobNorm hX
  have hfY := integrable_sq_frobNorm hY
  have hr : Integrable (fun ω => (s * frobNorm (X ω) ^ 2 + frobNorm (Y ω) ^ 2 / s) / 2) P :=
    ((hfX.const_mul s).add (hfY.div_const s)).div_const 2
  have hb (ω : Ω) : frobNorm (X ω * Y ω) ≤ (s * frobNorm (X ω) ^ 2 + frobNorm (Y ω) ^ 2 / s) / 2 := by
    have key : (s * frobNorm (X ω) ^ 2 + frobNorm (Y ω) ^ 2 / s) / 2 -
        frobNorm (X ω) * frobNorm (Y ω) = (s * frobNorm (X ω) - frobNorm (Y ω)) ^ 2 / (2 * s) := by
      field_simp
      ring
    have : 0 ≤ (s * frobNorm (X ω) - frobNorm (Y ω)) ^ 2 / (2 * s) := by positivity
    linarith [frobNorm_mul_le (X ω) (Y ω)]
  have hm : Measurable fun ω => frobNorm (X ω * Y ω) := measurable_frobNorm'.comp (hXm.mul hYm)
  have hint : Integrable (fun ω => frobNorm (X ω * Y ω)) P :=
    hr.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact hb ω)
  refine ⟨hint, (integral_mono hint hr hb).trans_eq ?_⟩
  rw [integral_div, integral_add (hfX.const_mul s) (hfY.div_const s), integral_const_mul,
    integral_div]
  rfl

/-- `E|X| ≤ (1 + E|X|²)/2`. -/
theorem itoEx_integral_frobNorm_le [IsProbabilityMeasure P] {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hXm : Measurable X) (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) :
    Integrable (fun ω => frobNorm (X ω)) P ∧ ∫ ω, frobNorm (X ω) ∂P ≤ (1 + energy P X) / 2 := by
  have hf := integrable_sq_frobNorm hX
  have hr : Integrable (fun ω => (1 + frobNorm (X ω) ^ 2) / 2) P := ((integrable_const (1 : ℝ)).add hf).div_const 2
  have hb (ω : Ω) : frobNorm (X ω) ≤ (1 + frobNorm (X ω) ^ 2) / 2 := by
    nlinarith [sq_nonneg (frobNorm (X ω) - 1)]
  have hint : Integrable (fun ω => frobNorm (X ω)) P :=
    hr.mono' (measurable_frobNorm'.comp hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact hb ω)
  refine ⟨hint, (integral_mono hint hr hb).trans_eq ?_⟩
  rw [integral_div, integral_add (integrable_const _) hf]
  simp [energy]

/-- For independent factors, `E|XY| ≤ E|X| E|Y|`. -/
theorem itoEx_integral_frobNorm_indep_mul_le {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (h : IndepFun X Y P)
    (hX : Integrable (fun ω => frobNorm (X ω)) P) (hY : Integrable (fun ω => frobNorm (Y ω)) P) :
    Integrable (fun ω => frobNorm (X ω * Y ω)) P ∧
      ∫ ω, frobNorm (X ω * Y ω) ∂P ≤ (∫ ω, frobNorm (X ω) ∂P) * ∫ ω, frobNorm (Y ω) ∂P := by
  have := measurableMul₂_matrix (d := d)
  have hi := h.comp measurable_frobNorm' measurable_frobNorm'
  have hp : Integrable (fun ω => frobNorm (X ω) * frobNorm (Y ω)) P := hi.integrable_mul hX hY
  have hm : Measurable fun ω => frobNorm (X ω * Y ω) := measurable_frobNorm'.comp (hXm.mul hYm)
  have hb (ω : Ω) : frobNorm (X ω * Y ω) ≤ frobNorm (X ω) * frobNorm (Y ω) :=
    frobNorm_mul_le _ _
  have hint : Integrable (fun ω => frobNorm (X ω * Y ω)) P :=
    hp.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact hb ω)
  exact ⟨hint, (integral_mono hint hp hb).trans_eq
    (hi.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable)⟩

/-- `E|(β M + e) Π| ≤ |β| E|M Π| + |e| E|Π|`. -/
theorem itoEx_integral_frobNorm_affine_le {V M Q : Ω → Matrix (Fin d) (Fin d) ℝ} {β e : ℝ}
    (hV : ∀ ω, V ω = β • M ω + e • (1 : Matrix (Fin d) (Fin d) ℝ)) (hVm : Measurable V)
    (hQm : Measurable Q) (h1 : Integrable (fun ω => frobNorm (M ω * Q ω)) P)
    (h2 : Integrable (fun ω => frobNorm (Q ω)) P) :
    Integrable (fun ω => frobNorm (V ω * Q ω)) P ∧
      ∫ ω, frobNorm (V ω * Q ω) ∂P ≤
        |β| * ∫ ω, frobNorm (M ω * Q ω) ∂P + |e| * ∫ ω, frobNorm (Q ω) ∂P := by
  have := measurableMul₂_matrix (d := d)
  have hb (ω : Ω) : frobNorm (V ω * Q ω) ≤ |β| * frobNorm (M ω * Q ω) + |e| * frobNorm (Q ω) := by
    rw [hV ω, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_smul_eq, frobNorm_smul_eq]
  have hg := (h1.const_mul |β|).fun_add (h2.const_mul |e|)
  have hint : Integrable (fun ω => frobNorm (V ω * Q ω)) P :=
    hg.mono' (measurable_frobNorm'.comp (hVm.mul hQm)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact hb ω)
  refine ⟨hint, (integral_mono hint hg hb).trans_eq ?_⟩
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]

end MatrixChaos
