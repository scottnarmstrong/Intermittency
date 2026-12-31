module

public import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Semigroup.Law
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Semigroup.SmallTime

/-! # The semigroup in time (`04:179`, `04:185`)

`𝒫_0 f = f` and `sup |𝒫_u f - 𝒫_v f| ≤ C ‖f‖* (|u - v| + |u - v|^{3/2})` for `u, v ≤ T`, from the
Itô-free expansion `pgsemi_sub_generator_le`, the generator bound and the semigroup law.
-/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Mat d}

/-- Continuous test functions on tuples of matrices are Borel measurable. -/
theorem pglaw_measurable {g : (Fin N → Fin r → Mat d) → ℝ} (hg : Continuous g) : Measurable g := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  exact hg.measurable

/-- `𝒫_0 f = f`. -/
theorem pglaw_semi_zero (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (hN : N ≤ 2) {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hn : pgsemiNorm f ≠ ∞) : pgsemiP hG 0 f = f := by
  obtain ⟨C, -, H⟩ := pgsemi_sub_generator_le d hd 0
  funext V
  have := H hN hG 0 le_rfl hf hn V
  simp only [NNReal.coe_zero, zero_mul, sub_zero, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0),
    mul_zero, abs_nonpos_iff] at this
  linarith

/-- The semigroup is Hölder continuous in time: for `0 ≤ u ≤ v ≤ T`,
`|𝒫_v f - 𝒫_u f| ≤ C ‖f‖* ((v - u) + (v - u)^{3/2})`. -/
theorem pglaw_semi_time (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (u v : ℝ≥0), u ≤ v → v ≤ T →
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
            |pgsemiP hG v f V - pgsemiP hG u f V| ≤
              C * (pgsemiNorm f).toReal * (((v : ℝ) - u) + ((v : ℝ) - u) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := pgsemi_sub_generator_le d hd T
  obtain ⟨C₂, hC₂, H₂⟩ := pgsemi_generator_le d
  obtain ⟨C₃, hC₃, H₃⟩ := pgsemi_contDiff_norm_le d hd T
  refine ⟨C₃ * (C₁ + C₂), by positivity, ?_⟩
  intro N r hN Ω _ P _ G hG u v huv hv f hf hn V
  have hd' : ((v - u : ℝ≥0) : ℝ) = (v : ℝ) - u := NNReal.coe_sub huv
  obtain ⟨hg, hgn⟩ := H₃ hN hG u (huv.trans hv) hf hn
  have hgn' : pgsemiNorm (pgsemiP hG u f) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hgn
  have hgr : (pgsemiNorm (pgsemiP hG u f)).toReal ≤ C₃ * (pgsemiNorm f).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) hgn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₃.le] at this
  have hbd : ∀ W, |f W| ≤ (pgsemiNorm f).toReal := pgsemi_abs_le_norm hn
  have hadd := pgsemi_add hd hG (v - u) u (pglaw_measurable hf.continuous) hbd
  rw [tsub_add_cancel_of_le huv] at hadd
  rw [hadd]
  have h1 := H₁ hN hG (v - u) (tsub_le_self.trans hv) hg hgn' V
  have h2 := H₂ hN hgn' V
  rw [hd'] at h1
  set δ : ℝ := (v : ℝ) - u with hδ
  have hδ0 : 0 ≤ δ := by rw [← hd']; exact NNReal.coe_nonneg _
  have h3 : |δ * pgsemiL (pgsemiP hG u f) V| ≤ δ * (C₂ * (pgsemiNorm (pgsemiP hG u f)).toReal) := by
    rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_mul_of_nonneg_left h2 hδ0
  have hδ32 : 0 ≤ δ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hδ0 _
  have hnn : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have h4 : C₁ * (pgsemiNorm (pgsemiP hG u f)).toReal * δ ^ ((3 : ℝ) / 2) ≤
      C₁ * (C₃ * (pgsemiNorm f).toReal) * δ ^ ((3 : ℝ) / 2) := by gcongr
  have h5 : δ * (C₂ * (pgsemiNorm (pgsemiP hG u f)).toReal) ≤ δ * (C₂ * (C₃ * (pgsemiNorm f).toReal)) := by
    gcongr
  have h7 : |pgsemiP hG (v - u) (pgsemiP hG u f) V - pgsemiP hG u f V| ≤
      |pgsemiP hG (v - u) (pgsemiP hG u f) V - pgsemiP hG u f V - δ * pgsemiL (pgsemiP hG u f) V| +
        |δ * pgsemiL (pgsemiP hG u f) V| := by
    have := abs_add_le (pgsemiP hG (v - u) (pgsemiP hG u f) V - pgsemiP hG u f V - δ * pgsemiL (pgsemiP hG u f) V)
      (δ * pgsemiL (pgsemiP hG u f) V)
    simpa using this
  refine h7.trans ?_
  have h8 : 0 ≤ C₁ * C₃ * (pgsemiNorm f).toReal * δ + C₂ * C₃ * (pgsemiNorm f).toReal * δ ^ ((3 : ℝ) / 2) := by
    positivity
  have e : C₃ * (C₁ + C₂) * (pgsemiNorm f).toReal * (δ + δ ^ ((3 : ℝ) / 2)) =
      C₁ * (C₃ * (pgsemiNorm f).toReal) * δ ^ ((3 : ℝ) / 2) +
        δ * (C₂ * (C₃ * (pgsemiNorm f).toReal)) +
        (C₁ * C₃ * (pgsemiNorm f).toReal * δ + C₂ * C₃ * (pgsemiNorm f).toReal * δ ^ ((3 : ℝ) / 2)) := by
    ring
  linarith

end IntermittentField
