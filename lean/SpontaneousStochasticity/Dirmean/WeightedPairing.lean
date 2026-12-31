module

public import Homogenization.Sobolev.L2Ambient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Continuity of weighted spatial pairings on the local gradient classes -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Bounded measurable weights define continuous pairings of Hilbert-valued
L² classes. The representation holds for any choice of spatial representatives. -/
theorem exists_dirichlet_weighted_pairing {d : ℕ} (U : Set (Vec d))
    [IsFiniteMeasure (volumeMeasureOn U)]
    {ψ : Vec d → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖ψ x‖ ≤ B) :
    ∃ p : HilbertVectorL2 U × HilbertVectorL2 U → ℝ,
      Continuous p ∧ ∀ (f g : HilbertVectorL2 U) (F G : Vec d → HilbertVec d),
        (f : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn U] F →
        (g : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn U] G →
        p (f, g) = ∫ x in U, ψ x * ⟪F x, G x⟫_ℝ := by
  let η := volumeMeasureOn U
  have hmψ : MemLp ψ ⊤ η := MemLp.of_bound hψ.aestronglyMeasurable B
    (Filter.Eventually.of_forall hb)
  have hψB : eLpNorm ψ ⊤ η ≤ ENNReal.ofReal B := by
    simpa using (eLpNorm_le_of_ae_bound (p := ⊤) (μ := η) hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall hb))
  let M (f : HilbertVectorL2 U) : HilbertVectorL2 U :=
    (hmψ.smul (Lp.memLp f)).toLp (ψ • (f : Vec d → HilbertVec d))
  have hM (f : HilbertVectorL2 U) :
      (M f : Vec d → HilbertVec d) =ᵐ[η] ψ • (f : Vec d → HilbertVec d) :=
    MemLp.coeFn_toLp (hmψ.smul (Lp.memLp f))
  have hMsub (f g : HilbertVectorL2 U) : M (f - g) = M f - M g := by
    apply Lp.ext
    filter_upwards [hM (f - g), hM f, hM g, Lp.coeFn_sub f g, Lp.coeFn_sub (M f) (M g)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅]
    change ψ x • (f - g) x = M f x - M g x
    rw [h₄, h₂, h₃]
    exact smul_sub ..
  have hnorm (f : HilbertVectorL2 U) : ‖M f‖ ≤ B * ‖f‖ := by
    have hg : eLpNorm (ψ • (f : Vec d → HilbertVec d)) 2 η ≤
        ENNReal.ofReal B * eLpNorm (f : Vec d → HilbertVec d) 2 η :=
      (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hψ.aestronglyMeasurable).trans (mul_le_mul_left hψB _)
    rw [← eLpNorm_congr_ae (hM f), ← Lp.enorm_def, ← Lp.enorm_def,
      ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB] at hg
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (norm_nonneg _))).mp hg
  have hcont : Continuous M := by
    refine (LipschitzWith.of_dist_le_mul (K := B.toNNReal) fun f g => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB, ← hMsub]
    exact hnorm _
  refine ⟨fun p => ⟪M p.1, p.2⟫_ℝ, (hcont.comp continuous_fst).inner continuous_snd, ?_⟩
  intro f g F G hf hg
  change ⟪M f, g⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM f, hf, hg] with x hoy hx hy
  rw [hoy, hy]
  change ⟪ψ x • f x, G x⟫_ℝ = _
  rw [hx, real_inner_smul_left]

end SpontaneousStochasticity.Dirmean
