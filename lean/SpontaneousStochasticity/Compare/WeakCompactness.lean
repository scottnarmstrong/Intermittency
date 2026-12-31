module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import SpontaneousStochasticity.Grad.WeakLimits

/-! # Weak subsequences with higher moment bounds

For the stationary derivative it suffices to extract a weak limit in L².
The higher-moment ball is convex and strongly closed in L² by Fatou's
lemma, so separation preserves its bound under weak L² convergence.
-/

public section

namespace SpontaneousStochasticity.Compare

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem isClosed_comparison_momentBall (p : ℝ≥0∞) (M : ℝ≥0) :
    IsClosed {v : Lp E 2 μ | eLpNorm v p μ ≤ M} := by
  apply isSeqClosed_iff_isClosed.mp
  intro v z hv hz
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => hv (φ n))
    (fun n => Lp.aestronglyMeasurable (v (φ n))) (Lp.aestronglyMeasurable z) hφ

omit [CompleteSpace E] in
private theorem convex_comparison_momentBall {p : ℝ≥0∞} (hp : 1 ≤ p) (M : ℝ≥0) :
    Convex ℝ {v : Lp E 2 μ | eLpNorm v p μ ≤ M} := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  intro x hx y hy a b ha hb hab
  change eLpNorm x p μ ≤ M at hx
  change eLpNorm y p μ ≤ M at hy
  have hx' : MemLp x p μ := memLp_iff.mpr (hx.trans_lt ENNReal.coe_lt_top)
  have hy' : MemLp y p μ := memLp_iff.mpr (hy.trans_lt ENNReal.coe_lt_top)
  let u := hx'.toLp x
  let v := hy'.toLp y
  have hu : ‖u‖ ≤ (M : ℝ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hx'.coeFn_toLp, ← ENNReal.coe_toReal]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hx
  have hv : ‖v‖ ≤ (M : ℝ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hy'.coeFn_toLp, ← ENNReal.coe_toReal]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hy
  have hcoe : (⇑(a • x + b • y) : Ω → E) =ᵐ[μ] (⇑(a • u + b • v) : Ω → E) := by
    filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_add (a • u) (b • v),
      Lp.coeFn_smul a x, Lp.coeFn_smul b y, Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      hx'.coeFn_toLp, hy'.coeFn_toLp] with ω hxy huv hax hby hau hbv hux hvy
    change u ω = x ω at hux
    change v ω = y ω at hvy
    simp only [hxy, huv, hax, hby, hau, hbv, Pi.add_apply, Pi.smul_apply, hux, hvy]
  change eLpNorm (⇑(a • x + b • y) : Ω → E) p μ ≤ M
  rw [eLpNorm_congr_ae hcoe, ← Lp.enorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * M + b * M :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = M := by rw [← add_mul, hab, one_mul]

/-- Every sequence on a probability space with a uniformly bounded Lᵖ
norm, for p ≥ 2, has a weak L² subsequence whose limit retains the
Lᵖ bound. In particular this gives the L³² upgrade for stationary
difference quotients tested against bounded observables. -/
theorem exists_comparison_weakL2_subseq_preserving_moment [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 2 ≤ p) (v : ℕ → Lp E 2 μ) (M : ℝ≥0)
    (hv : ∀ n, eLpNorm (v n) p μ ≤ M) :
    ∃ (z : Lp E 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp z p μ ∧
      eLpNorm z p μ ≤ M ∧
      ∀ L : Lp E 2 μ →L[ℝ] ℝ, Tendsto (fun n => L (v (φ n))) atTop (𝓝 (L z)) := by
  have h2 (n : ℕ) : ‖v n‖ ≤ (M : ℝ) := by
    rw [Lp.norm_def, ← ENNReal.coe_toReal]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans (hv n))
  obtain ⟨z, φ, hφ, _, hz⟩ := Grad.exists_grad_weak_subseq v M h2
  let S := {v : Lp E 2 μ | eLpNorm v p μ ≤ M}
  have hzS : z ∈ S := by
    by_contra hn
    obtain ⟨L, u, hb, hzu⟩ :=
      geometric_hahn_banach_closed_point
        (convex_comparison_momentBall ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp) M)
        (isClosed_comparison_momentBall p M) hn
    exact hzu.not_ge (le_of_tendsto (hz L) (Eventually.of_forall fun n =>
      (hb (v (φ n)) (hv (φ n))).le))
  exact ⟨z, φ, hφ, memLp_iff.mpr (hzS.trans_lt ENNReal.coe_lt_top), hzS, hz⟩

end SpontaneousStochasticity.Compare
