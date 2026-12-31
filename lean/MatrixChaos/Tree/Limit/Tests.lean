module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Bounded Lipschitz tests for coupled matrix families -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Tree

variable {m d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem integral_abs_le_sqrt_integral_sq {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (∫ ω, |g ω| ∂P) ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  rw [← EulerL2.lpNorm_two_eq_sqrt_integral_sq (hf := hg),
    ← show lpNorm g 1 P = ∫ ω, |g ω| ∂P by
      simpa only [Real.norm_eq_abs] using lpNorm_one_eq_integral_norm hg.aestronglyMeasurable,
    ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- The expected test error is bounded by the Lipschitz constant times the square root
of the total Frobenius energy of the coupling. -/
theorem abs_integral_lipschitz_sub_le
    {X Y : Ω → Fin m → Fin d → Fin d → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {A : ℝ} (hA : ∀ i, Integrable (fun ω => frobNorm (X ω i - Y ω i) ^ 2) P ∧
      (∫ ω, frobNorm (X ω i - Y ω i) ^ 2 ∂P) ≤ A)
    (f : (Fin m → Fin d → Fin d → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    |(∫ ω, f (X ω) ∂P) - ∫ ω, f (Y ω) ∂P| ≤ (L : ℝ) * Real.sqrt (m * A) := by
  let D (ω : Ω) := X ω - Y ω
  let G (ω : Ω) := ∑ i, frobNorm (D ω i) ^ 2
  have intX : Integrable (fun ω => f (X ω)) P :=
    (f.integrable (P.map X)).comp_aemeasurable hX
  have intY : Integrable (fun ω => f (Y ω)) P :=
    (f.integrable (P.map Y)).comp_aemeasurable hY
  have hG : Integrable G P := integrable_finsetSum _ fun i _ => (hA i).1
  have hle (ω : Ω) : ‖D ω‖ ^ 2 ≤ G ω := by
    have hg : 0 ≤ G ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (Real.le_sqrt (norm_nonneg _) hg).1
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    refine (abs_apply_le_frobNorm (D ω i) j k).trans ?_
    apply (Real.le_sqrt (frobNorm_nonneg _) hg).2
    exact Finset.single_le_sum (f := fun i => frobNorm (D ω i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hm : AEStronglyMeasurable (fun ω => ‖D ω‖) P := (hX.sub hY).aestronglyMeasurable.norm
  have hs : Integrable (fun ω => ‖D ω‖ ^ 2) P :=
    hG.mono' (hm.pow 2) (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  have h₂ : MemLp (fun ω => ‖D ω‖) 2 P := (memLp_two_iff_integrable_sq hm).2 hs
  rw [← integral_sub intX intY]
  calc
    _ ≤ ∫ ω, |f (X ω) - f (Y ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L : ℝ) * ‖D ω‖ ∂P := by
      exact integral_mono (intX.sub intY).abs ((h₂.integrable (by norm_num)).const_mul _) fun ω =>
        by simpa only [D, ← dist_eq_norm, Real.dist_eq (f (X ω)) (f (Y ω))]
          using hf.dist_le_mul (X ω) (Y ω)
    _ ≤ (L : ℝ) * Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      simpa only [abs_of_nonneg (norm_nonneg _)] using integral_abs_le_sqrt_integral_sq h₂
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((integral_mono hs hG hle).trans ?_))
        L.coe_nonneg
      change (∫ ω, ∑ i, frobNorm (X ω i - Y ω i) ^ 2 ∂P) ≤ _
      rw [integral_finsetSum _ (fun i _ => (hA i).1)]
      exact (Finset.sum_le_sum (fun i _ => (hA i).2)).trans_eq (by simp)

/-- Weak convergence follows from fixed-scale weak convergence and vanishing bounded Lipschitz
errors for the approximants. -/
theorem tendstoInDistribution_of_lipschitz_approx
    {X : ℕ → Ω → Fin m → Fin d → Fin d → ℝ} {Y : Ω' → Fin m → Fin d → Fin d → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y Q)
    {U : ℕ → ℕ → Ω → Fin m → Fin d → Fin d → ℝ} {V : ℕ → Ω' → Fin m → Fin d → Fin d → ℝ}
    (hUV : ∀ k, TendstoInDistribution (U k) atTop (V k) (fun _ => P) Q)
    (happrox : ∀ (f : (Fin m → Fin d → Fin d → ℝ) →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
      ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ k,
        (∀ n, |(∫ ω, f (X n ω) ∂P) - ∫ ω, f (U k n ω) ∂P| ≤ b k) ∧
        |(∫ ω, f (V k ω) ∂Q) - ∫ ω, f (Y ω) ∂Q| ≤ b k) :
    TendstoInDistribution X atTop Y (fun _ => P) Q := by
  refine ⟨hX, hY, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded ⟨L, hL⟩
  let g : (Fin m → Fin d → Fin d → ℝ) →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, hbounded⟩
  have hLip : LipschitzWith L g := hL
  obtain ⟨b, hb, hest⟩ := happrox g L hLip
  simp only [ProbabilityMeasure.coe_mk]
  simp_rw [integral_map (hX _) hL.continuous.aestronglyMeasurable,
    integral_map hY hL.continuous.aestronglyMeasurable]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hsmall : ε / 3 > 0 := by positivity
  obtain ⟨k, hk⟩ := (hb.eventually_lt_const hsmall).exists
  have huv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (hUV k).forall_aemeasurable (hUV k).aemeasurable_limit).mp (hUV k) g
  filter_upwards [Metric.tendsto_nhds.1 huv (ε / 3) hsmall] with n hn
  rw [Real.dist_eq]
  have h₁ := (hest k).1 n
  have h₂ := (hest k).2
  rw [Real.dist_eq] at hn
  change |(∫ ω, g (X n ω) ∂P) - ∫ ω, g (Y ω) ∂Q| < ε
  calc
    _ ≤ |(∫ ω, g (X n ω) ∂P) - ∫ ω, g (U k n ω) ∂P| +
        |(∫ ω, g (U k n ω) ∂P) - ∫ ω, g (V k ω) ∂Q| +
        |(∫ ω, g (V k ω) ∂Q) - ∫ ω, g (Y ω) ∂Q| := by
      simpa only [← Real.dist_eq] using dist_triangle4 _ _ _ _
    _ < ε := by linarith

end MatrixChaos.Tree
