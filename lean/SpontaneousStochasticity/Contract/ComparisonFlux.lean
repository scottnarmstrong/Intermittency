module

public import SpontaneousStochasticity.Interfaces.Omit
public import SpontaneousStochasticity.Interfaces.Gain
import SpontaneousStochasticity.Contract.ComparisonLimit
import SpontaneousStochasticity.Compare.ClassAdmission
import SpontaneousStochasticity.Grad.Truncation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-! # The common comparison scalar for omission and gain -/

public section

namespace SpontaneousStochasticity.Contract

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Diffstat
open scoped Matrix.Norms.Elementwise InnerProductSpace Topology

/-- A smooth radial clipping cutoff with the plateau and support of
sections/04-fixed-cutoff.tex:759. -/
theorem contraction_exists_comparisonBump :
    ∃ ψ : ℝ → ℝ, Interfaces.Compare.IsComparisonBump ψ := by
  let ψ : ℝ → ℝ := fun t => shellSkewCutoff (2 * t)
  have hc : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    shellSkewCutoff.contDiff.comp (contDiff_const.mul contDiff_id)
  refine ⟨ψ, hc.contDiffOn, fun _ _ => ⟨shellSkewCutoff.nonneg, shellSkewCutoff.le_one⟩,
    ?_, ?_⟩
  · intro t ht
    apply shellSkewCutoff.one_of_mem_closedBall
    change dist (2 * t) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    linarith only [ht.2]
  · intro t ht
    apply shellSkewCutoff.zero_of_le_dist
    change 2 ≤ dist (2 * t) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith only [ht])]
    linarith only [ht]

private theorem contraction_entryNorm_le_frobenius {d : ℕ} (A : Mat d) :
    ‖A‖ ≤ matrixFrobeniusNorm A := by
  apply (Matrix.norm_le_iff (matrixFrobeniusNorm_nonneg A)).2
  intro i j
  rw [matrixFrobeniusNorm_eq_matNorm]
  change ‖A i j‖ ≤ Real.sqrt (matNormSq A)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold matNormSq
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))
      (Finset.mem_univ i))

/-- The comparison gradient family used by the gain can be realized from the
same coefficient law used by omission. Its scalar values agree on the positive
half-line, so their derivatives agree at the base diffusivity. -/
theorem contraction_comparison_flux_family
    {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (hd : 2 ≤ d) (ψ : ℝ → ℝ)
    (hψ : Interfaces.Compare.IsComparisonBump ψ)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : Blocks.IsStationarySkewField P κ ρ)
    (hκ : Interfaces.Omit.isOmissionComparisonSkew P hP ψ hd ν m h h0 κ) :
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let Btr := Interfaces.Compare.clippedComparisonSkew hd ψ
      (Blocks.normalizedUpperBlock P hP ν m h h0)
    ∃ F, Interfaces.Gain.isComparisonGradientFamily P σ Btr e false F ∧
      let S₁ := fun s => Interfaces.Gain.clippedEffectiveDiffusivity P σ Btr e s (F s)
      let S₂ := fun s => shellEffectiveConductivity (shellSkewCoeffLaw P s hk)
      S₁ σ = S₂ σ ∧ deriv S₁ σ = deriv S₂ σ := by
  classical
  intro σ Btr
  let F (s : ℝ) : ShellGradientL2 P :=
    if hs : 0 < s then stationaryCorrection hP hk ⟨s, hs⟩ e else 0
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hEq : κ = fun ω x => σ • Btr ω x := funext fun ω => funext (hκ ω)
  have hF (s : ℝ) (hs : 0 < s) :
      IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + κ ω 0) e (F s) := by
    simpa only [F, dite_eq_left hs] using stationaryCorrection_spec hP hk ⟨s, hs⟩ e
  have hBound (ω : ShellSequence d) (x : Vec d) :
      ‖κ ω x‖ ≤ σ * Compare.comparisonRadius hd := by
    rw [congrFun (congrFun hEq ω) x, norm_smul, Real.norm_of_nonneg hσ.le]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    exact (contraction_entryNorm_le_frobenius _).trans
      (Compare.clippedUpperBlock_frobenius_le hP ν m h h0 hd hψ.2.1 hψ.2.2.2 ω x)
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    change IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • Btr ω 0) e (F s)
    have hcoeff : (fun ω => s • (1 : Mat d) + σ • Btr ω 0) =
        fun ω => s • (1 : Mat d) + κ ω 0 := by
      funext ω
      rw [hκ ω 0]
    exact hcoeff.symm ▸ hF s hs
  · let S₁ := fun s => Interfaces.Gain.clippedEffectiveDiffusivity P σ Btr e s (F s)
    let S₂ := fun s => shellEffectiveConductivity (shellSkewCoeffLaw P s hk)
    have hS (s : ℝ) (hs : 0 < s) : S₁ s = S₂ s := by
      change ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P s (fun ω x => σ • Btr ω x) e (F s)⟫_ℝ = _
      rw [← hEq, contraction_comparison_meanFlux_eq hd hP hk hs hBound e _ (hF s hs),
        real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hpos : ∀ᶠ s in 𝓝 σ, 0 < s := Ioi_mem_nhds hσ
    exact ⟨hS σ hσ, (Filter.EventuallyEq.deriv (hpos.mono hS)).eq_of_nhds⟩

end SpontaneousStochasticity.Contract
