module

public import IntermittentField.Signed.Rep.Linear
import IntermittentField.Inviscid.Cells.Weak
import IntermittentField.Inviscid.Sobolev.Energy.Deriv

/-!
# Pointwise convergence of the viscous representations on every test

`sections/07-inviscid.tex:170-172`. If `u^μ_0[e_k] → u⁰_0[e_k]` uniformly on `D` for every `k`
(`IsInviscidLimit`), then `⟨Φ, 𝟙_D J^μ_0⟩ → ⟨𝟙_D J⁰_0, Φ⟩` for every matrix test function `Φ`
(`sgrep_tendsto`). By `inviscid_selection` this holds for almost every `ω` (`sgrep_ae_tendsto`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0
local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- Uniform convergence on `D` passes to integrals against a compactly supported continuous function. -/
private theorem sgrep_tendsto_integral {ι : Type*} {l : Filter ι} {f : ι → Vec d → ℝ}
    {f₀ G : Vec d → ℝ} (hG : Continuous G) (hGc : HasCompactSupport G)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict D)) (hf₀ : MemLp f₀ 2 (volume.restrict D))
    (h : Tendsto (fun i ↦ eLpNorm (f i - f₀) ⊤ (volume.restrict D)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ y in D, f i y * G y) l (𝓝 (∫ y in D, f₀ y * G y)) := by
  have hD := cube_isDomain (d := d) 0 0
  have hGm := ivcells_memLp_of_continuous hD.1 hD.2.1 hG
  have hGi : Integrable G (volume.restrict D) := (hG.integrable_of_hasCompactSupport hGc).restrict
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hE : Tendsto (fun i ↦ (eLpNorm (f i - f₀) ⊤ (volume.restrict D)).toReal) l (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rwa [ENNReal.toReal_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hE.mul_const (∫ y in D, ‖G y‖))
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have hlt : eLpNorm (f i - f₀) ⊤ (volume.restrict D) ≠ ⊤ := hi.ne_top
  have e : (∫ y in D, f i y * G y) - ∫ y in D, f₀ y * G y = ∫ y in D, (f i y - f₀ y) * G y := by
    have h1 : Integrable (fun y ↦ f i y * G y) (volume.restrict D) := (hf i).integrable_mul hGm
    have h2 : Integrable (fun y ↦ f₀ y * G y) (volume.restrict D) := hf₀.integrable_mul hGm
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hGi.norm.const_mul _) ?_
  filter_upwards [enorm_ae_le_eLpNormEssSup (f i - f₀) (volume.restrict D)] with y hy
  have h1 : ‖f i y - f₀ y‖ ≤ (eLpNorm (f i - f₀) ⊤ (volume.restrict D)).toReal := by
    have := ENNReal.toReal_mono hlt (hy.trans eLpNormEssSup_le_eLpNorm_top)
    rwa [toReal_enorm] at this
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- `u^ν_0[e_k] − ℓ_{e_k}` is `L²(D)` (it is `w_k ∈ H¹₀(D)` a.e.). -/
private theorem sgrep_memLp_sol [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (k : Fin d) :
    MemLp (fun y ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
        vecDot (Pi.single k 1) y) 2 (volume.restrict D) := by
  obtain ⟨u, w, -, huf, -, hfae, -⟩ := ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  refine w.toH1Function.memL2.ae_eq ?_
  filter_upwards [hfae] with y hy
  rw [← hy, huf y]; ring

/-- **A.s. convergence on every test, deterministic part**: if `u^μ_0[e_k] → u⁰_0[e_k]` uniformly on `D`
for each `k`, then `⟨Φ, 𝟙_D J^μ_0⟩ → ⟨𝟙_D J⁰_0, Φ⟩` as `μ ↓ 0`, for every matrix test function `Φ`. -/
theorem sgrep_tendsto [NeZero d] (ω : ℤ → ShellField d)
    (h : ∀ k : Fin d, IsInviscidLimit 0 (Pi.single k 1) ω (inviscidSolution 0 (Pi.single k 1) ω))
    (Φ : Fin d → Fin d → TF d) :
    Tendsto (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (signedGradientPairing ω (MatrixChaos.testMatrix Φ))) := by
  have hΦ : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ MatrixChaos.testMatrix Φ y i k) :=
    fun i k ↦ (Φ i k).contDiff
  rw [show (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x))) = _ from
    funext fun μ ↦ sgrep_funPairing_eq μ.2 ω _ hΦ]
  unfold signedGradientPairing
  refine Tendsto.add ?_ tendsto_const_nhds
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦ Tendsto.neg ?_
  obtain ⟨hc, hz⟩ := sgrep_inviscidSolution_spec 0 (Pi.single k 1 : Vec d) ω
  have hD := cube_isDomain (d := d) 0 0
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hG : Continuous fun y : Vec d ↦ fderiv ℝ (fun y ↦ MatrixChaos.testMatrix Φ y i k)
      (WithLp.toLp 2 y) (EuclideanSpace.single i 1) :=
    (((Φ i k).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp e.symm.continuous
  have hGc : HasCompactSupport fun y : Vec d ↦ fderiv ℝ (fun y ↦ MatrixChaos.testMatrix Φ y i k)
      (WithLp.toLp 2 y) (EuclideanSpace.single i 1) :=
    ((Φ i k).hasCompactSupport.fderiv_apply ℝ _).comp_homeomorph e.symm
  have hB : ∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      vecDot (Pi.single k 1) (WithLp.ofLp x)) * fderiv ℝ (fun y ↦ MatrixChaos.testMatrix Φ y i k) x
        (EuclideanSpace.single i 1) = ∫ y in D, (inviscidSolution 0 (Pi.single k 1) ω y -
      vecDot (Pi.single k 1) y) * fderiv ℝ (fun y ↦ MatrixChaos.testMatrix Φ y i k)
        (WithLp.toLp 2 y) (EuclideanSpace.single i 1) := by
    rw [← sgrep_integral_indicator_mul (fun y ↦ inviscidSolution 0 (Pi.single k 1) ω y -
      vecDot (Pi.single k 1) y) (fun x ↦ fderiv ℝ (fun y ↦ MatrixChaos.testMatrix Φ y i k) x
        (EuclideanSpace.single i 1))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hz _ hx]
  simp only [sgrep_integral_indicator_mul, hB]
  refine sgrep_tendsto_integral hG hGc (fun μ ↦ sgrep_memLp_sol μ.2 ω k) ?_ ?_
  · exact ivcells_memLp_of_continuous hD.1 hD.2.1 (hc.sub (by unfold vecDot; fun_prop))
  · refine (h k).2.2.congr fun μ ↦ ?_
    congr 1
    funext y
    simp only [Pi.sub_apply]; ring

end IntermittentField
