module

public import AnomalousScaling.Prelim.Shell.ScaleLaw
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Integration
import QuenchedIntermittency.Ext.UpdB.OrderTilt.ProductTilt

/-! # The tilted law of the shells

Step D4 of `sections/13-bshells.tex` (lines 221–230). The shells `k` of a finite set `S` of scales are tilted
by the scaled density of the single-shell tilt, the other shells keep their laws, and all shells are
independent. The normalized shell `y ↦ 3^{-γk} 𝐣_k(3^k y)`, `k ∈ S`, has the law `P̂₀` of Step D2, the tilted
law and the model law are equivalent, and (e.bsD.cost) holds: the second moment of the density is at most
`exp (C₀ β² #Z #S)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The density of the tilted law of the shells: the product over the scales `k ∈ S` of the density
of the single-shell tilt, read on the normalized shell `y ↦ 3^{-γk} 𝐣_k(3^k y)`. -/
@[expose] noncomputable def stackDensity (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (S : Finset ℤ) (ω : ℤ → ShellField d) : ℝ :=
  ∏ k ∈ S, tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k))

/-- The tilted law `P̃` of the shells. -/
@[expose] noncomputable def stackTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (S : Finset ℤ) : Measure (ℤ → ShellField d) :=
  M.P.toMeasure.withDensity fun ω ↦ ENNReal.ofReal (stackDensity M β Z A S ω)

variable {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- The density of the single-shell tilt is positive. -/
theorem tiltDensity_pos (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2)
    (j : ShellField d) : 0 < tiltDensity M β Z A j :=
  Finset.prod_pos fun z hz ↦ div_pos (Real.exp_pos _) (zero_lt_one.trans_le
    (mgf_near_zero (measurable_siteObs (A z) z) (lintegral_exp_siteObs_sq_le M (hA z hz) z)
      (integral_siteObs M (A z) z) (abs_le.2 ⟨by linarith, by linarith⟩)).2.1)

theorem measurable_normalizedCoord (M : ABKModel d) (k : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ normalizedShell M.gamma k 0 (ω k) :=
  (measurable_normalizedShell M.gamma k 0).comp (measurable_pi_apply k)

theorem measurePreserving_normalizedCoord (M : ABKModel d) (k : ℤ) :
    MeasurePreserving (fun ω : ℤ → ShellField d ↦ normalizedShell M.gamma k 0 (ω k))
      M.P.toMeasure (ShellField.zeroShellLaw M.P).toMeasure :=
  ⟨measurable_normalizedCoord M k, by
    rw [← map_normalizedShell M k 0, Measure.map_map (measurable_normalizedShell _ _ _)
      (measurable_pi_apply k)]
    rfl⟩

theorem measurable_stackDensity (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (S : Finset ℤ) : Measurable (stackDensity M β Z A S) :=
  Finset.measurable_fun_prod S fun k _ ↦
    (measurable_tiltDensity M β Z A).comp (measurable_normalizedCoord M k)

/-- The logarithm of the density of the shell `k`. -/
private noncomputable def logTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (k : ℤ) (j : ShellField d) : ℝ :=
  Real.log (tiltDensity M β Z A (normalizedShell M.gamma k 0 j))

private theorem measurable_logTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (k : ℤ) : Measurable (logTilt M β Z A k) :=
  Real.measurable_log.comp
    ((measurable_tiltDensity M β Z A).comp (measurable_normalizedShell M.gamma k 0))

private theorem exp_logTilt (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2)
    (k : ℤ) (j : ShellField d) :
    Real.exp (logTilt M β Z A k j) = tiltDensity M β Z A (normalizedShell M.gamma k 0 j) :=
  Real.exp_log (tiltDensity_pos hA hβ hβ₁ _)

private theorem integral_exp_logTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (k : ℤ) :
    Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (logTilt M β Z A k (ω k))) M.P.toMeasure ∧
      ∫ ω, Real.exp (logTilt M β Z A k (ω k)) ∂M.P.toMeasure = 1 := by
  obtain ⟨h₁, h₂, -⟩ := tiltDensity_moments hs hA hβ hβ₁
  have hp := measurePreserving_normalizedCoord M k
  simp only [exp_logTilt hA hβ hβ₁]
  refine ⟨hp.integrable_comp_of_integrable (h₁.integrable one_le_two), ?_⟩
  rw [← h₂, ← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (measurable_tiltDensity M β Z A).aestronglyMeasurable).symm

/-- The tilted law is the exponential tilt by the sum of the logarithms of the densities. -/
private theorem stackTilt_eq_tilted (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) :
    stackTilt M β Z A S = M.P.toMeasure.tilted fun ω ↦ ∑ k ∈ S, logTilt M β Z A k (ω k) := by
  have h := integral_exp_logTilt hs hA hβ hβ₁
  have key (ω : ℤ → ShellField d) : stackDensity M β Z A S ω =
      Real.exp (∑ k ∈ S, (logTilt M β Z A k (ω k) -
        Real.log (∫ ω : ℤ → ShellField d, Real.exp (logTilt M β Z A k (ω k)) ∂M.P.toMeasure))) := by
    rw [Real.exp_sum, stackDensity]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [(h k).2, Real.log_one, sub_zero, exp_logTilt hA hβ hβ₁]
  have ht := tilted_sum_eq_withDensity (I := S) (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k)
    (fun k ↦ measurable_pi_apply k) M.shellPrefix.independent (measurable_logTilt M β Z A)
    fun k _ ↦ (h k).1
  rw [ht, stackTilt]
  simp only [key]

/-- **The tilted law of the shells** (Step D4): it is a probability measure under which the shells are
independent; the normalized shells of the scales in `S` have the law of the single-shell tilt, and the
other shells keep their laws. -/
theorem stackTilt_spec (hs : PointRangeDependence M) (hA : ∀ z ∈ Z, IsTiltMatrix (A z))
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) :
    IsProbabilityMeasure (stackTilt M β Z A S) ∧
      iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) (stackTilt M β Z A S) ∧
      (∀ k ∈ S, (stackTilt M β Z A S).map (fun ω ↦ normalizedShell M.gamma k 0 (ω k)) =
        shellTilt M β Z A) ∧
      ∀ k ∉ S, (stackTilt M β Z A S).map (fun ω ↦ ω k) = M.P.toMeasure.map fun ω ↦ ω k := by
  have hφ := measurable_logTilt M β Z A
  have hint := integral_exp_logTilt hs hA hβ hβ₁
  obtain ⟨h₁, h₂, h₃, h₄⟩ := productTilt (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) (I := S)
    (fun k ↦ measurable_pi_apply k) M.shellPrefix.independent hφ fun k _ ↦ (hint k).1
  rw [stackTilt_eq_tilted hs hA hβ hβ₁]
  refine ⟨h₁, h₂, fun k hk ↦ ?_, h₄⟩
  have hN := measurable_normalizedShell (d := d) M.gamma k 0
  have hc : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hD := (measurable_tiltDensity M β Z A).ennreal_ofReal
  refine (Measure.map_map hN hc).symm.trans ?_
  rw [h₃ k hk]
  refine Measure.ext fun E hE ↦ ?_
  have h1 : ∫ j, Real.exp (logTilt M β Z A k j) ∂M.P.toMeasure.map (fun ω ↦ ω k) = 1 := by
    rw [integral_map hc.aemeasurable (hφ k).exp.aestronglyMeasurable]
    exact (hint k).2
  rw [Measure.map_apply hN hE, tilted_apply' _ _ (hN hE), h1, ShellTilt.shellTilt,
    withDensity_apply _ hE, ← map_normalizedShell M k 0, setLIntegral_map hE hD hN]
  refine lintegral_congr fun j ↦ ?_
  rw [div_one, exp_logTilt hA hβ hβ₁]

theorem isProbabilityMeasure_stackTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) :
    IsProbabilityMeasure (stackTilt M β Z A S) :=
  (stackTilt_spec hs hA hβ hβ₁ S).1

theorem stackTilt_absolutelyContinuous (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (S : Finset ℤ) : stackTilt M β Z A S ≪ M.P.toMeasure :=
  withDensity_absolutelyContinuous _ _

/-- The model law is absolutely continuous with respect to the tilted law. -/
theorem absolutelyContinuous_stackTilt (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) : M.P.toMeasure ≪ stackTilt M β Z A S :=
  withDensity_absolutelyContinuous' (measurable_stackDensity M β Z A S).ennreal_ofReal.aemeasurable
    (.of_forall fun _ ↦ (ENNReal.ofReal_pos.2
      (Finset.prod_pos fun _ _ ↦ tiltDensity_pos hA hβ hβ₁ _)).ne')

/-- **(e.bsD.cost)**: the second moment of the density of the tilted law. -/
theorem lintegral_rnDeriv_stackTilt_sq_le (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) :
    ∫⁻ ω, (stackTilt M β Z A S).rnDeriv M.P.toMeasure ω ^ 2 ∂M.P.toMeasure ≤
      ENNReal.ofReal (Real.exp (8 * momentConst * β ^ 2 * Z.card * S.card)) := by
  have hm := (measurable_tiltDensity M β Z A).ennreal_ofReal.pow_const 2
  obtain ⟨h₁, -, h₃⟩ := tiltDensity_moments hs hA hβ hβ₁
  have hae := Measure.rnDeriv_withDensity M.P.toMeasure
    (measurable_stackDensity M β Z A S).ennreal_ofReal
  have hone (k : ℤ) : ∫⁻ ω, ENNReal.ofReal
      (tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k))) ^ 2 ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (8 * momentConst * β ^ 2 * Z.card)) := by
    refine ((measurePreserving_normalizedCoord M k).lintegral_comp hm).trans_le ?_
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h₃)
    rw [ofReal_integral_eq_lintegral_ofReal h₁.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun j ↦ (ENNReal.ofReal_pow (tiltDensity_nonneg M β Z A j) 2).symm
  calc ∫⁻ ω, (stackTilt M β Z A S).rnDeriv M.P.toMeasure ω ^ 2 ∂M.P.toMeasure
      = ∫⁻ ω, ∏ k ∈ S, ENNReal.ofReal
          (tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k))) ^ 2 ∂M.P.toMeasure := by
        refine lintegral_congr_ae (hae.mono fun ω h ↦ ?_)
        refine (congrArg (· ^ 2) h).trans ?_
        simp only [stackDensity]
        rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦ tiltDensity_nonneg M β Z A _, Finset.prod_pow]
    _ = ∏ k ∈ S, ∫⁻ ω, ENNReal.ofReal
          (tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k))) ^ 2 ∂M.P.toMeasure :=
        lintegral_prod_eq_prod_lintegral_of_indepFun S
          (fun k (ω : ℤ → ShellField d) ↦ ENNReal.ofReal
            (tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k))) ^ 2)
          (M.shellPrefix.independent.comp (fun k j ↦ ENNReal.ofReal
            (tiltDensity M β Z A (normalizedShell M.gamma k 0 j)) ^ 2)
            fun k ↦ hm.comp (measurable_normalizedShell M.gamma k 0))
          fun k ↦ hm.comp (measurable_normalizedCoord M k)
    _ ≤ ∏ _k ∈ S, ENNReal.ofReal (Real.exp (8 * momentConst * β ^ 2 * Z.card)) :=
        Finset.prod_le_prod fun k _ ↦ hone k
    _ = _ := by
        rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        ring

/-- **(e.bsD.cost)** for the scales `[n - 3L - 10, m]` and at most `D₀^{-d} 3^{dL}` sites. -/
theorem lintegral_rnDeriv_stackTilt_sq_le_of_card (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {L : ℕ}
    (hZ : (Z.card : ℝ) ≤ ((spacing d : ℝ) ^ d)⁻¹ * ((3 : ℝ) ^ L) ^ d) {n m : ℤ} (hnm : n ≤ m) :
    ∫⁻ ω, (stackTilt M β Z A (Finset.Icc (n - 3 * L - 10) m)).rnDeriv M.P.toMeasure ω ^ 2
        ∂M.P.toMeasure ≤
      ENNReal.ofReal (Real.exp (8 * momentConst * β ^ 2 *
        (((spacing d : ℝ) ^ d)⁻¹ * ((3 : ℝ) ^ L) ^ d) * ((m : ℝ) - n + 3 * L + 11))) := by
  refine (lintegral_rnDeriv_stackTilt_sq_le hs hA hβ hβ₁ _).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hc : ((Finset.Icc (n - 3 * L - 10) m).card : ℝ) = (m : ℝ) - n + 3 * L + 11 := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by lia)]
    push_cast
    ring
  have hK := momentConst_pos
  have h0 : (0 : ℝ) ≤ (m : ℝ) - n + 3 * L + 11 := hc ▸ Nat.cast_nonneg _
  rw [hc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by positivity)) h0

end QuenchedIntermittency.ShellTiltLaw
