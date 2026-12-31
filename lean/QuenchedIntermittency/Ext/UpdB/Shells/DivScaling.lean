module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Shell.ScaleLaw
import QuenchedIntermittency.Ext.UpdB.Shells.ClosedBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import AnomalousScaling.Exports.ShellPolish

/-!
# Rescaling divergence potentials

The divergence-form scaling in Step A1 of `sections/13-bshells.tex`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- Under (j(x) \mapsto A j(x/r)), a bounded divergence potential rescales
by (Ar), and its distributional divergence is the rescaled shell. -/
theorem divFormShell_rescale_potential {d : ℕ} {j : ShellField d} {M A r : ℝ}
    (hj : IsDivFormShell j M) (hA : 0 < A) (hr : 0 < r) :
    ∃ T : Vec d → Fin d → Fin d → Fin d → ℝ,
      AEStronglyMeasurable T volume ∧
      eLpNorm (fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2)) ⊤ volume ≤
        ENNReal.ofReal (A * r * M) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ a b : Fin d,
        ∫ x, (ShellField.rescale A r⁻¹ j).val.1 x a b * φ x =
          -∑ c, ∫ x, T x a b c * fderiv ℝ φ x (Pi.single c 1) := by
  obtain ⟨hb, T, hT, hbound, hdiv⟩ := hj
  let S (x : Vec d) (a b c : Fin d) : ℝ := (A * r) * T (r⁻¹ • x) a b c
  have hqm := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_ne_zero hr.ne')
  have hS : AEStronglyMeasurable S volume :=
    (hT.comp_quasiMeasurePreserving hqm).const_smul (A * r)
  refine ⟨S, hS, ?_, ?_⟩
  · have hM : 0 ≤ M := (add_nonneg
      (add_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _) (ShellField.matrixDerivativeNorm_nonneg _))
      (ShellField.matrixSecondDerivativeNorm_nonneg _)).trans (hb 0)
    let N (u : Fin d → Fin d → Fin d → ℝ) :=
      Real.sqrt (∑ a, ∑ b, ∑ c, u a b c ^ 2)
    have hNc : Continuous N :=
      Continuous.sqrt (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
        continuous_finsetSum _ fun c _ ↦
          ((continuous_apply c).comp ((continuous_apply b).comp (continuous_apply a))).pow 2)
    change eLpNorm (fun x ↦ N (S x)) ⊤ volume ≤ _
    change eLpNorm (fun x ↦ N (T x)) ⊤ volume ≤ _ at hbound
    rw [eLpNorm_exponent_top (hNc.comp_aestronglyMeasurable hT)] at hbound
    rw [eLpNorm_exponent_top (hNc.comp_aestronglyMeasurable hS)]
    apply eLpNormEssSup_le_of_ae_bound
    have ht := ae_le_eLpNormEssSup (μ := volume) (f := fun x ↦ N (T x))
    have hN : ∀ᵐ x ∂volume, N (T x) ≤ M := by
      filter_upwards [ht] with x hx
      exact (ENNReal.ofReal_le_ofReal_iff hM).1
        ((Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm.trans_le (hx.trans hbound))
    filter_upwards [hqm.ae hN] with x hx
    have hmul : N (S x) = (A * r) * N (T (r⁻¹ • x)) := by
      simp only [N, S, mul_pow, ← Finset.mul_sum]
      rw [← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA.le hr.le)]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change N (S x) ≤ _
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hA.le hr.le)
  · intro φ hφ hφc a b
    let ψ (x : Vec d) := φ (r • x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const_smul r)
    have hψc : HasCompactSupport ψ := hφc.comp_smul hr.ne'
    let J (x : Vec d) := (ShellField.rescale A r⁻¹ j).val.1 x a b * φ x
    let V (c : Fin d) (x : Vec d) := S x a b c * fderiv ℝ φ x (Pi.single c 1)
    have hJ (x : Vec d) : J (r • x) = A * (j.val.1 x a b * ψ x) := by
      change ((A • j (r⁻¹ • (r • x))) a b) * φ (r • x) = _
      rw [inv_smul_smul₀ hr.ne']
      simp only [Matrix.smul_apply, smul_eq_mul, ψ, mul_assoc]
    have hV (c : Fin d) (x : Vec d) :
        V c (r • x) = A * (T x a b c * fderiv ℝ ψ x (Pi.single c 1)) := by
      change (A * r) * T (r⁻¹ • (r • x)) a b c * fderiv ℝ φ (r • x) (Pi.single c 1) = _
      rw [inv_smul_smul₀ hr.ne', show fderiv ℝ ψ x = r • fderiv ℝ φ (r • x) from fderiv_comp_smul r]
      rw [smul_apply, smul_eq_mul]
      ring
    change (∫ x, J x) = -∑ c, ∫ x, V c x
    let B : ℝ := (r ^ Module.finrank ℝ (Vec d))⁻¹
    have hB : B ≠ 0 := by dsimp only [B]; positivity
    have hJI : B * (∫ x, J x) = A * ∫ x, j.val.1 x a b * ψ x := by
      rw [← smul_eq_mul, ← Measure.integral_comp_smul_of_nonneg volume J r (hR := hr.le)]
      simp_rw [hJ, integral_const_mul]
    have hVI (c : Fin d) : B * (∫ x, V c x) =
        A * ∫ x, T x a b c * fderiv ℝ ψ x (Pi.single c 1) := by
      rw [← smul_eq_mul, ← Measure.integral_comp_smul_of_nonneg volume (V c) r (hR := hr.le)]
      simp_rw [hV, integral_const_mul]
    apply mul_left_cancel₀ hB
    rw [mul_neg, Finset.mul_sum, hJI, hdiv ψ hψ hψc a b, mul_neg, Finset.mul_sum]
    simp_rw [hVI]

/-- Almost surely, every shell is a rescaled element of a closed set which contains the shell of
index zero almost surely. -/
theorem ae_exists_rescaled_shell {d : ℕ} (M : ABKModel d) {S : Set (ShellField d)}
    (hS : IsClosed S) (h₀ : ∀ᵐ ω ∂M.P.toMeasure, ω 0 ∈ S) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℤ, ∃ j ∈ S,
      ω k = ShellField.rescale ((3 : ℝ) ^ (M.gamma * (k : ℝ))) ((3 : ℝ) ^ k)⁻¹ j := by
  refine ae_all_iff.2 fun k ↦ ?_
  let R (ω : ℤ → ShellField d) :=
    ShellField.rescale ((3 : ℝ) ^ (M.gamma * (k : ℝ)))⁻¹ ((3 : ℝ) ^ k) (ω k)
  have hR : Measurable R :=
    (ShellField.continuous_rescale _ _).measurable.comp (ShellField.measurable_shellCoordinate k)
  have hscaled : ∀ᵐ ω ∂M.P.toMeasure, R ω ∈ S := by
    apply (ae_map_iff hR.aemeasurable hS.measurableSet).1
    rw [show M.P.toMeasure.map R = M.P.toMeasure.map (fun ω ↦ ω 0) from
      AnomalousScaling.Prelim.Shell.map_normalizedShell_eq_zero M k]
    exact (ae_map_iff (ShellField.measurable_shellCoordinate 0).aemeasurable hS.measurableSet).2 h₀
  filter_upwards [hscaled] with ω hω
  refine ⟨R ω, hω, ShellField.ext fun x ↦ ?_⟩
  change ω k x = (3 : ℝ) ^ (M.gamma * (k : ℝ)) • (((3 : ℝ) ^ (M.gamma * (k : ℝ)))⁻¹ •
    ω k ((3 : ℝ) ^ k • (((3 : ℝ) ^ k)⁻¹ • x)))
  rw [smul_inv_smul₀ (by positivity), smul_inv_smul₀ (by positivity)]

/-- A divergence-form shell-zero bound gives a potential on every shell on
one event of probability one (Step A1, equation `e.bsA.pot`). -/
theorem ae_divFormShell_potentials {d : ℕ} (M : ABKModel d) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M₁) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℤ,
      ∃ T : Vec d → Fin d → Fin d → Fin d → ℝ,
        AEStronglyMeasurable T volume ∧
        eLpNorm (fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2)) ⊤ volume ≤
          ENNReal.ofReal (M₁ * (3 : ℝ) ^ ((1 + M.gamma) * (k : ℝ))) ∧
        ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ a b : Fin d,
          ∫ x, (ω k).val.1 x a b * φ x =
            -∑ c, ∫ x, T x a b c * fderiv ℝ φ x (Pi.single c 1) := by
  filter_upwards [ae_exists_rescaled_shell M (isClosed_divFormShell d hM₁) h₀] with ω hω k
  obtain ⟨j, hj, he⟩ := hω k
  have hscale : (3 : ℝ) ^ (M.gamma * (k : ℝ)) * (3 : ℝ) ^ k * M₁ =
      M₁ * (3 : ℝ) ^ ((1 + M.gamma) * (k : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show M.gamma * (k : ℝ) + k = (1 + M.gamma) * k by ring, mul_comm]
  rw [he, ← hscale]
  exact divFormShell_rescale_potential hj (by positivity) (by positivity)

end QuenchedIntermittency
