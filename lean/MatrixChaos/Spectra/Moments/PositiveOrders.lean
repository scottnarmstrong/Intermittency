module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyDir
import MatrixChaos.Spectra.Moments.Cells
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Moments.Limit
import MatrixChaos.Spectra.Moments.Positive
import MatrixChaos.Spectra.Moments.Pressure
import MatrixChaos.Spectra.Moments.Recursion
import MatrixChaos.Spectra.Version.SmoothCont

/-! Lemma 12.6(ii) at the positive orders (`12-spectra.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- Clause (ii) of Lemma 12.6 at the orders `0 < q < 2d/v` (`12-spectra.tex:107`). -/
theorem energyLimit_cube_moments_of_pos (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ q : ℝ, q < 2 * d / v → 0 < q → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens),
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
      let Q := closedCube a r hr
      let Mt := fun ω => (ν ω Q / volume Q) ^ q
      AEMeasurable Mt P ∧ (∫⁻ ω, Mt ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-traceK d hd v hv0 q - ε)) ∧
      ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
        let Me := fun ω => (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ Q / volume Q) ^ q
        AEMeasurable Me P ∧ (∫⁻ ω, Me ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-energyK v q - ε)) := by
  let : NeZero d := ⟨by omega⟩
  intro v hv0 q hqv hq ε hε
  obtain ⟨C, hC, h⟩ := Spectra.lintegral_energyLimit_cube_rpow_le hd hS hΩ hβ k₀ hq hqv
  refine ⟨C, hC, fun φ hφ Ω _ P _ X hX ν dens hν a r hr hr1 => ?_⟩
  obtain ⟨E, hE⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hφ hX β
  intro Q
  have hQ : MeasurableSet Q := Spectra.measurableSet_tiltCube a hr
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := energyLimit_closedCube_volume a hr
  have hrd : 0 < r ^ d := pow_pos hr d
  have hle : ∫⁻ ω, (ν ω Q / volume Q) ^ q ∂P ≤ ENNReal.ofReal (C * r ^ (-energyK v q - ε)) := by
    have he (ω : Ω) : (ν ω Q / volume Q) ^ q = ENNReal.ofReal (r ^ (-(d * q))) * ν ω Q ^ q := by
      rw [hvol, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_inv_of_pos hrd,
        ENNReal.ofReal_rpow_of_pos (inv_pos.2 hrd), Real.inv_rpow hrd.le, ← Real.rpow_natCast_mul hr.le,
        ← Real.rpow_neg hr.le, mul_comm]
    simp only [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h φ hφ P X hX ν dens hν a r hr hr1) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hr]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  refine ⟨((Spectra.aemeasurable_energyLimit_apply hν hE hQ).div_const _).pow_const _, ?_,
    fun ξ hξ => ⟨((Spectra.aemeasurable_energyDir_apply hν hE hξ hQ
      (Spectra.isBounded_tiltCube a hr)).div_const _).pow_const _, ?_⟩⟩
  · rw [Spectra.traceK_eq_energyK hd hv0 hq.le]
    exact hle
  · refine le_trans (lintegral_mono fun ω => ?_) hle
    gcongr
    exact Spectra.energyDir_le_trace (hν.1 ω) hξ

end MatrixChaos
