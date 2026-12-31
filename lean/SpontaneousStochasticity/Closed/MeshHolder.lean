module

public import SpontaneousStochasticity.Closed.ViscosityMesh
public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Closed.MeshMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Hölder factors on the viscosity mesh

The supremum of the common Hölder factors on a finite mesh is controlled
by their eighth-dimension moment. The same bound applies to all loads.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces.Strongrate
open MeasureTheory Resolvent Set
open scoped ENNReal BigOperators

/-- Finite-mesh version of the all-load Hölder bound from l.holder.moments. -/
theorem closedMesh_holder_cond (h_holder : holderMomentsStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ γ₀)
      (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ (lam : Ioi (0 : ℝ)) (a : ℝ) (ha : 0 < a), a ≤ 1 → ∀ r : ℕ,
        ∃ B : ShellSequence d → ℝ≥0∞, Measurable B ∧
          (∀ j, B j ≠ ⊤) ∧
          (∫⁻ j, B j ∂P.toMeasure) ≤
            ENNReal.ofReal (C * (1 + (lam : ℝ)⁻¹) * (2 : ℝ) ^ ((r : ℝ) / (8 * d))) ∧
          ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
            ∀ (i : Fin (2 ^ r + 1)) (adjoint : Bool) (f : KilledBoundedLoad (openCube (0 : Vec d) 3)),
              let v := killedResolventRep hd ⟨hγ, hsmall.trans hcap⟩
                (if adjoint then killedNegateSample ⟨j, hj⟩ else ⟨j, hj⟩)
                0 zero_lt_three (closedMeshViscosity a ha r i).property lam.property.le f.1 f.2
              (⨆ x, ENNReal.ofReal |v x|) +
                  Pairing.pairingHolderSeminormOn (closure (openCube (0 : Vec d) 3)) (1 / 2)
                    (Pairing.pairingClosedMapExtension v) ≤
                B j * eLpNorm f.1 ∞ (volume.restrict (openCube (0 : Vec d) 3)) := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨C, γ₀, hC, hγ₀, hcap, h⟩ := h_holder d cstar hd hcstar
  let p : ℝ := 8 * d
  have hp : 1 ≤ p := by
    have hdd : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [p]
    linarith
  refine ⟨(2 : ℝ) ^ p⁻¹ * C, γ₀, mul_pos (by positivity) hC, hγ₀, hcap, ?_⟩
  intro γ hγ hsmall P hP lam a ha ha₁ r
  let t (i : Fin (2 ^ r + 1)) := closedMeshViscosity a ha r i
  have hex (i : Fin (2 ^ r + 1)) := h γ hγ hsmall P hP (t i) lam
    ((closedMeshViscosity_mem a ha r _ (Nat.le_of_lt_succ i.isLt)).2.trans ha₁)
  choose H hHm hH₁ hHp hHaus using hex
  let B (j : ShellSequence d) := ⨆ i : Fin (2 ^ r + 1), ENNReal.ofReal (H i j)
  have hB : Measurable B := by
    simpa only [B, iSup_apply, Function.comp_apply] using
      (Measurable.iSup fun i => ENNReal.measurable_ofReal.comp (hHm i))
  refine ⟨B, hB, fun j => ?_, ?_, ?_⟩
  · have hb : B j ≤ ∑ i : Fin (2 ^ r + 1), ENNReal.ofReal (H i j) :=
      iSup_le fun i => Finset.single_le_sum (f := fun i => ENNReal.ofReal (H i j))
        (fun _ _ => zero_le) (Finset.mem_univ i)
    exact (hb.trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)).ne
  · have hLp (i : Fin (2 ^ r + 1)) :
        (∫⁻ j, ENNReal.ofReal (H i j) ^ p ∂P.toMeasure) ^ p⁻¹ ≤
          ENNReal.ofReal (C * (1 + (lam : ℝ)⁻¹)) := by
      have ht (j) : ‖H i j‖ₑ = ENNReal.ofReal (H i j) := by
        rw [← ofReal_norm, Real.norm_of_nonneg (zero_le_one.trans (hH₁ i j))]
      have hnorm := hHp i
      have hp0 : (8 : ℝ≥0∞) * d ≠ 0 := mul_ne_zero (by norm_num)
        (by exact_mod_cast (show d ≠ 0 by omega))
      have hpt : (8 : ℝ≥0∞) * d ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.ofNat_ne_top) (ENNReal.natCast_ne_top d)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hHm i).aestronglyMeasurable] at hnorm
      simpa only [ht, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, one_div, p]
        using hnorm
    have hmax := closed_lintegral_finSup_le_moment P.toMeasure
      (fun i j => ENNReal.ofReal (H i j)) (fun i => (ENNReal.measurable_ofReal.comp (hHm i)).aemeasurable)
      hp _ hLp
    change (∫⁻ j, B j ∂P.toMeasure) ≤ _ at hmax
    apply hmax.trans
    have hcard : (Fintype.card (Fin (2 ^ r + 1)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ r) := by
      rw [Fintype.card_fin, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      norm_num only [ENNReal.ofReal_ofNat]
      push_cast
      rw [two_mul]
      exact add_le_add_right (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (n := r)) _
    apply (mul_le_mul' (ENNReal.rpow_le_rpow hcard (by positivity)) le_rfl).trans_eq
    rw [ENNReal.ofReal_rpow_of_pos (x := (2 : ℝ) * (2 : ℝ) ^ r) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    change (2 : ℝ) ^ p⁻¹ * (2 : ℝ) ^ ((r : ℝ) * p⁻¹) * (C * (1 + (lam : ℝ)⁻¹)) =
      (2 : ℝ) ^ p⁻¹ * C * (1 + (lam : ℝ)⁻¹) * (2 : ℝ) ^ ((r : ℝ) / p)
    rw [div_eq_mul_inv]
    ac_rfl
  · have hAE := ae_all_iff.mpr hHaus
    filter_upwards [hAE] with j hj
    let i0 : Fin (2 ^ r + 1) := ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨hreg, _⟩ := hj i0
    refine ⟨hreg, ?_⟩
    intro i adjoint f
    obtain ⟨_, hi⟩ := hj i
    exact (hi adjoint f).trans (mul_le_mul' (le_iSup (fun i => ENNReal.ofReal (H i j)) i) le_rfl)

end SpontaneousStochasticity.Closed
