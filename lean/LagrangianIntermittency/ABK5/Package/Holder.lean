module

public import AnomalousScaling.Exports.LagrangianP2

/-!
# (5.13) at a general Hölder datum

ABK26 (5.13) in the form Lemma 13.1(b) uses it: on `Q(y + □_n, ε)` with injection constant `CA`, if the datum has
`[g]_{C^{0,1/2}(y+□_n)} ≤ Λ 3^{n/2}` then `‖u_m(·, y+□_n, g) − v(·, y+□_n, g)‖_{L^∞} ≤ CA ε Λ τ_n`, with
`τ_n = exitTimeScale M n = 3^{2n}/σ̄_n`. The constant of the event `Q` is the injection constant of the theorem
(`Creg` is fixed first, as in `liabk5_package`).

Adapted from the Superdiffusion library, `Algsuperdiff/Section5/Provider/ExitTimeHomogenization.lean`:
`rpow_three_neg_eq`, `rpow_three_half_sq`.
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Homogenization MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

private theorem liabk5_rpow3_neg (n : ℤ) : Real.rpow 3 (-(n : ℝ)) = ((3 : ℝ) ^ n)⁻¹ := by
  show (3 : ℝ) ^ (-(n : ℝ)) = ((3 : ℝ) ^ n)⁻¹
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  exact Real.rpow_intCast 3 n

private theorem liabk5_rpow3_half_sq (n : ℤ) :
    Real.rpow 3 ((n : ℝ) / 2) * Real.rpow 3 ((n : ℝ) / 2) = (3 : ℝ) ^ n := by
  show (3 : ℝ) ^ ((n : ℝ) / 2) * (3 : ℝ) ^ ((n : ℝ) / 2) = (3 : ℝ) ^ n
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show (n : ℝ) / 2 + (n : ℝ) / 2 = ((n : ℤ) : ℝ) by ring, Real.rpow_intCast]

/-- **(5.13) at a Hölder datum** (Lemma 13.1(b)): constants `γ₀, CA` depending on `d, c*, Creg` only. -/
theorem liabk5_sup_comparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma0 CA : ℝ, 0 < gamma0 ∧ 0 < CA ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
      ∀ ep : ℝ, ep ∈ Set.Ioc (0 : ℝ) (1 / 4) → ∀ (n : ℤ) (y : Vec d) (g : Vec d → Vec d) (Λ : ℝ),
      holderSeminormOn (cubeSetAt y n) (1 / 2) g ≤ ENNReal.ofReal (Λ * Real.rpow 3 ((n : ℝ) / 2)) →
      0 ≤ Λ →
      ∀ omega ∈ qEvent M Creg CA n y ep, ∀ m : ℤ, n ≤ m →
      ∀ u v : H1Function (cubeSetAt y n),
        IsDirichletSolutionAt ((Cutoff.coefficientCutoff M.nu m omega).toCoeffField) y n u g →
        IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M n : ℝ) • (1 : Mat d)) y n v g →
        eLpNorm (fun x => u.toFun x - v.toFun x) ⊤ (volume.restrict (cubeSetAt y n)) ≤
          ENNReal.ofReal (CA * ep * Λ * exitTimeScale M n) := by
  obtain ⟨gamma0, CA, hg0, hCA, hseal⟩ :=
    Algsuperdiff.Frozen.Section5.injection_in_L_infty_v2 d cstar hcstar Creg hCreg
  refine ⟨gamma0, CA, hg0, hCA, ?_⟩
  intro M hcs hg ep hep n y g Λ hH hΛ omega homega m hm u v hu hv
  obtain ⟨h1, -⟩ := hseal M hcs hg ep hep n y g omega homega m hm u v hu hv
  have hsig : (0 : ℝ) < (Annealed.sigmaBar M n : ℝ) := Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M n
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hrpos : (0 : ℝ) < Real.rpow 3 ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hrneg : (0 : ℝ) < Real.rpow 3 (-(n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hTpos : 0 < exitTimeScale M n := exitTimeScale_pos M n
  have hprod : ENNReal.ofReal (CA * ep * Real.rpow 3 ((n : ℝ) / 2)) *
      holderSeminormOn (cubeSetAt y n) (1 / 2) g ≤
        ENNReal.ofReal ((Annealed.sigmaBar M n : ℝ) * Real.rpow 3 (-(n : ℝ))) *
          ENNReal.ofReal (CA * ep * Λ * exitTimeScale M n) := by
    refine le_trans (mul_le_mul_right hH _) ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCA.le hep.1.le) hrpos.le),
      ← ENNReal.ofReal_mul (mul_nonneg hsig.le hrneg.le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [liabk5_rpow3_neg, exitTimeScale]
    rw [← liabk5_rpow3_half_sq n]
    have ha : Real.rpow 3 ((n : ℝ) / 2) ≠ 0 := hrpos.ne'
    have hs : (Annealed.sigmaBar M n : ℝ) ≠ 0 := hsig.ne'
    field_simp
  have hne0 : ENNReal.ofReal ((Annealed.sigmaBar M n : ℝ) * Real.rpow 3 (-(n : ℝ))) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hsig hrneg
  exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).1 (le_trans h1 hprod)

end LagrangianIntermittency
