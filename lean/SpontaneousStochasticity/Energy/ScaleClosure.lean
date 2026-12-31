module

public import SpontaneousStochasticity.Energy.SpatialMoments

/-! # Extension of a base moment to every intermediate scale and center -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Interfaces.Energy Grad
open scoped ENNReal

/-- At every center and real scale above the integer base, stationarity,
tiling and the ceiling comparison cost at most the square root of the
one-level volume ratio. -/
theorem block_energy_extend_base {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν σ : ℝ) (hνσ : 0 ≤ ν / σ)
    (e z : Vec d) (F : ShellGradientL2 P) (m : ℤ) {r : ℝ} (hr : (m : ℝ) ≤ r)
    {K : ℝ} :
    let D (x : Vec d) (t : ℝ) (ω : ShellSequence d) := blockNormalizedEnergy ν σ
      (openCube x ((3 : ℝ) ^ t)) (blockGradientRealization e F ω)
    eLpNorm (D 0 (m : ℝ)) 64 P.toMeasure ≤ ENNReal.ofReal K →
    MemLp (D z r) 64 P.toMeasure ∧
      eLpNorm (D z r) 64 P.toMeasure ≤ ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) / 2) * K) := by
  intro D hbase
  let n := ⌈r⌉
  have hn : (r : ℝ) ≤ (n : ℝ) := Int.le_ceil r
  have hmn : m ≤ n := by exact_mod_cast hr.trans hn
  have hDn := block_energy_integer_moment (P := P) (γ := γ) (cstar := cstar) hP
    ν σ hνσ e F z m n hmn
  have hDn' : eLpNorm (D z (n : ℝ)) 64 P.toMeasure ≤ ENNReal.ofReal K := by
    simp only [D, Real.rpow_intCast] at hbase ⊢
    exact hDn.trans hbase
  have hc := block_energy_apriori_moment (P := P) (γ := γ) (cstar := cstar) hP
    ν σ e z F hn
  let C := (3 : ℝ) ^ ((d : ℝ) / 2)
  have he : (3 : ℝ) ^ (((n : ℝ) - r) * (d : ℝ) / 2) ≤ C := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (n : ℝ) - r ≤ 1 := by linarith only [Int.ceil_lt_add_one r]
    simpa only [one_mul] using
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d))
        (by norm_num : (0 : ℝ) ≤ 2))
  have hb : eLpNorm (D z r) 64 P.toMeasure ≤ ENNReal.ofReal (C * K) :=
    hc.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal he) hDn').trans_eq
      (ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)).symm)
  exact ⟨memLp_iff.mpr (hb.trans_lt ENNReal.ofReal_lt_top), hb⟩

end SpontaneousStochasticity.Energy
