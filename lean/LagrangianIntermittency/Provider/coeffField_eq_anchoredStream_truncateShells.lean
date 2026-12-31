module

public import AnomalousScaling.Frozen.Defs.coeffField
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import LagrangianIntermittency.Diffusion.Encoding.Partial
import SpontaneousStochasticity.Viscous.Data.Series
import IntermittentField.Inviscid.Bridge.Cutoff

/-! Proof of the theorem `LagrangianIntermittency.coeffField_eq_anchoredStream_truncateShells`
(`sections/07-diffusion.tex:9-11`). With `t = m⁺`, `n = m⁻`, the partial sums of the cutoff `k_m` of `ω` over
`t + N` terms are `∑_{r<t} ω_{r+1}(x)` plus the partial sums of the nonpositive shells of `ω^{(m)}` over
`n + N` terms, and the smooth series of `ω^{(m)}` is the finite sum `∑_{r<t} (ω_{r+1}(x) - ω_{r+1}(0))`; so
`K = ∑_{r<t} ω_{r+1}(0)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem coeffField_eq_anchoredStream_truncateShells {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : ℝ)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ∃ K : Mat d, K.transpose = -K ∧ ∀ x : Vec d,
      (coeffField ν m ω).toFun x = ν • (1 : Mat d) +
        anchoredStream hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ x + K := by
  have hgood := Gauge.lowerTailGood_of_omegaReg hγ.1 ⟨ω, hω⟩
  have hz (k : ℤ) (hk : m < k) (x : Vec d) : truncateShells m ω k x = 0 := by
    simp only [truncateShells, not_le.2 hk, ite_false]; rfl
  have hl (k : ℤ) (hk : k ≤ m) : truncateShells m ω k = ω k := by simp [truncateShells, hk]
  refine ⟨∑ r ∈ Finset.range m.toNat, ω ((r : ℤ) + 1) 0, ?_, fun x ↦ ?_⟩
  · ext i k
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ ShellField.skew_entry _ _ k i
  set t := m.toNat
  set n := (-m).toNat
  have ht : t = m.toNat := rfl
  have hn : n = (-m).toNat := rfl
  have hmtn : (t : ℤ) = m + n := by omega
  have hcoeff : (coeffField ν m ω).toFun x = ν • (1 : Mat d) + Cutoff.cutoff m ⟨ω, hgood⟩ x := by
    rw [IntermittentField.ivbridge_coeffField_split]
    congr 1
    simp only [coeffField, dite_eq_left hgood, Cutoff.coefficientCutoff_apply, zero_smul, zero_add]
  -- the smooth series is a finite sum
  have hsm : Viscous.anchoredStream_smooth ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ x
      = ∑ r ∈ Finset.range t, (ω ((r : ℤ) + 1) x - ω ((r : ℤ) + 1) 0) := by
    have h1 := ((Viscous.anchoredStream_smooth_tendstoLocallyUniformly hγ
      ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩).tendstoLocallyUniformlyOn.tendsto_at
        (Set.mem_univ x))
    refine tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat t))
      (tendsto_const_nhds.congr fun N ↦ ?_)
    simp only [Function.comp_apply]
    rw [add_comm N t, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range N) fun s _ ↦ ?_, add_zero]
    · exact (Finset.sum_congr rfl fun r hr ↦ by
        rw [hl _ (by have := Finset.mem_range.1 hr; omega)]).symm
    · change truncateShells m ω (((t + s : ℕ) : ℤ) + 1) x - truncateShells m ω (((t + s : ℕ) : ℤ) + 1) 0 = 0
      rw [hz _ (by omega), hz _ (by omega), sub_zero]
  -- the descending partial sums of `ω` and of `ω^{(m)}`
  have hC := (tendsto_range_sum_cutoff hgood m x).comp (tendsto_add_atTop_nat t)
  have hR := ((Viscous.anchoredStream_rough_tendstoLocallyUniformly hγ
    ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩).tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)).comp (tendsto_add_atTop_nat n)
  have hS : ∑ r ∈ Finset.range t, ω (m - (r : ℤ)) x = ∑ r ∈ Finset.range t, ω ((r : ℤ) + 1) x := by
    rw [← Finset.sum_range_reflect (fun r ↦ ω ((r : ℤ) + 1) x) t]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.1 hr
      rw [show m - (r : ℤ) = ((t - 1 - r : ℕ) : ℤ) + 1 by omega]
  have hlim := tendsto_nhds_unique hC ((hR.const_add (∑ r ∈ Finset.range t, ω ((r : ℤ) + 1) x)).congr
    fun N ↦ ?_)
  · rw [hcoeff, hlim]
    change _ = _ + (Viscous.anchoredStream_rough _ x + Viscous.anchoredStream_smooth _ x) + _
    rw [hsm, Finset.sum_sub_distrib]
    abel
  · simp only [Function.comp_apply]
    symm
    rw [add_comm N t, Finset.sum_range_add, hS, add_comm N n, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_eq_zero (s := Finset.range n) fun s hs ↦ ?_, zero_add]
    · exact Finset.sum_congr rfl fun u _ ↦ by
        rw [hl _ (by omega)]
        rw [show m - ((t + u : ℕ) : ℤ) = -((n + u : ℕ) : ℤ) by omega]
    · change truncateShells m ω (-(s : ℤ)) x = 0
      exact hz _ (by have := Finset.mem_range.1 hs; omega) x

end LagrangianIntermittency.Provider
