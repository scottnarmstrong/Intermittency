module

public import LagrangianIntermittency.Peclet.Stream.Defs
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The Hölder seminorm of the stream is at most the sum over its shells (`05:27-28`)

The series `k_m = ∑_{r ≥ 0} j_{m-r}` converges locally uniformly on the event `LowerTailGood`
(`AnomalousScaling.coeffField`), so `[k_m]_{C^{0,α}(U)} ≤ ∑_r [j_{m-r}]_{C^{0,α}(U)}`; off that
event the coefficient field is the constant `ν I` and the seminorm vanishes.
-/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator Pointwise

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem listream_norm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Mat d) :
    matrixOperatorNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, matrixOperatorNorm (A i) := by
  simp only [matrixOperatorNorm_eq_l2_opNorm]
  exact norm_sum_le _ _

private theorem listream_exists_mem_cube (x : Vec d) :
    ∃ ell : ℤ, x ∈ openCubeSet (originCube d ell) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
  refine ⟨N, ?_⟩
  have h : x ∈ cube (0 : Vec d) (N : ℤ) := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_natCast]
    have : (N : ℝ) < 3 ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num)
    linarith
  rwa [cube, zero_vadd] at h

/-- `[a_m]_{C^{0,α}(U)} ≤ ∑_{r} [j_{m-r}]_{C^{0,α}(U)}`. -/
theorem listream_holder_coeffField_le (α : ℝ) (U : Set (Vec d)) (ν : ℝ) (m : ℤ)
    (ω : ℤ → ShellField d) :
    holderSeminorm α U (fun x ↦ coeffField ν m ω x) ≤
      ∑' r : ℕ, holderSeminorm α U (fun x ↦ ω (m - r) x) := by
  unfold coeffField
  by_cases hω : Cutoff.LowerTailGood ω
  swap
  · simp only [hω, dite_false, RegCoeffField.constRegCoeffField_apply, sub_self,
      matrixOperatorNorm_zero, zero_div, ENNReal.ofReal_zero, holderSeminorm]
    simp
  simp only [hω, dite_true]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  set t := vecNorm (x - y) ^ α
  let A : ℕ → Mat d := fun r ↦ ω (m - r) x - ω (m - r) y
  set C : Vec d → Mat d := fun w ↦ (Cutoff.cutoff m ⟨ω, hω⟩).toFun w with hC
  have hent : ∀ (w : Vec d) (i k : Fin d), Tendsto
      (fun q : ℕ ↦ ∑ r ∈ Finset.range q, ω (m - r) w i k) atTop (𝓝 (C w i k)) := by
    intro w i k
    obtain ⟨ell, hell⟩ := listream_exists_mem_cube w
    have h := (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry hω ell m i k).tendsto_at
      hell
    simpa only [Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc, hC,
      Cutoff.cutoff_apply_entry] using h
  have hconv : Tendsto (fun q : ℕ ↦ ∑ r ∈ Finset.range q, A r) atTop (𝓝 (C x - C y)) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun k ↦ ?_
    have h := (hent x i k).sub (hent y i k)
    simpa [A, Finset.sum_sub_distrib, Matrix.sum_apply] using h
  have hcut : (fun x ↦ (Cutoff.coefficientCutoff ν m ⟨ω, hω⟩).toFun x) x -
      (fun x ↦ (Cutoff.coefficientCutoff ν m ⟨ω, hω⟩).toFun x) y = C x - C y := by
    simp only [Cutoff.coefficientCutoff_apply, hC]
    abel
  rw [hcut]
  have hlim : Tendsto (fun q : ℕ ↦ ENNReal.ofReal (matrixOperatorNorm (∑ r ∈ Finset.range q, A r) / t))
      atTop (𝓝 (ENNReal.ofReal (matrixOperatorNorm (C x - C y) / t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((ShellField.continuous_matrixOperatorNorm.tendsto _).comp hconv |>.div_const t)
  refine le_of_tendsto' hlim fun q ↦ ?_
  calc ENNReal.ofReal (matrixOperatorNorm (∑ r ∈ Finset.range q, A r) / t)
      ≤ ENNReal.ofReal (∑ r ∈ Finset.range q, matrixOperatorNorm (A r) / t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (listream_norm_sum_le _ _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
    _ = ∑ r ∈ Finset.range q, ENNReal.ofReal (matrixOperatorNorm (A r) / t) := by
        exact ENNReal.ofReal_sum_of_nonneg fun r _ ↦
          div_nonneg (matrixOperatorNorm_nonneg _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
    _ ≤ ∑ r ∈ Finset.range q, holderSeminorm α U (fun x ↦ ω (m - r) x) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
    _ ≤ _ := ENNReal.sum_le_tsum _

end LagrangianIntermittency
