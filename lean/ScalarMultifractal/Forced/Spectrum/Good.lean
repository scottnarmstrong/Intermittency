module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Ext.Local.Tail
import IntermittentField.Inviscid.Balance.LpLim.Cauchy
import Mathlib.Analysis.SpecificLimits.Normed
import QuenchedIntermittency.Common.Rates.BorelCantelli

/-!
# The errors of all small cells of a cube (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197, 209-211`. Along any sequence of viscosities, almost surely
the errors `1 + e(V; K)` of the cubes `V = z + □_r`, for the cells of scale `n = m' - N` of
`x + □_{m'}` and `r ∈ {n, n + 3}`, are at most `C (N + 1)⁶` for infinitely many `ν_j` and `K`, for
all large `N`: the tail of one error is exponential, so Borel–Cantelli applies to the `3^{dN}`
cells.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open AnomalousScaling.TwoLevel (shellBand coeffField_eq_add_shellBand ncard_cellIndex_eq_pow)
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- A power of `N` is absorbed by `3^{εN}`. -/
theorem eventually_mul_pow_le_rpow (A : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, A * ((N : ℝ) + 1) ^ k ≤ (3 : ℝ) ^ (ε * N) := by
  have h3 : 1 < (3 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have h :=
    ((tendsto_pow_const_div_const_pow_of_one_lt k h3).comp (tendsto_add_atTop_nat 1)).const_mul
    (A * (3 : ℝ) ^ ε)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const one_pos] with N hN
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ] at hN
  have h0 : 0 < ((3 : ℝ) ^ ε) ^ N := by positivity
  have h1 : 0 < (3 : ℝ) ^ ε := by positivity
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have e : A * (3 : ℝ) ^ ε * (((N : ℝ) + 1) ^ k / (((3 : ℝ) ^ ε) ^ N * (3 : ℝ) ^ ε)) =
      A * ((N : ℝ) + 1) ^ k / ((3 : ℝ) ^ ε) ^ N := by field_simp
  rwa [e, div_le_one h0] at hN

/-- The error of one cube, for infinitely many viscosities and cutoffs. -/
private theorem measure_cubeError_le (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ γ (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (x : Vec d) (r : ℤ) (t : ℝ), 1 ≤ t →
      M.P.toMeasure {ω | ¬∃ᶠ j in atTop, ∃ᶠ K : ℤ in atTop,
        1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K x r (1 / 32) ω ≤
          C * (1 + t) ^ 6} ≤
        ENNReal.ofReal (C * Real.exp (-t)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, hγ₀, H⟩ := exlocal_tail_cube d hd hcstar
  obtain ⟨C, hC, H⟩ := H 1 le_rfl
  refine ⟨γ₀, C, hγ₀, hC, fun γ M hM hrot hγ ν x r t ht ↦ ?_⟩
  let S (j : ℕ) (K : ℤ) : Set (ℤ → ShellField d) := {ω | C * (1 + t) ^ 6 <
    1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K x r (1 / 32) ω}
  have hS (j : ℕ) (K : ℤ) (hK : r ≤ K) : M.P.toMeasure (S j K) ≤
    ENNReal.ofReal (C * Real.exp (-t)) := by
    have h := H γ { M with nu := (ν j).1, nu_pos := (ν j).2 } hM hrot hγ hK x t ht
    rw [one_mul] at h
    refine le_of_eq_of_le (congrArg _ (Set.ext fun ω ↦ ?_)) h
    have e : Root.rootCutoffShift (ν j).1 1 x r K ω = volumeAverageMat (cube x r)
      (shellBand ω r K) := by
      rw [Root.rootCutoffShift, ite_eq_left hK, compare_rotCube_one]
      congr 1
      funext y
      rw [coeffField_eq_add_shellBand _ ω r K, add_sub_cancel_left]
    simp only [S, cubeError, Set.mem_ofPred_eq, e]
    rfl
  have hS' (j : ℕ) : M.P.toMeasure (⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), S j n) ≤
    ENNReal.ofReal (C * Real.exp (-t)) :=
    ivbal_measure_liminf_le (S := fun n : ℕ ↦ S j n) (n₀ := r.toNat) fun n hn ↦ hS j n (by omega)
  refine (measure_mono fun ω hω ↦ ?_).trans (ivbal_measure_liminf_le
    (S := fun j ↦ ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), S j n) (n₀ := 0) fun j _ ↦ hS' j)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (not_frequently.1 hω)
  refine Set.mem_iUnion.2 ⟨J, Set.mem_iInter₂.2 fun j hj ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (not_frequently.1 (hJ j hj)))
  exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ not_le.1 (hN n hn)⟩

/-- **The errors of the cells.** -/
theorem ae_eventually_cubeError_le (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ γ (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (x : Vec d) (m' s : ℤ), ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop,
        ∀ z ∈ cellIndex d (m' - N) m', ∃ᶠ j in atTop, ∃ᶠ K : ℤ in atTop,
          1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K (x + latticePt (m' - N) z)
            (m' - N + s) (1 / 32) ω ≤
            C * ((N : ℝ) + 1) ^ 6 := by
  obtain ⟨γ₀, C, hγ₀, hC, H⟩ := measure_cubeError_le d hd hcstar
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (d + 1) * Real.log 3 + 2 with hA
  refine ⟨γ₀, C * A ^ 6, hγ₀, by positivity, fun γ M hM hrot hγ ν x m' s ↦ ?_⟩
  let t (N : ℕ) : ℝ := (d + 1) * Real.log 3 * N + 1
  have ht (N : ℕ) : 1 ≤ t N := le_add_of_nonneg_left (by positivity)
  let B (N : ℕ) (z : Fin d → ℤ) : Set (ℤ → ShellField d) := {ω | ¬∃ᶠ j in atTop, ∃ᶠ K : ℤ in atTop,
    1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K (x + latticePt (m' - N) z)
      (m' - N + s) (1 / 32) ω ≤
      C * (1 + t N) ^ 6}
  have hB (N : ℕ) : M.P.toMeasure (⋃ z ∈ cellIndex d (m' - N) m', B N z) ≤
      ENNReal.ofReal (C * Real.exp (-Real.log 3 * N)) := by
    have hfin : (cellIndex d (m' - N) m').Finite := finite_cellIndex_of_le (by omega)
    have hU : (⋃ z ∈ cellIndex d (m' - N) m', B N z) = ⋃ z ∈ hfin.toFinset, B N z := by
      simp only [Set.Finite.mem_toFinset]
    rw [hU]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ ↦
      H γ M hM hrot hγ ν (x + latticePt (m' - N) z) (m' - N + s) (t N) (ht N)).trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_cellIndex_eq_pow (by omega), nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show (m' - (m' - (N : ℤ))).toNat = N by omega]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (((3 ^ (d * N) : ℕ) : ℝ)) = Real.exp (d * Real.log 3 * N) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos three_pos]
      push_cast
      ring_nf
    rw [h3, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    simp only [t]
    linarith only
  filter_upwards [Common.qicommon_ae_eventually_notMem_exp M.P.toMeasure hl C (.of_forall hB)]
    with ω hω
  filter_upwards [hω] with N hN z hz
  have h : ω ∉ B N z := fun h ↦ hN (Set.mem_iUnion₂.2 ⟨z, hz, h⟩)
  refine (not_not.1 h).mono fun j hj ↦ hj.mono fun K hK ↦ hK.trans ?_
  rw [mul_assoc, ← mul_pow]
  have h1 : 1 + t N ≤ A * (N + 1) := by
    have h2 : 0 ≤ (d + 1) * Real.log 3 := by positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [t, hA]
    linarith only [h2, hN0]
  have h0 := ht N
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [h0]) h1 6) hC.le

end ScalarMultifractal.Forced
