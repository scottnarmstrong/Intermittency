module

public import IntermittentField.Signed.NinthId.Subseq
public import IntermittentField.Signed.NinthId.Sel
public import IntermittentField.Signed.NinthId.Bound
import IntermittentField.Inviscid.Cells.Mean

/-!
# Identification of `T_{A_*} e`: `u⁰_0[e]` constant on `A_*` gives `T_{A_*} e = 0`

`sections/07-inviscid.tex:299-300`, without a surface integral. If `u⁰_0[e] = a` on `A_*`, then
`|U^ν - a| ≤ ∑_k |e_k| ‖u^ν_0[e_k] - u⁰_0[e_k]‖_{L^∞(D)}` a.e. on `A_*`, which tends to `0` (`u^ν → u⁰` uniformly), so
`⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩ → 0` by the cutoff bound `cnid_L_le`; with `cnid_ae_eq`, `T = 0` almost surely.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- If `u⁰_0[e]` is the constant `a` on `A_*` (and `u⁰_0` is the inviscid limit, linear in `ξ`), then
`⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩ → 0` as `ν ↓ 0`, for every test `Φ`. -/
theorem cnid_L_tendsto_zero [NeZero d] (e : Vec d) (ω : ℤ → ShellField d)
    (hlim : ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω))
    (hlin : ∀ ξ : Vec d, inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω)
    {a : ℝ} (ha : ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) (Φ : CnTest d) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ cnlim_L e ν ω Φ) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := cnid_L_le e Φ
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  set ε : Fin d → {v : ℝ // 0 < v} → ℝ≥0∞ := fun k ν ↦ eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 0)
    (cube_isDomain 0 0) (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
      (Pi.single k 1) 0 x - inviscidSolution 0 (Pi.single k 1) ω x) ⊤ (volume.restrict (cube 0 0)) with hε
  have hε0 : ∀ k, Tendsto (ε k) F (𝓝 0) := fun k ↦ (hlim (Pi.single k 1)).2.2
  set mν : {v : ℝ // 0 < v} → ℝ := fun ν ↦ ∑ k, |e k| * (ε k ν).toReal with hmν
  have hm0 : Tendsto mν F (𝓝 0) := by
    have : ∀ k, Tendsto (fun ν ↦ |e k| * (ε k ν).toReal) F (𝓝 0) := fun k ↦ by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hε0 k)).const_mul |e k|
    simpa using tendsto_finsetSum _ fun k _ ↦ this k
  have hfin : ∀ᶠ ν in F, ∀ k, ε k ν ≠ ⊤ :=
    eventually_all.2 fun k ↦ ((hε0 k).eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun ν h ↦ h.ne
  have hbd : ∀ᶠ ν in F, |cnlim_L e ν ω Φ| ≤ mν ν * C := by
    filter_upwards [hfin] with ν hν
    refine hC ν ω a (mν ν) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ?_
    have hk : ∀ k, ∀ᵐ y ∂(volume.restrict (cube (0 : Vec d) 0)), |TwoLevel.solutionFun (cube 0 0)
        (cube_isDomain 0 0) (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω
          (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y - inviscidSolution 0 (Pi.single k 1) ω y| ≤
          (ε k ν).toReal := fun k ↦ by
      filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ TwoLevel.solutionFun (cube 0 0)
        (cube_isDomain 0 0) (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω
          (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 x - inviscidSolution 0 (Pi.single k 1) ω x)
        (μ := volume.restrict (cube (0 : Vec d) 0))] with y hy
      have := hy.trans eLpNormEssSup_le_eLpNorm_top
      rw [← ofReal_norm] at this
      exact (Real.norm_eq_abs _ ▸ (ENNReal.ofReal_le_iff_le_toReal (hν k)).1 this)
    have hAD : cube (0 : Vec d) (-2) ⊆ cube (0 : Vec d) 0 := fun y hy ↦ ivcells_cube_two_subset hy
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAD (ae_all_iff.2 hk),
      ae_restrict_mem (cube_isDomain (0 : Vec d) (-2)).1.measurableSet] with y hy hyA
    have e1 : cnid_U e ν ω y - a = ∑ k, e k * (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
          (Pi.single k 1) 0 y - inviscidSolution 0 (Pi.single k 1) ω y) := by
      have := congrFun (hlin e) y
      rw [ha y hyA] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [cnid_U, this]
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)
  refine squeeze_zero_norm' (hbd.mono fun ν h ↦ by simpa using h) ?_
  simpa using hm0.mul_const C

/-- **`u⁰_0[e]` constant on `A_*` gives `T_{A_*} e = 0`** (07:299-300): for `γ ≤ γ_A`, a rotation-invariant shell
model, every `e` and every limit `T` of `cnlim_IsLimit` (any `s`, any `p > 0`), almost surely, if `u⁰_0[e]` is
constant on `A_*` then `T = 0`. -/
theorem cnid_zero_of_const (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, ∀ (T : (ℤ → ShellField d) → CnTest d → ℝ) (s p : ℝ), 0 < p → cnlim_IsLimit M e T s p →
      ∀ᵐ ω ∂M.P.toMeasure, (∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) →
        T ω = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsel⟩ := cnid_selection d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e T s p hp hT ↦ ?_⟩
  obtain ⟨ν, hν, hae⟩ := cnid_ae_eq M e hp hT
  filter_upwards [hae, hsel γ hγ hle M hM hrot] with ω hω hsel' ⟨a, ha⟩
  funext Φ
  have h1 := (cnid_L_tendsto_zero e ω hsel'.1 hsel'.2 ha Φ).comp (tendsto_comap_iff.2 hν)
  exact tendsto_nhds_unique (hω Φ) h1

end IntermittentField
