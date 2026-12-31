module

public import IntermittentField.Inviscid.Bridge.Cutoff
import SpontaneousStochasticity.Modulus.StreamBounds
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement

/-! The logarithmic modulus of the AZ stream from (e.inv.modulus). -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity

namespace IntermittentField

/-- On every bounded ball the AZ cutoff stream satisfies the logarithmic modulus of §7.1.
The modulus constant works uniformly across cutoff levels. -/
theorem ivbridge_cutoff_modulus {d : ℕ} (M : ABKModel d)
    (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (x y : Vec d), vecNorm x ≤ R → vecNorm y ≤ R →
      let r := vecNorm (x - y)
      0 < r → r ≤ 1 →
      matrixOperatorNorm (coeffField 0 m ω x - coeffField 0 m ω y) ≤
        C * r ^ M.gamma * Real.sqrt (1 + |Real.log r|) := by
  let j : OmegaReg d M.gamma := ⟨ω, hω⟩
  let η : Cutoff.CutoffSample d := Gauge.cutoffSampleOfOmegaReg hγ.1 j
  have hη : η.1 = ω := by unfold η Gauge.cutoffSampleOfOmegaReg j; rfl
  let U := Metric.closedBall (0 : Vec d) R
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _).closure
  have hxU (x : Vec d) (hx : vecNorm x ≤ R) : x ∈ closure U :=
    subset_closure (Metric.mem_closedBall.2 (by
      rw [dist_zero_right]; exact (ShellField.norm_vec_le_vecNorm x).trans hx))
  have hEq (m : ℤ) (x : closure U) :
      CoarseObservables.localCutoff U m j.1 x = coeffField 0 m ω x.1 := by
    calc
      _ = CoarseObservables.localCutoff U m η.1 x := congrArg
        (fun s ↦ CoarseObservables.localCutoff U m s x) hη.symm
      _ = Cutoff.cutoff m η x.1 := CoarseObservables.localCutoff_eq_abk_cutoff U m η x
      _ = _ := (ivbridge_cutoff_eq M hγ.1 hω m x.1).symm
  have hR' : 1 ≤ R + 1 := by linarith only [hR]
  obtain ⟨A, hA⟩ := Modulus.mem_omegaReg_iff_exists_witness.mp hω
  obtain ⟨B, hB, hsharp⟩ := Modulus.anchoredStream_quantitative_bounds hγ
  obtain ⟨D, hD, hholder⟩ := Modulus.anchoredStream_and_cutoff_holder hγ (R + 1) hR'
  let L := B * A * Real.sqrt (Real.log (2 + (R + 1)))
  let q := (1 / 2 : ℝ) ^ M.gamma
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  let C := max L (D * A / q)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hB.le hA.1) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := hL.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro m x y hx hy r hr hr₁
  let X : closure U := ⟨x, hxU x hx⟩
  let Y : closure U := ⟨y, hxU y hy⟩
  have hx' : vecNorm X.1 < R + 1 := hx.trans_lt (lt_add_one _)
  have hy' : vecNorm Y.1 < R + 1 := hy.trans_lt (lt_add_one _)
  by_cases hs : r ≤ 1 / 2
  · have h := (hsharp j A hA).2.2 U m (R + 1) hR' X Y hx' hy' hr hs
    rw [hEq m X, hEq m Y] at h
    refine h.trans ?_
    have hlog : Real.sqrt (Real.log (1 / r)) ≤ Real.sqrt (1 + |Real.log r|) := by
      rw [Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub]
      exact Real.sqrt_le_sqrt ((neg_le_abs _).trans (le_add_of_nonneg_left zero_le_one))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
      hlog (Real.sqrt_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hr.le _))
  · have h := (hholder j A hA).2 U m X Y hx' hy'
    rw [hEq m X, hEq m Y] at h
    have hrq : q ≤ r ^ M.gamma :=
      Real.rpow_le_rpow (by norm_num) (le_of_not_ge hs) hγ.1.le
    have hsqrt : 1 ≤ Real.sqrt (1 + |Real.log r|) := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (abs_nonneg _))
    calc
      _ ≤ D * A * r ^ (M.gamma / 2) := h
      _ ≤ D * A := by
        exact mul_le_of_le_one_right (mul_nonneg hD.le hA.1)
          (Real.rpow_le_one hr.le hr₁ (half_pos hγ.1).le)
      _ ≤ C * q := (div_le_iff₀ hq).1 (le_max_right _ _)
      _ ≤ C * r ^ M.gamma * Real.sqrt (1 + |Real.log r|) :=
        (mul_le_mul_of_nonneg_left hrq hC).trans
          (le_mul_of_one_le_right (mul_nonneg hC (Real.rpow_nonneg hr.le _)) hsqrt)

end IntermittentField
