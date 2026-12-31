module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Compactly supported Schwartz functions are dense in Schwartz space. -/

public section

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace MatrixChaos

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def sobolevCutoff (n : ℕ) (x : E) : ℝ :=
  (default : ContDiffBump (0 : E)) ((↑n + 1 : ℝ)⁻¹ • x)

omit [FiniteDimensional ℝ E] in
private theorem sobolevCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (sobolevCutoff (E := E) n) :=
  (default : ContDiffBump (0 : E)).contDiff.comp (by fun_prop)

private theorem sobolevCutoff_compact (n : ℕ) :
    HasCompactSupport (sobolevCutoff (E := E) n) := by
  let a : ℝ := (↑n + 1 : ℝ)⁻¹
  have ha : a ≠ 0 := by dsimp [a]; positivity
  exact (default : ContDiffBump (0 : E)).hasCompactSupport.comp_smul ha

private noncomputable def sobolevCutoffSchwartz (n : ℕ) (f : 𝓢(E, F)) : 𝓢(E, F) :=
  ((sobolevCutoff_compact n).smul_right (f' := ⇑f)).toSchwartzMap
    ((sobolevCutoff_smooth n).smul (f.smooth _))

private theorem sobolevCutoff_error_deriv_le (n j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E => sobolevCutoff n y - 1) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j
        ((default : ContDiffBump (0 : E)).hasCompactSupport.toSchwartzMap
          (default : ContDiffBump (0 : E)).contDiff) + 1 := by
  let b := (default : ContDiffBump (0 : E)).hasCompactSupport.toSchwartzMap
    (default : ContDiffBump (0 : E)).contDiff
  let a : ℝ := (↑n + 1 : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hc : ‖iteratedFDeriv ℝ j (fun _ : E => (1 : ℝ)) x‖ ≤ 1 := by
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero, norm_one]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  change ‖iteratedFDeriv ℝ j (sobolevCutoff n - (fun _ => 1)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((sobolevCutoff_smooth n).of_le (by simp)).contDiffAt
    contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hc)
  change ‖iteratedFDeriv ℝ j (fun y => b (a • y)) x‖ ≤ SchwartzMap.seminorm ℝ 0 j b
  rw [iteratedFDeriv_comp_const_smul a (b.smooth j), norm_smul, norm_pow, Real.norm_of_nonneg ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha ha')).trans
    (b.norm_iteratedFDeriv_le_seminorm ℝ j _)

omit [FiniteDimensional ℝ E] in
private theorem sobolevCutoff_eq_one (n : ℕ) {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    sobolevCutoff n =ᶠ[𝓝 x] fun _ => 1 := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
  apply (default : ContDiffBump (0 : E)).one_of_mem_closedBall
  change dist ((↑n + 1 : ℝ)⁻¹ • y) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ← div_eq_inv_mul, div_le_one hpos]
  exact hy.le

private theorem sobolevCutoff_seminorm_bound (f : 𝓢(E, F)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      SchwartzMap.seminorm ℝ k m (sobolevCutoffSchwartz n f - f) ≤ C / ((n : ℝ) + 1) := by
  let b := (default : ContDiffBump (0 : E)).hasCompactSupport.toSchwartzMap
    (default : ContDiffBump (0 : E)).contDiff
  let C := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
    (SchwartzMap.seminorm ℝ 0 j b + 1) * SchwartzMap.seminorm ℝ (k + 1) (m - j) f
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) zero_le_one))
      (apply_nonneg _ _)
  refine ⟨C, hC, fun n => SchwartzMap.seminorm_le_bound ℝ k m _ (by positivity) fun x => ?_⟩
  have hech : (⇑(sobolevCutoffSchwartz n f - f) : E → F) =
      fun y => (sobolevCutoff n y - 1) • f y := by
    funext y
    change sobolevCutoff n y • f y - f y = _
    rw [sub_smul, one_smul]
  rw [hech]
  by_cases hx : ‖x‖ < (n : ℝ) + 1
  · have he : (fun y => (sobolevCutoff n y - 1) • f y) =ᶠ[𝓝 x] (0 : E → F) :=
      (sobolevCutoff_eq_one n hx).mono fun y hy => by simp [hy]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds, show (0 : E → F) = (fun _ => 0) by rfl, iteratedFDeriv_fun_zero,
      Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · have hn : 0 < (n : ℝ) + 1 := by positivity
    have hm := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := m)
      ((sobolevCutoff_smooth n).sub (contDiff_const (c := (1 : ℝ)))) f.smooth' x (by simp)
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ ‖x‖ ^ (k + 1) *
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun y : E => sobolevCutoff n y - 1) x‖ *
            ‖iteratedFDeriv ℝ (m - j) f x‖ := by
        rw [mul_comm _ ((n : ℝ) + 1), ← mul_assoc, pow_succ, mul_comm (‖x‖ ^ k) ‖x‖]
        gcongr
        · exact le_of_not_gt hx
        · exact hm
      _ = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun y : E => sobolevCutoff n y - 1) x‖ *
          (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - j) f x‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C := Finset.sum_le_sum fun j _ => by
        gcongr
        · exact sobolevCutoff_error_deriv_le n j x
        · exact f.le_seminorm ℝ k.succ (m - j) x

/-- Smooth compact cutoffs approximate a Schwartz function in every Schwartz seminorm. -/
theorem sobolev_denseRange_compactSchwartz :
    DenseRange (Subtype.val : {f : 𝓢(E, F) // HasCompactSupport f} → 𝓢(E, F)) := by
  intro f
  apply mem_closure_of_tendsto (f := fun n => sobolevCutoffSchwartz n f) (b := atTop)
  · apply ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop _ _).mpr
    rintro ⟨k, m⟩ ε hε
    obtain ⟨C, hC, hbound⟩ := sobolevCutoff_seminorm_bound f k m
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine ⟨N, fun n hn => (hbound n).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1), mul_comm, ← div_lt_iff₀ hε]
    exact hN.trans_le ((Nat.cast_le.mpr hn).trans (by simp))
  · filter_upwards [] with n
    have hc : HasCompactSupport (sobolevCutoff (E := E) n • (⇑f : E → F)) :=
      (sobolevCutoff_compact (E := E) n).smul_right (f' := (⇑f : E → F))
    exact ⟨⟨sobolevCutoffSchwartz n f, hc⟩, rfl⟩

end MatrixChaos
