module

public import AnomalousScaling.Exports.ABKInputsP3
public import ScalarMultifractal.Levels.Surfaces.Transfer
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Localized
import IntermittentField.Exponents.Dimension.Cells

/-!
# The solutions on a box with a small count (Section 7.2)

`sections/07-levels.tex:55-58`. On a box of scale `v` where the count of bad scales for the cutoff `0` is at most `Λ`, a
solution differs from its mean over a cube of scale `k`, which contains the triple of the box, by at most
`C e^{CΛ} 3^{(d+2)(k-v)/2}` times its fluctuation in `L²` on this cube.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

private theorem normalizedSize_zero (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (W : Set (Vec d)) (u : Vec d → ℝ) :
    normalizedSize σbar Cδ l W u 0 = ENNReal.ofReal (cubeOscillation W l u) := by
  have h : holderHalfSeminorm W (0 : Vec d → Vec d) = 0 := by
    refine le_antisymm (iInf₂_le_of_le 0 .rfl ?_) bot_le
    simp [holderHalfSup, Book.Ch02.vecNorm]
  rw [normalizedSize, sizeDelta, h, mul_zero, mul_zero, add_zero]

/-- The means of `u` over two nested cubes. -/
private theorem abs_volumeAverage_sub_le {z c : Vec d} {v k : ℤ} (hsub : cube z v ⊆ cube c k) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube c k))) :
    |volumeAverage (cube z v) u - volumeAverage (cube c k) u| ≤
      √(((3 : ℝ) ^ k) ^ d / ((3 : ℝ) ^ v) ^ d) * normalizedL2On (cube c k) (fun x ↦ u x - volumeAverage (cube c k) u) := by
  have hvol (x : Vec d) (l : ℤ) : (volume (cube x l)).toReal = ((3 : ℝ) ^ l) ^ d := by
    rw [← compare_rotCube_one, volume_toReal_rotCube (one_mem _)]
  have hfin (x : Vec d) (l : ℤ) : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain x l).2.1.measure_lt_top.ne
  have := hfin z v
  have := hfin c k
  have hu' := hu.sub (memLp_const (volumeAverage (cube c k) u))
  have h := Algsuperdiff.StochasticProcess.Common.Regularity.Ported.abs_volumeAverage_sub_windowAverage_le
    (cube_isDomain z v).1.measurableSet hsub (by rw [hvol]; positivity) (by rw [hvol]; positivity)
    (cube_isDomain z v).2.1.measure_lt_top.ne ((hu.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two)
    (hu'.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_sq hu'.integrable_sq
  rwa [hvol, hvol] at h

/-- **The solutions on a box with a small count.** -/
theorem exists_box_estimate (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ ε₀ ϑ C : ℝ, 0 < γ₀ ∧ ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ ϑ ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {v k : ℤ}, v ≤ 0 → v + 1 ≤ k → ∀ {z c : Vec d}, cube z (v + 1) ⊆ cube c k →
      ∀ (ω : ℤ → ShellField d) {Λ : ℝ}, 0 ≤ Λ → testCount M ε₀ ϑ v 0 z ω ≤ ENNReal.ofReal Λ →
      ∀ u : H1Function (cube c k), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube c k) u 0 →
        ∀ᵐ x ∂volume.restrict (Metric.ball z (14 / 27 * (3 : ℝ) ^ v)), |u.toFun x - volumeAverage (cube c k) u.toFun| ≤
          C * Real.exp (C * Λ) * (3 : ℝ) ^ (((k : ℝ) - v) * (d + 2) / 2) *
            normalizedL2On (cube c k) (fun x ↦ u.toFun x - volumeAverage (cube c k) u.toFun) := by
  obtain ⟨γ₀, hγ₀, ε₀, ϑ, t₀, h₀, CX, C, hε, hϑ, -, -, hCX, hC, H⟩ := Prelim.exists_regularity_localized d hd hc
  let C' : ℝ := max CX (C * Real.exp CX + 1)
  have hC1 : C * Real.exp CX + 1 ≤ C' := le_max_right _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨γ₀, ε₀, ϑ, C', hγ₀.1, hε, hϑ, hCX.trans (le_max_left _ _), ?_⟩
  intro γ M hM hγ v k hv hvk z c hsub ω Λ hΛ hcount u hu
  have hWsub : rotCube (1 : Mat d) z (v + 1) ⊆ cube c k := by rwa [compare_rotCube_one]
  have hW : IsOpen (rotCube (1 : Mat d) z (v + 1)) := by
    rw [compare_rotCube_one]
    exact (cube_isDomain z (v + 1)).1
  have hthr : Prelim.regularityThreshold ∅ v h₀ ε₀ = fun _ ↦ ε₀ := by
    funext j
    simp [Prelim.regularityThreshold]
  have hmul : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  have hskew : IsSkewW2Infty (rotCube (1 : Mat d) z (v + 1)) (0 : Vec d → Mat d) := by
    refine ⟨fun x _ ↦ by simp [matTranspose], fun x _ ↦ differentiableAt_const 0, 0, ?_⟩
    rw [show fderiv ℝ (0 : Vec d → Mat d) = fun _ ↦ 0 from fderiv_const 0]
    exact fun x _ y _ ↦ by simp
  have h := (H γ M hM hγ h₀ le_rfl ∅ (by simp) hv 1 (one_mem _) z _ subset_rfl ω 0 hskew (.inl rfl) 0
    (MemLp.zero' : MemLp (fun _ ↦ (0 : Vec d)) 2 (volume.restrict (rotCube (1 : Mat d) z (v + 1))))
    (u.restrict hW hWsub) (by
      have h1 := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hW hWsub hu
      simpa only [Pi.zero_apply, add_zero] using h1) 1 le_rfl).2
  rw [hthr, normalizedSize_zero, show (u.restrict hW hWsub).toFun = u.toFun from rfl, compare_rotCube_one,
    compare_rotCube_one, hmul, Set.image_id] at h
  have hXe : badScaleCount M.nu (fun j ↦ (Annealed.sigmaBar M j : ℝ)) ∅ 1 ω v 0 {x | ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ v} ϑ
    (fun _ ↦ ε₀) = testCount M ε₀ ϑ v 0 z ω := rfl
  rw [hXe] at h
  set X := testCount M ε₀ ϑ v 0 z ω
  have hX : X ≠ ∞ := (hcount.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ite_eq_right hX] at h
  obtain ⟨w, -, hwu, -, hw⟩ := h (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  set O := cubeOscillation (cube z (v + 1)) (v + 1) u.toFun
  have hO : 0 ≤ O := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  set S := normalizedL2On (cube c k) (fun x ↦ u.toFun x - volumeAverage (cube c k) u.toFun) with hS
  have hS0 : 0 ≤ S := normalizedL2On_nonneg _ _
  have hvk : (v : ℝ) + 1 ≤ k := by exact_mod_cast hvk
  have hO' : O ≤ (3 : ℝ) ^ (((k : ℝ) - v) * (d + 2) / 2) * ((3 : ℝ) ^ (-k) * S) := by
    have h1 := cubeOscillation_le_of_subset (one_mem _) (one_mem _) (x := z) (y := c) (l' := v + 1) (l := k)
      (by rwa [compare_rotCube_one, compare_rotCube_one]) (u := u.toFun) (by rw [compare_rotCube_one]; exact u.memL2)
    rw [compare_rotCube_one, compare_rotCube_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))
    push_cast
    gcongr
    linarith
  have hexp : Real.exp (CX * (X.toReal + 1)) ≤ Real.exp CX * Real.exp (C' * Λ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : X.toReal ≤ Λ := ENNReal.toReal_le_of_le_ofReal hΛ hcount
    have h2 : CX * X.toReal ≤ C' * Λ := mul_le_mul (le_max_left _ _) h1 ENNReal.toReal_nonneg (by linarith [le_max_left CX (C * Real.exp CX + 1)])
    linarith
  set P := (3 : ℝ) ^ (((k : ℝ) - v) * (d + 2) / 2) with hP
  have hvsub : cube z v ⊆ cube c k := subset_trans (by
    rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball (by gcongr; · norm_num
                                      · omega)) hsub
  have hmean : |volumeAverage (cube z v) u.toFun - volumeAverage (cube c k) u.toFun| ≤ P * S := by
    refine (abs_volumeAverage_sub_le hvsub u.memL2).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    rw [← div_pow, ← zpow_sub₀ (by norm_num), ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith
  have hE : 1 ≤ Real.exp (C' * Λ) := Real.one_le_exp (mul_nonneg (by linarith [le_max_left CX (C * Real.exp CX + 1)]) hΛ)
  have hv3 : (3 : ℝ) ^ v * (3 : ℝ) ^ (-k) ≤ 1 := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by linarith [(by exact_mod_cast hvk : v + 1 ≤ k)])
  have hloc : C * (ENNReal.ofReal (Real.exp (CX * (X.toReal + 1))) * ENNReal.ofReal O).toReal * (3 : ℝ) ^ v ≤
      C * Real.exp CX * Real.exp (C' * Λ) * P * S := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hO]
    calc _ ≤ C * ((Real.exp CX * Real.exp (C' * Λ)) * (P * ((3 : ℝ) ^ (-k) * S))) * (3 : ℝ) ^ v := by gcongr
      _ = C * Real.exp CX * Real.exp (C' * Λ) * P * S * ((3 : ℝ) ^ v * (3 : ℝ) ^ (-k)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hv3
  filter_upwards [hwu, ae_restrict_mem measurableSet_ball] with x hx hxz
  have h1 := (hw x hxz).trans hloc
  rw [hx] at h1
  calc |u.toFun x - volumeAverage (cube c k) u.toFun|
      ≤ |u.toFun x - volumeAverage (cube z v) u.toFun| + |volumeAverage (cube z v) u.toFun - volumeAverage (cube c k) u.toFun| :=
        abs_sub_le _ _ _
    _ ≤ C * Real.exp CX * Real.exp (C' * Λ) * P * S + P * S := add_le_add h1 hmean
    _ ≤ C * Real.exp CX * Real.exp (C' * Λ) * P * S + Real.exp (C' * Λ) * (P * S) :=
        add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hE)
    _ = (C * Real.exp CX + 1) * (Real.exp (C' * Λ) * P * S) := by ring
    _ ≤ C' * (Real.exp (C' * Λ) * P * S) := by gcongr
    _ = _ := by ring

end ScalarMultifractal.Levels.Surfaces
