module

public import AZCondensed.Local.Iteration.Comparator
public import AZCondensed.Frozen.Defs.rotCube
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Local.Iteration.Sums
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceBridge
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # Nested harmonic comparators and the two concentric-cube estimates. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
  (isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero)
open scoped ENNReal BigOperators

namespace AZCondensed.Local.Iteration

variable {d : ℕ}

private theorem rotCube_identity (x : Vec d) (j : ℤ) :
    rotCube (1 : Mat d) x j = cube x j := by
  unfold rotCube
  rw [show (matVecMul (1 : Mat d)) = id from funext Matrix.one_mulVec, Set.image_id]

private theorem concentric_frontier_separation (z : Vec d) (j : ℤ)
    (x : Vec d) (hx : x ∈ cube z (j - 1)) (y : Vec d) (hy : y ∈ frontier (cube z j)) :
    (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y) := by
  change x ∈ cubeSetAt z (j - 1) at hx
  change y ∈ frontier (cubeSetAt z j) at hy
  have hx' := mem_cubeSetAt_iff_norm_sub_lt.1 hx
  have hy' := mem_frontier_cubeSetAt_iff.1 hy
  have ht : ‖y - z‖ ≤ ‖x - y‖ + ‖x - z‖ := by
    simpa only [dist_eq_norm, norm_sub_rev y x] using dist_triangle y x z
  rw [hy'] at ht
  have hp : (3 : ℝ) ^ j = 9 * (3 : ℝ) ^ (j - 2) := by
    conv_lhs => rw [show j = 2 + (j - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hp' : (3 : ℝ) ^ (j - 1) = 3 * (3 : ℝ) ^ (j - 2) := by
    conv_lhs => rw [show j - 1 = 1 + (j - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  rw [hp'] at hx'
  rw [hp] at ht
  have hp0 : 0 ≤ (3 : ℝ) ^ (j - 2) := by positivity
  exact (by linarith only [hx', ht, hp0] : (3 : ℝ) ^ (j - 2) ≤ ‖x - y‖).trans
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm _)

private theorem affineExcessScaled_nonneg_at (z : Vec d) (j : ℤ) (u : Vec d → ℝ) :
    0 ≤ affineExcessScaled j (cube z j) u :=
  mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)

private theorem sum_comparator_bounds (i b : ℤ) (r f w : ℤ → ℝ)
    (hf : ∀ j ∈ Finset.Ioc i b, 0 ≤ f j) (hw : ∀ j ∈ Finset.Ioc i b, 0 ≤ w j)
    (hr : ∀ k ∈ Finset.Ioc i (b - 2), r k ≤ f (k + 2)) :
    ∑ k ∈ Finset.Ioc i (b - 2), w (k + 2) * r k ≤
      ∑ j ∈ Finset.Ioc i b, w j * f j := by
  classical
  have hmem (k : ℤ) (hk : k ∈ Finset.Ioc i (b - 2)) : k + 2 ∈ Finset.Ioc i b := by
    simp only [Finset.mem_Ioc] at hk ⊢
    omega
  apply Finset.sum_le_sum_of_injOn (fun k : ℤ ↦ k + 2)
  · intro j _ k _ h
    change j + 2 = k + 2 at h
    omega
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hmem k hk
  · intro k hk
    exact mul_le_mul_of_nonneg_left (hr k hk) (hw _ (hmem k hk))
  · intro j hj _
    exact mul_nonneg (hw j hj) (hf j hj)

/-- Apply the nested chain to comparators on the cubes two scales below their
defect bounds, then add the boundary scales and sum the forcing weights. -/
theorem concentric_bounds_of_harmonic_comparators_of_inputs (d : ℕ) [NeZero d]
    (chain :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b →
    ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
    (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
      C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : ℝ), 0 < A → ∀ (x : Vec d) (b : ℤ)
      (u : Vec d → ℝ) (δ : ℝ) (B : ℤ → ℝ),
      MemL2On (cube x b) u → 0 ≤ δ → (∀ j ≤ b, 0 ≤ B j) →
      (∀ j ≤ b, ∃ v : H1Function (cube x (j - 2)),
        IsWeaklyHarmonicOn (cube x (j - 2)) v ∧
        (3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y) ≤
          A * B j + A * (3 : ℝ) ^ (-((b : ℝ) - j) / 4) * δ) →
      ∀ i ≤ b,
      affineExcessScaled i (cube x i) u ≤
        C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u +
        C * A * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * δ +
        C * A * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * B j ∧
      oscillationScaled i (cube x i) u ≤
        C * max 1 A * (oscillationScaled b (cube x b) u + δ) +
        C * A * ∑ j ∈ Finset.Ioc i b, B j := by
  obtain ⟨H, hH, hc⟩ := chain
  let V := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 2)
  let W := (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹
  let G := (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
  have hV : 0 ≤ V := by positivity
  have hW : 0 ≤ W := inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)
  have hG : 0 ≤ G := inv_nonneg.2 (sub_nonneg.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)
  let C := 1 + 9 * (V + H * V + H * W + H * G + H)
  have hHV₀ := mul_nonneg hH.le hV
  have hHW₀ := mul_nonneg hH.le hW
  have hHG₀ := mul_nonneg hH.le hG
  have hCV : 9 * V ≤ C := by dsimp only [C]; linarith only [hHV₀, hHW₀, hHG₀, hH]
  have hCHV : 9 * H * V ≤ C := by dsimp only [C]; linarith only [hV, hHW₀, hHG₀, hH]
  have hCW : 9 * H * W ≤ C := by dsimp only [C]; linarith only [hV, hHV₀, hHG₀, hH]
  have hCG : H * G ≤ C := by dsimp only [C]; linarith only [hV, hHV₀, hHW₀, hHG₀, hH]
  have hCH : 9 * H ≤ C := by dsimp only [C]; linarith only [hV, hHV₀, hHW₀, hHG₀]
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro A hA x b u δ B hu hδ hB hv i hi
  let E := fun j ↦ affineExcessScaled j (cube x j) u
  let M := fun j ↦ oscillationScaled j (cube x j) u
  let q := fun j : ℤ ↦ (3 : ℝ) ^ (-((b : ℝ) - j) / 4)
  let w := fun j : ℤ ↦ (3 : ℝ) ^ (-(j - i))
  have hE (j : ℤ) : 0 ≤ E j := affineExcessScaled_nonneg_at x j u
  have hM (j : ℤ) : 0 ≤ M j := oscillationScaled_nonneg ..
  have hq (j : ℤ) : 0 ≤ q j := by dsimp only [q]; positivity
  have hw (j : ℤ) : 0 ≤ w j := by dsimp only [w]; positivity
  have hBsum : 0 ≤ ∑ j ∈ Finset.Ioc i b, B j :=
    Finset.sum_nonneg fun j hj ↦ hB j (Finset.mem_Ioc.1 hj).2
  have hBwsum : 0 ≤ ∑ j ∈ Finset.Ioc i b, w j * B j :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw j) (hB j (Finset.mem_Ioc.1 hj).2)
  have hvol (j : ℤ) (hj : j ≤ b) (hj' : b - 2 ≤ j) :
      E j ≤ V * E b ∧ M j ≤ V * M b := by
    have hc' : (b : ℝ) - j ≤ 2 := by exact_mod_cast (show b - j ≤ 2 by omega)
    have hpow : (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((b : ℝ) - j)) ≤ V :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hc' (by positivity))
    have h := Prelim.cube_local_volume_comparison x x b j (concentric_cube_subset x hj) u hu
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hpow (hE b)),
      h.2.1.trans (mul_le_mul_of_nonneg_right hpow (hM b))⟩
  change E i ≤ C * w b * E b + C * A * q i * δ +
      C * A * ∑ j ∈ Finset.Ioc i b, w j * B j ∧
    M i ≤ C * max 1 A * (M b + δ) + C * A * ∑ j ∈ Finset.Ioc i b, B j
  by_cases hi₂ : i ≤ b - 2
  · classical
    have hex (k : ℤ) (hk : k ≤ b - 2) :
        ∃ v : H1Function (cube x k), IsWeaklyHarmonicOn (cube x k) v ∧
          (3 : ℝ) ^ (-k) * normalizedL2On (cube x k) (fun y ↦ u y - v y) ≤
            A * B (k + 2) + A * q (k + 2) * δ := by
      have h := hv (k + 2) (by omega)
      generalize he : k + 2 - 2 = l at h
      obtain rfl : l = k := by omega
      exact h
    choose s hs using hex
    let v := fun k ↦ if hk : k ≤ b - 2 then (s k hk).toFun else 0
    let r := fun k ↦ (3 : ℝ) ^ (-k) * normalizedL2On (cube x k) (fun y ↦ u y - v k y)
    have hseg (k : ℤ) (hk : k ∈ Finset.Ioc i (b - 2)) :
        MemL2On (cube x k) (v k) ∧
          Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube x k) (v k) := by
      have hk' := (Finset.mem_Ioc.1 hk).2
      simp only [v, dite_eq_left hk']
      exact ⟨(s k hk').memL2, isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero
          (Model.cube_isDomain x k).1 _ (hs k hk').1⟩
    have hchain := hc i (b - 2) hi₂ (fun _ ↦ 1) (fun _ ↦ x)
    simp only [OneMemClass.coe_one, rotCube_identity] at hchain
    obtain ⟨hcm, hce⟩ := hchain (fun j _ ↦ concentric_cube_subset x (by omega))
      (fun j _ ↦ concentric_frontier_separation x j) u v
      (hu.mono_measure (Measure.restrict_mono (concentric_cube_subset x (by omega)) le_rfl)) hseg
    change M i ≤ H * M (b - 2) + H * ∑ k ∈ Finset.Ioc i (b - 2), r k at hcm
    change E i ≤ H * w (b - 2) * E (b - 2) +
      H * ∑ k ∈ Finset.Ioc i (b - 2), w k * r k at hce
    have hr (k : ℤ) (hk : k ∈ Finset.Ioc i (b - 2)) :
        r k ≤ A * B (k + 2) + A * q (k + 2) * δ := by
      simpa only [r, v, dite_eq_left (Finset.mem_Ioc.1 hk).2] using (hs k (Finset.mem_Ioc.1 hk).2).2
    have hf (j : ℤ) (hj : j ∈ Finset.Ioc i b) : 0 ≤ A * B j + A * q j * δ :=
      add_nonneg (mul_nonneg hA.le (hB j (Finset.mem_Ioc.1 hj).2)) (by positivity)
    have hsu := sum_comparator_bounds i b r (fun j ↦ A * B j + A * q j * δ)
      (fun _ ↦ 1) hf (fun _ _ ↦ zero_le_one) hr
    simp only [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsu
    have hsw := sum_comparator_bounds i b r (fun j ↦ A * B j + A * q j * δ) w hf (fun j _ ↦ hw j) hr
    have hw' (k : ℤ) : w k = 9 * w (k + 2) := by
      dsimp only [w]
      conv_lhs => rw [show -(k - i) = 2 + -(k + 2 - i) by omega,
        zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    have hsum : ∑ k ∈ Finset.Ioc i (b - 2), w k * r k ≤
        9 * (A * (∑ j ∈ Finset.Ioc i b, w j * B j) + A * (W * q i) * δ) := by
      calc
        _ = 9 * ∑ k ∈ Finset.Ioc i (b - 2), w (k + 2) * r k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact (congrArg (fun t ↦ t * r k) (hw' k)).trans (mul_assoc ..)
        _ ≤ 9 * ∑ j ∈ Finset.Ioc i b, w j * (A * B j + A * q j * δ) := by gcongr
        _ = 9 * (A * (∑ j ∈ Finset.Ioc i b, w j * B j) +
            A * (∑ j ∈ Finset.Ioc i b, w j * q j) * δ) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          funext j
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (iteration_weighted_geometric_sum i b) hA.le) hδ)) (by norm_num)
    obtain ⟨hve, hvm⟩ := hvol (b - 2) (by omega) le_rfl
    have hwb : w (b - 2) = 9 * w b := by simpa only [sub_add_cancel] using hw' (b - 2)
    refine ⟨hce.trans ?_, hcm.trans ?_⟩
    · calc
        _ ≤ H * (9 * w b) * (V * E b) +
            H * (9 * (A * (∑ j ∈ Finset.Ioc i b, w j * B j) + A * (W * q i) * δ)) := by
          rw [hwb]
          exact add_le_add (mul_le_mul_of_nonneg_left hve (by positivity))
            (mul_le_mul_of_nonneg_left hsum hH.le)
        _ = (9 * H * V) * w b * E b + (9 * H * W) * A * q i * δ +
            (9 * H) * A * ∑ j ∈ Finset.Ioc i b, w j * B j := by ring
        _ ≤ _ := by gcongr; exact hE b
    · have hgu : ∑ k ∈ Finset.Ioc i (b - 2), r k ≤ A * (∑ j ∈ Finset.Ioc i b, B j) + A * G * δ :=
        hsu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (iteration_geometric_sum i b) hA.le) hδ))
      calc
        _ ≤ H * (V * M b) + H * (A * (∑ j ∈ Finset.Ioc i b, B j) + A * G * δ) := by gcongr
        _ = (H * V) * M b + (H * G) * A * δ + H * A * ∑ j ∈ Finset.Ioc i b, B j := by ring
        _ ≤ C * max 1 A * M b + C * max 1 A * δ + C * A * ∑ j ∈ Finset.Ioc i b, B j := by
          have hHV : H * V ≤ C := by nlinarith only [hCHV, mul_nonneg hH.le hV]
          have hHC : H ≤ C := by linarith only [hCH, hH]
          have hmax : C ≤ C * max 1 A := le_mul_of_one_le_right (zero_le_one.trans hC) (le_max_left ..)
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (hHV.trans hmax) (hM b))
            (mul_le_mul (mul_le_mul hCG (le_max_right ..) hA.le (zero_le_one.trans hC))
              le_rfl hδ (by positivity)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHC hA.le) hBsum)
        _ = _ := by rw [mul_add]
  · obtain ⟨hve, hvm⟩ := hvol i hi (by omega)
    have hwp : (3 : ℝ) ^ (-2 : ℤ) ≤ w b :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hCV' : V ≤ C * w b := by
      have ht := mul_le_mul_of_nonneg_left hwp (zero_le_one.trans hC)
      norm_num at ht
      linarith only [ht, hCV]
    have hCV'' : V ≤ C * max 1 A := by
      have hVC : V ≤ C := by linarith only [hCV, hV]
      exact hVC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (le_max_left ..))
    refine ⟨hve.trans ?_, hvm.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_right hCV' (hE b)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [mul_add]
      exact (mul_le_mul_of_nonneg_right hCV'' (hM b)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end AZCondensed.Local.Iteration
