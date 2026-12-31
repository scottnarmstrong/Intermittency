module

public import AnomalousScaling.Prelim.RegAB.OneStep
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.IterSeq.Basic

/-! # Descent between active shells

The zero-forcing excess recurrence (AZ (5.4)) and the sequence form of the
box iteration (AZ Lemma 9.4(a)) give the two bounds in Step 3 of Proposition
10.3, `08-separation.tex:106–109`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- At the bottom of a concentric gap, the slope change is controlled by the
unweighted error sum. The excess retains the (3^{-g/4}) decay and the
(3^{-(r-a)/4}) weights. The normalization is by any positive incoming
longitudinal slope `α`. -/
theorem qigrowB_descent (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε Cstep : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ Cstep ∧
      ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a b m : ℤ), a + k ≤ b → b ≤ m →
      ∀ (A : CoeffField d), IsUniformlyElliptic (cube 0 m) A →
      ∀ (σ : ℤ → ℝ), (∀ r ∈ Finset.Icc a b, 0 < σ r) →
      ∀ (H : ℤ → Mat d), (∀ r ∈ Finset.Icc a b, matTranspose (H r) = -H r) →
      ∀ (u : H1Function (cube (0 : Vec d) m)), IsDivFormWeakSolutionOn A (cube 0 m) u 0 →
      ∀ α : ℝ, 0 < α →
      let hL (r : ℤ) (hr : r ≤ m) : MemScalarL2 (cube (0 : Vec d) r) u.toFun :=
        u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 hr) le_rfl)
      let ξ (r : ℤ) (hr : r ≤ m) :=
        affineSlope (cube 0 r) (cube_isDomain 0 r) ((hL r hr).toLp u.toFun)
      let E (r : ℤ) := affineExcessScaled r (cube 0 r) u.toFun
      let e (r : ℤ) := homogErrorS (1 / 64) 1 0 r (fun x ↦ A x - H r) (σ r)
      (∀ r ∈ Finset.Icc a b, e r ≤ ε) →
      Cstep * ∑ r ∈ Finset.Icc a b, e r ≤ 1 →
      ∀ (hb : b ≤ m) (_ha : a ≤ m) (ha' : a - 2 ≤ m),
      vecNorm (ξ b hb) + E b ≤ B * α →
      vecNorm (ξ (a - 2) ha' - ξ b hb) ≤
        C * (E b + α * ∑ r ∈ Finset.Icc a b, e r) ∧
      E a ≤ C * ((3 : ℝ) ^ (-(((b : ℝ) - a) / 4)) * E b +
        α * ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-(((r : ℝ) - a) / 4)) * e r) := by
  obtain ⟨k, ε, Cstep, hk, hε, hCstep, hstep⟩ := exists_localizedExcess_oneStep d
  let θ : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hθ : 0 < θ := Real.rpow_pos_of_pos three_pos _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let D (t : ℤ) := (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d)
  have hD (t : ℤ) : 0 ≤ D t := by dsimp only [D]; positivity
  obtain ⟨K, hK, hiter⟩ := exists_iterSeq_bound k (by omega) θ hθ hθ₁ (D 1) (14 * D 1)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hCs : 0 ≤ Cstep := zero_le_one.trans hCstep
  have hθpow (l : ℤ) : θ ^ l = (3 : ℝ) ^ (-((l : ℝ) / 4)) := by
    dsimp only [θ]
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le]
    congr 1
    ring
  have hθk : θ ^ k = (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
    simpa only [zpow_natCast, Int.cast_natCast] using hθpow (k : ℤ)
  refine ⟨k, ε, Cstep, hk, hε, hCstep, fun B hB ↦ ?_⟩
  let P₀ := K * (1 + B) * Real.exp K
  let C := (1 + 14 * D 2) * K * (1 + P₀ * Cstep)
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hD 2]) hK)
      (le_add_of_nonneg_right (mul_nonneg hP₀ hCs))
  refine ⟨C, hC, ?_⟩
  intro a b m hab hbm A hA σ hσ H hH u hu α hα hL ξ E e herr hsum hb ha ha' htop
  let μ := α⁻¹
  have hμ : 0 < μ := inv_pos.mpr hα
  let ξ₀ (r : ℤ) : Vec d := if hr : r ≤ m then ξ r hr else 0
  let v (r : ℤ) : EuclideanSpace ℝ (Fin d) := μ • WithLp.toLp 2 (ξ₀ r)
  have hv (r : ℤ) : ‖v r‖ = μ * vecNorm (ξ₀ r) := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    rfl
  have hvsub (r s : ℤ) : ‖v r - v s‖ = μ * vecNorm (ξ₀ r - ξ₀ s) := by
    dsimp only [v]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    rfl
  have hξ (r : ℤ) (hr : r ≤ m) : ∃ c, IsAffineMinimizer (cube 0 r) u.toFun c (ξ₀ r) := by
    dsimp only [ξ₀]
    rw [dite_eq_left hr]
    exact affineMinimizer_toLp (cube_isDomain 0 r) (hL r hr)
  have hE (r : ℤ) : 0 ≤ E r :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have he (r : ℤ) : 0 ≤ e r := homogErrorS_nonneg (by norm_num) ..
  have hscale {r s : ℤ} :
      (3 : ℝ) ^ (s - r) * Real.sqrt ((volume (cube (0 : Vec d) s)).toReal /
        (volume (cube (0 : Vec d) r)).toReal) = D (s - r) := by
    simp only [D, chain_volume_cube, ← div_pow]
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have hslope {r s : ℤ} (hrs : r ≤ s) (hsm : s ≤ m) :
      vecNorm (ξ₀ r - ξ₀ s) ≤ 14 * (D (s - r) * E s) := by
    obtain ⟨_, hmin⟩ := hξ s hsm
    obtain ⟨_, hmin'⟩ := hξ r (hrs.trans hsm)
    simpa only [hscale] using vecNorm_slope_sub_le_of_subset_box (isBox_cube (0 : Vec d) s)
      (isBox_cube 0 r) (compare_cube_mono 0 hrs) (hL s hsm) hmin hmin'
  have hrec (r : ℤ) (hr : r ∈ Finset.Icc (a + k) b) :
      μ * E (r - k) ≤ θ ^ k * (μ * E r) + (Cstep * e r) * (1 + ‖v r‖) := by
    have hr' := Finset.mem_Icc.mp hr
    have hrm := hr'.2.trans hbm
    have hmem : r ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hr'.2⟩
    have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have hsub' : rotCube (1 : Mat d) 0 r ⊆ cube (0 : Vec d) m := by
      rw [compare_rotCube_one]
      exact compare_cube_mono 0 hrm
    let w := u.restrict (rotCube_isDomain hR 0 r).1 hsub'
    have hw : w.toFun = u.toFun := rfl
    obtain ⟨c, hc⟩ := hξ r hrm
    have hc' : IsAffineMinimizer (rotCube 1 0 r) w.toFun c (ξ₀ r) := by
      simpa only [compare_rotCube_one, hw] using hc
    have hgate := (homogErrorS_antitone (t := 1 / 64) (s := 1 / 32) (by norm_num) (by norm_num)
      1 0 r (fun x ↦ A x - H r) (σ r)).trans (herr r hmem)
    have h := hstep 1 hR 0 r A (compare_isUniformlyElliptic_mono hA hsub')
      (H r) (hH r hmem) σ (hσ r hmem) 0 MemLp.zero w
      (isDivFormWeakSolutionOn_restrict (rotCube_isDomain hR 0 r).1 hsub' hu)
      c (ξ₀ r) hc' hgate
    simp only [compare_rotCube_one, hw] at h
    have hvan : sizeDelta σ r (cube (0 : Vec d) r) 0 = 0 := by
      simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
        sizeDelta_smul σ r (cube (0 : Vec d) r) 0 0
    have hscaled (s : ℤ) : affineExcess (cube (0 : Vec d) s) u.toFun = E s := by
      change _ = affineExcessScaled s (cube 0 s) u.toFun
      rw [cube_zero_eq]
      exact affineExcess_openCubeSet (NeZero.ne d) (originCube d s) u.toFun
    rw [hscaled, hscaled, ← hθk, hvan, add_zero] at h
    have hmult : homogErrorS (1 / 32) 1 0 r (fun x ↦ A x - H r) (σ r) * slopeMagnitude (ξ₀ r) ≤
        e r * vecNorm (ξ₀ r) := by
      rw [slopeMagnitude, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (homogErrorS_antitone (by norm_num) (by norm_num) ..)
        (vecNorm_nonneg _)
    have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmult)
      bot_le) _)
    have hfirst := mul_nonneg (pow_nonneg hθ.le k) (hE r)
    have hlast := mul_nonneg hCs (mul_nonneg (he r) (vecNorm_nonneg (ξ₀ r)))
    rw [← ENNReal.ofReal_mul hCs, ← ENNReal.ofReal_add hfirst hlast] at h'
    have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hfirst hlast)).mp h'
    rw [hv]
    nlinarith only [mul_le_mul_of_nonneg_left hreal hμ.le, mul_nonneg hCs (he r)]
  let F := Finset.Icc (a + (k : ℤ)) b
  let I := Finset.Icc a b
  have hFI : F ⊆ I := Finset.Icc_subset_Icc_left (by omega)
  have hsmall : (∑ r ∈ F, Cstep * e r) ≤ 1 := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hFI
      (fun r _ _ ↦ he r)) hCs).trans hsum
  obtain ⟨_, hlow, htotal⟩ := hiter a b (by omega) (fun r ↦ μ * E r) (fun r ↦ Cstep * e r) v
    (fun r _ ↦ mul_nonneg hμ.le (hE r)) (fun r _ ↦ mul_nonneg hCs (he r))
    (fun r hr ↦ by
      have hrm := (Finset.mem_Ioc.mp hr).2.trans hbm
      have h := hslope (show r - 1 ≤ r by omega) hrm
      rw [sub_sub_cancel] at h
      rw [hvsub]
      exact (mul_le_mul_of_nonneg_left h hμ.le).trans_eq (by ring))
    (fun r hr ↦ by
      have hrm := (Finset.mem_Ioc.mp hr).2.trans hbm
      have h := excess_le_of_subset_box (isBox_cube (0 : Vec d) r) (isBox_cube 0 (r - 1))
        (compare_cube_mono 0 (by omega)) (hL r hrm)
      rw [hscale, sub_sub_cancel] at h
      exact (mul_le_mul_of_nonneg_left h hμ.le).trans_eq (by ring)) hrec
  let P := K * (1 + ‖v b‖ + μ * E b) * Real.exp (K * ∑ r ∈ F, Cstep * e r)
  have hP : P ≤ P₀ := by
    have hs : ‖v b‖ + μ * E b ≤ B := by
      rw [hv]
      dsimp only [ξ₀]
      rw [dite_eq_left hb, ← mul_add]
      exact (mul_le_mul_of_nonneg_left htop hμ.le).trans_eq
        (by rw [mul_comm B α]; exact inv_mul_cancel_left₀ hα.ne' B)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hK₀)
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    · linarith only [hs]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall hK₀
  change μ * E a ≤ K * (θ ^ (b - a) * (μ * E b) + P *
    ∑ r ∈ F, θ ^ (r - a) * (Cstep * e r)) at hlow
  change (∑ r ∈ I, μ * E r) + ‖v a - v b‖ ≤ K * (μ * E b + P *
    ∑ r ∈ F, Cstep * e r) at htotal
  have hW (l : ℤ) : θ ^ (l - a) = (3 : ℝ) ^ (-(((l : ℝ) - a) / 4)) := by
    rw [hθpow, Int.cast_sub]
  have hW₀ (l : ℤ) : 0 ≤ θ ^ (l - a) := zpow_nonneg hθ.le _
  have hsumF (w : ℤ → ℝ) (hw : ∀ l, 0 ≤ w l) :
      ∑ r ∈ F, w r * (Cstep * e r) ≤ Cstep * ∑ r ∈ I, w r * e r := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hFI
      (f := fun r ↦ w r * (Cstep * e r)) (fun r _ _ ↦ mul_nonneg (hw r) (mul_nonneg hCs (he r)))) ?_
    exact Finset.sum_le_sum fun r _ ↦ le_of_eq (by ring)
  have hsum₀ : ∑ r ∈ I, e r ≥ 0 := Finset.sum_nonneg fun r _ ↦ he r
  have hsumW := hsumF (fun r ↦ θ ^ (r - a)) hW₀
  have hsumU : ∑ r ∈ F, Cstep * e r ≤ Cstep * ∑ r ∈ I, e r := by
    simpa only [one_mul] using hsumF (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hU : μ * E a + ‖v a - v b‖ ≤ K * (μ * E b + P₀ * (Cstep * ∑ r ∈ I, e r)) := by
    refine (add_le_add_left (Finset.single_le_sum (fun r _ ↦ mul_nonneg hμ.le (hE r))
      (Finset.left_mem_Icc.mpr (show a ≤ b by omega))) _).trans (htotal.trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul hP hsumU
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg hCs (he r)) hP₀) _) hK₀
  have hleft := hslope (r := a - 2) (s := a) (by omega) ha
  rw [show a - (a - 2) = 2 by omega] at hleft
  have htriangle : vecNorm (ξ₀ (a - 2) - ξ₀ b) ≤
      vecNorm (ξ₀ (a - 2) - ξ₀ a) + vecNorm (ξ₀ a - ξ₀ b) := by
    simpa only [sub_add_sub_cancel] using chain_vecNorm_add_le (ξ₀ (a - 2) - ξ₀ a) (ξ₀ a - ξ₀ b)
  have hfac : 1 ≤ 1 + 14 * D 2 := by linarith only [hD 2]
  have hbudget {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x + P₀ * (Cstep * y) ≤ (1 + P₀ * Cstep) * (x + y) := by
    nlinarith only [hy, mul_nonneg (mul_nonneg hP₀ hCs) hx]
  have hmain : μ * vecNorm (ξ₀ (a - 2) - ξ₀ b) ≤ C * (μ * E b + ∑ r ∈ I, e r) := by
    have h := (mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add_left hleft _)) hμ.le)
    rw [mul_add, ← hvsub a b] at h
    calc
      _ ≤ (1 + 14 * D 2) * (μ * E a + ‖v a - v b‖) := by
        nlinarith only [h, mul_nonneg hμ.le (hE a),
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) (hD 2)) (norm_nonneg (v a - v b))]
      _ ≤ (1 + 14 * D 2) * (K * (μ * E b + P₀ * (Cstep * ∑ r ∈ I, e r))) :=
        mul_le_mul_of_nonneg_left hU (zero_le_one.trans hfac)
      _ ≤ _ := by
        dsimp only [C]
        rw [mul_assoc (1 + 14 * D 2) K, mul_assoc (1 + 14 * D 2) (K * _)]
        rw [mul_assoc K]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbudget (mul_nonneg hμ.le (hE b)) hsum₀) hK₀)
          (zero_le_one.trans hfac)
  have hlow' : μ * E a ≤ C * (θ ^ (b - a) * (μ * E b) +
      ∑ r ∈ I, θ ^ (r - a) * e r) := by
    let W := ∑ r ∈ I, θ ^ (r - a) * e r
    have hW : 0 ≤ W := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hW₀ r) (he r)
    have hB := mul_le_mul hP hsumW (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hW₀ r) (mul_nonneg hCs (he r))) hP₀
    refine hlow.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hB _) hK₀).trans ?_)
    have hF : 0 ≤ θ ^ (b - a) * (μ * E b) := mul_nonneg (hW₀ b) (mul_nonneg hμ.le (hE b))
    calc
      K * (θ ^ (b - a) * (μ * E b) + P₀ * (Cstep * W)) ≤
          K * ((1 + P₀ * Cstep) * (θ ^ (b - a) * (μ * E b) + W)) :=
        mul_le_mul_of_nonneg_left (hbudget hF hW) hK₀
      _ ≤ (1 + 14 * D 2) * (K * ((1 + P₀ * Cstep) * (θ ^ (b - a) * (μ * E b) + W))) :=
        le_mul_of_one_le_left (mul_nonneg hK₀
          (mul_nonneg (by positivity) (add_nonneg hF hW))) hfac
      _ = _ := by dsimp only [C, W]; ring
  have hrescale {x y z : ℝ} (h : μ * x ≤ C * (μ * y + z)) : x ≤ C * (y + α * z) := by
    have hw := mul_le_mul_of_nonneg_left h hα.le
    dsimp only [μ] at hw
    simpa only [mul_left_comm α C, mul_add α, ← mul_assoc α α⁻¹, mul_inv_cancel₀ hα.ne', one_mul]
      using hw
  refine ⟨?_, ?_⟩
  · simpa only [ξ₀, dite_eq_left ha', dite_eq_left hb] using hrescale hmain
  · have h := hrescale (y := θ ^ (b - a) * E b) (z := ∑ r ∈ I, θ ^ (r - a) * e r)
      (by simpa only [mul_left_comm μ] using hlow')
    simpa only [hW] using h

end QuenchedIntermittency.Separation
