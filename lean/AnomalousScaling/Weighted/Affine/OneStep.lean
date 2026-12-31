module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.HomogDet.ExcessDecay
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SmoothSmall
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-!
# The two deterministic inputs of one level of the tree

AZ `sections/08-weighted.tex:243-256`: one step of excess decay `(e.wt.onestep)`, which is
Lemma `l.pre.homog`(g) at the index `s = 1/4` with the forcing converted by `(e.pre.holder)`, and
the single-cube perturbation bound `(e.wt.perturb)`, which is Lemma `l.pre.perturb`(b.2) with
`δ = 1` and `G = Q`.

Both hold for every uniformly elliptic field and every comparator `σ > 0`, with constants which
depend only on `d`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- **`(e.wt.onestep)`** (`08:243-250`): there are `k₀ ≥ 4` and `ε_* ∈ (0,1]` such that, if `H` is
a constant antisymmetric matrix with `e = ℰ_{1/32}(U; a - H, σ̄_i) ≤ ε_*` on `U = R(y + □_i)` and
`-∇·a∇u = ∇·g` in `U`, then
`E(u, R(y+□_{i-k₀})) ≤ 3^{-k₀/4} E(u,U) + C (e |∇ℓ(u,U)| + δ_i(U;g))`. -/
theorem exists_excessDecay_onestep (d : ℕ) [NeZero d] :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∃ εstar : ℝ, 0 < εstar ∧ εstar ≤ 1 ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (y : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube R y i) a → ∀ H : Mat d, matTranspose H = -H →
      ∀ σbar : ℤ → ℝ, 0 < σbar i →
      homogErrorS (1 / 32) R y i (fun z ↦ a z - H) (σbar i) ≤ εstar →
      ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R y i) g →
      ∀ u : H1Function (rotCube R y i), IsDivFormWeakSolutionOn a (rotCube R y i) u g →
      ∀ (c : ℝ) (ξ : Vec d), IsAffineMinimizer (rotCube R y i) u.toFun c ξ →
        ENNReal.ofReal (affineExcess (rotCube R y (i - k₀)) u.toFun) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-((k₀ : ℝ) / 4)) *
              affineExcess (rotCube R y i) u.toFun) +
            ENNReal.ofReal C *
              (ENNReal.ofReal (homogErrorS (1 / 32) R y i (fun z ↦ a z - H) (σbar i) *
                slopeMagnitude ξ) + sizeDelta σbar i (rotCube R y i) g) := by
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_excessDecay_rotCube d
  obtain ⟨Cf, hCf, hfrac⟩ := fracSeminorm_le_holderHalfSeminorm d
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * C₀) (by norm_num : (1 : ℝ) < 3)
  have hm1 : 1 ≤ m := by
    refine Nat.one_le_iff_ne_zero.2 fun h ↦ ?_
    rw [h, pow_zero] at hm
    linarith only [hm, hC₀]
  have hC₀' : 0 < C₀ := one_pos.trans_le hC₀
  set Y : ℝ := ((3 : ℝ) ^ m)⁻¹ with hY
  have h3m : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos three_pos _
  have hY0 : 0 < Y := inv_pos.2 h3m
  have hCY : C₀ * Y ≤ 1 / 2 := by
    rw [hY, ← div_eq_mul_inv, div_le_iff₀ h3m]
    linarith only [hm]
  set P : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (4 * m : ℕ)) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num)
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hP0 : 0 < P := one_pos.trans_le hP1
  set εstar : ℝ := min (C₀⁻¹ * (1 / 4) ^ 4) (Y / (2 * C₀ * P * 256)) with hε
  have hε0 : 0 < εstar := lt_min (mul_pos (inv_pos.2 hC₀') (by norm_num))
    (div_pos hY0 (by positivity))
  have hε1 : εstar ≤ 1 := (min_le_left _ _).trans
    ((mul_le_mul (inv_le_one_of_one_le₀ hC₀) (by norm_num : ((1 : ℝ) / 4) ^ 4 ≤ 1)
      (by norm_num) zero_le_one).trans_eq (mul_one 1))
  set C : ℝ := C₀ * P * 4 ^ 7 * (1 + Cf) with hC
  have hCP : 1 ≤ C₀ * P := one_le_mul_of_one_le_of_one_le hC₀ hP1
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCP (by norm_num)) (le_add_of_nonneg_right hCf.le)
  refine ⟨4 * m, by lia, εstar, hε0, hε1, C, hC1,
    fun R hR y i a ha H hH σbar hσ hE g hg u hu c ξ hmin ↦ ?_⟩
  have hdom := rotCube_isDomain hR y i
  have : IsFiniteMeasure (volume.restrict (rotCube R y i)) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  by_cases htop : holderHalfSeminorm (rotCube R y i) g = ∞
  · have hδ : sizeDelta σbar i (rotCube R y i) g = ∞ := by
      rw [sizeDelta, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2
        (mul_pos (inv_pos.2 hσ) (Real.rpow_pos_of_pos three_pos _))).ne']
    rw [hδ, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (one_pos.trans_le hC1)).ne', add_top]
    exact le_top
  have hH' : matTranspose (-H) = -(-H) := by
    rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
  have hb : IsUniformlyElliptic (rotCube R y i) fun z ↦ a z - H := by
    simpa only [← sub_eq_add_neg] using ha.add_constant_skew hH'
  have hbu := Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_sub_const_of_skew
    hH hu
  have hF := hfrac (1 / 4) ⟨by norm_num, le_rfl⟩ R hR y i g
  have hFtop : fracSeminorm (1 / 4) (rotCube R y i) g ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hF
  have h18 : (1 / 4 : ℝ) / 8 = 1 / 32 := by norm_num
  set e := homogErrorS (1 / 32) R y i (fun z ↦ a z - H) (σbar i) with he
  have he' : homogError (1 / 4 / 8) .infinity (.finite 2) R y i (fun z ↦ a z - H) (σbar i) =
      e := by
    rw [h18]
    rfl
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have hstep := hdecay R hR y i _ hb (σbar i) hσ (1 / 4) (by norm_num) le_rfl g hg hFtop u hbu
    (by
      rw [he']
      exact hE.trans (min_le_left _ _))
    (4 * m) (by lia) c ξ hmin
  rw [he', ← hP] at hstep
  have hhalf : (3 : ℝ) ^ (-(((4 * m : ℕ) : ℝ) / 2)) = Y * Y := by
    rw [hY, ← mul_inv, ← pow_add, ← Real.rpow_natCast 3 (m + m), ← Real.rpow_neg three_pos.le]
    congr 1
    push_cast
    ring
  have hquart : (3 : ℝ) ^ (-(((4 * m : ℕ) : ℝ) / 4)) = Y := by
    rw [hY, ← Real.rpow_natCast 3 m, ← Real.rpow_neg three_pos.le]
    congr 1
    push_cast
    ring
  have hs4 : (1 / 4 : ℝ) ^ (-4 : ℝ) = 256 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have hs7 : (1 / 4 : ℝ) ^ (-7 : ℝ) = 4 ^ 7 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  rw [hhalf, hs4, hs7] at hstep
  rw [hquart]
  set X := affineExcess (rotCube R y i) u.toFun
  set S := slopeMagnitude ξ
  set G := (holderHalfSeminorm (rotCube R y i) g).toReal with hG
  set F := (fracSeminorm (1 / 4) (rotCube R y i) g).toReal with hFdef
  have hX0 : 0 ≤ X := affineExcess_nonneg _ _
  have hS0 : 0 ≤ S := slopeMagnitude_nonneg _
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  set w : ℝ := (σbar i)⁻¹ * (3 : ℝ) ^ ((i : ℝ) / 2) with hw
  have hw0 : 0 ≤ w := mul_nonneg (inv_nonneg.2 hσ.le) (Real.rpow_nonneg three_pos.le _)
  have hδ : sizeDelta σbar i (rotCube R y i) g = ENNReal.ofReal (w * G) := by
    rw [sizeDelta, ENNReal.ofReal_mul hw0, hG, ENNReal.ofReal_toReal htop]
  have hforce : (σbar i)⁻¹ * (3 : ℝ) ^ (1 / 4 * (i : ℝ)) * F ≤ Cf * (w * G) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hF
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg hCf.le (Real.rpow_nonneg three_pos.le _)), ← hG, ← hFdef] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.2 hσ.le)
      (Real.rpow_nonneg three_pos.le _))).trans_eq ?_
    have h3 : (3 : ℝ) ^ ((i : ℝ) / 2) =
        (3 : ℝ) ^ (1 / 4 * (i : ℝ)) * (3 : ℝ) ^ ((1 / 2 - 1 / 4) * (i : ℝ)) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    rw [hw, h3]
    ring
  have hcoef : C₀ * (Y * Y + P * 256 * e) ≤ Y := by
    have h1 : C₀ * Y * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hCY hY0.le
    have h2 : e * (2 * C₀ * P * 256) ≤ Y :=
      (le_div_iff₀ (by positivity)).1 (hE.trans (min_le_right _ _))
    linarith only [h1, h2]
  have hreal : affineExcess (rotCube R y (i - (4 * m : ℕ))) u.toFun ≤
      Y * X + C * (e * S + w * G) := by
    refine hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef hX0) ?_)
    have h1 : e * S + (σbar i)⁻¹ * (3 : ℝ) ^ (1 / 4 * (i : ℝ)) * F ≤
        (1 + Cf) * (e * S + w * G) := by
      have h2 : 0 ≤ Cf * (e * S) := mul_nonneg hCf.le (mul_nonneg he0 hS0)
      linarith only [hforce, h2, mul_nonneg hw0 hG0]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [hC]
    ring
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  rw [hδ, ← ENNReal.ofReal_add (mul_nonneg he0 hS0) (mul_nonneg hw0 hG0),
    ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (mul_nonneg hY0.le hX0)
      (mul_nonneg hC0 (add_nonneg (mul_nonneg he0 hS0) (mul_nonneg hw0 hG0)))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **`(e.wt.perturb)`** (`08:251-255`): for a rotated cube `Q = R(x + □_i)` and an antisymmetric
`q ∈ C^{1,1}(Q)` with `φ = σ⁻¹(3^i ‖∇q‖ + 3^{2i} ‖∇²q‖) ≤ c`,
`ℰ_{1/32}(Q; a + q - (q)_Q, σ) ≤ 2 ℰ_{1/32}(Q; a, σ) + C φ` if `ℰ_{1/32}(Q; a, σ) ≤ 1`. -/
theorem exists_homogErrorS_add_skew_le_two_mul (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube R x i) a → ∀ σ : ℝ, 0 < σ →
      ∀ q : Vec d → Mat d, IsSkewW2Infty (rotCube R x i) q →
      skewSize σ i (rotCube R x i) q ≤ ENNReal.ofReal c →
      homogErrorS (1 / 32) R x i a σ ≤ 1 →
        homogErrorS (1 / 32) R x i
            (fun y ↦ a y + (q y - volumeAverageMat (rotCube R x i) q)) σ ≤
          2 * homogErrorS (1 / 32) R x i a σ +
            C * (skewSize σ i (rotCube R x i) q).toReal := by
  obtain ⟨K, hK, hmain⟩ := homogErrorS_add_smooth_skew_sq_le (d := d) hd
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨K⁻¹, inv_pos.2 hK0, K, hK, fun R hR x i a ha σ hσ q hq hφ hE ↦ ?_⟩
  have hvol : 0 < (volume (rotCube R x i)).toReal := by
    rw [volume_toReal_rotCube hR]
    exact pow_pos (zpow_pos three_pos _) _
  have hB : (skewSize σ i (rotCube R x i) q).toReal ≤ K⁻¹ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ
    rwa [ENNReal.toReal_ofReal (inv_nonneg.2 hK0.le)] at h
  have h := hmain hR (rotCube_isDomain hR x i).1.measurableSet hvol subset_rfl ha hq hσ
    (s := 1 / 32) (δ := 1) (by norm_num) (by norm_num) one_pos le_rfl hE hB
  rw [inv_one, mul_one] at h
  set B := (skewSize σ i (rotCube R x i) q).toReal
  set E := homogErrorS (1 / 32) R x i a σ
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hKB : K * B ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hB hK0.le
    rwa [mul_inv_cancel₀ hK0.ne'] at h1
  refine (sq_le_sq₀ (homogErrorS_nonneg (by norm_num) ..)
    (add_nonneg (mul_nonneg two_pos.le hE0) (mul_nonneg hK0.le hB0))).1 (h.trans ?_)
  have h1 : (1 + 1 + K * B) * E ^ 2 ≤ (2 * E) ^ 2 := by
    have h2 : (1 + 1 + K * B) * E ^ 2 ≤ 4 * E ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hKB]) (sq_nonneg E)
    exact h2.trans_eq (by ring)
  have h3 : K * B ^ 2 ≤ (K * B) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) (sq_nonneg B)
  have h4 : 0 ≤ 2 * (2 * E) * (K * B) :=
    mul_nonneg (mul_nonneg two_pos.le (mul_nonneg two_pos.le hE0)) (mul_nonneg hK0.le hB0)
  rw [add_sq]
  linarith only [h1, h3, h4]

end AnomalousScaling.Weighted
