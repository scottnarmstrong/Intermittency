module

public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.Descent.Harmonic
import QuenchedIntermittency.Separation.Growth.Errors.ActiveReadout

/-!
# Reading off slope and excess below a Poisson comparison

The part of Step D6.1 of *Quenched intermittency* (`sections/13-bshells.tex:262–273`) which uses no
property of the shells. If `u = ℓ + ψ + h + R` in `□_r` with `ℓ` the best affine fit and `h`
harmonic, then the slope of `u` in `□_{r-J}` and its excess in `□_{r-J+2}` are those of `ψ`, up to
the parent excess (with a factor `3^{-J}` for the excess) and `3^{(1+d/2)J} 3^{-r} ‖R‖`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ}

/-- The slope `∇ℓ(f, □_l)` of the best affine fit on the centred cube, `0` off `L²(□_l)`. -/
@[expose] noncomputable def originSlope (l : ℤ) (f : Vec d → ℝ) : Vec d :=
  open Classical in
  if h : MemLp f 2 (volume.restrict (cube (0 : Vec d) l)) then
    affineSlope (cube 0 l) (cube_isDomain 0 l) (h.toLp f) else 0

theorem originSlope_eq {l : ℤ} {f : Vec d → ℝ}
    (h : MemLp f 2 (volume.restrict (cube (0 : Vec d) l))) :
    originSlope l f = affineSlope (cube 0 l) (cube_isDomain 0 l) (h.toLp f) := by
  rw [originSlope, dite_eq_left h]

/-- The loss `3^{(1+d/2)J}` of volume comparison over `J` scales. -/
@[expose] noncomputable def volumeLoss (d J : ℕ) : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * J)

theorem volumeLoss_eq (d J : ℕ) :
    volumeLoss d J = (3 : ℝ) ^ J * Real.sqrt (((3 : ℝ) ^ J) ^ d) := by
  rw [volumeLoss, Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast 3 (J * d),
    ← Real.rpow_mul three_pos.le, ← Real.rpow_natCast 3 J, ← Real.rpow_add three_pos]
  congr 1
  push_cast
  ring

theorem one_le_volumeLoss (d J : ℕ) : 1 ≤ volumeLoss d J :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem natCast_le_volumeLoss (d J : ℕ) : (J : ℝ) ≤ volumeLoss d J := by
  have h1 : (J : ℝ) ≤ (3 : ℝ) ^ J := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  rw [volumeLoss_eq]
  exact h1.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.2 (one_le_pow₀ (one_le_pow₀ (by norm_num)))))

theorem affineExcessScaled_nonneg' (l : ℤ) (W : Set (Vec d)) (f : Vec d → ℝ) :
    0 ≤ affineExcessScaled l W f :=
  mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)

/-- The excess is at most the distance to a given affine function. -/
theorem affineExcessScaled_le_dist (l : ℤ) (W : Set (Vec d)) (f : Vec d → ℝ) (c : ℝ) (ξ : Vec d) :
    affineExcessScaled l W f ≤
      (3 : ℝ) ^ (-l) * normalizedL2On W fun x ↦ f x - affineEval c ξ x :=
  mul_le_mul_of_nonneg_left (affineExcessRaw_le_affineDistOn W f c ξ) (zpow_nonneg three_pos.le _)

theorem excess_congr_ae (l : ℤ) {W : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict W] g) : affineExcessScaled l W f = affineExcessScaled l W g := by
  have hd (c : ℝ) (ξ : Vec d) : affineDistOn W f c ξ = affineDistOn W g c ξ := by
    unfold affineDistOn normalizedL2On volumeAverage
    exact congrArg (fun t ↦ Real.sqrt (_ * t)) (integral_congr_ae (h.mono fun x hx ↦ by
      simp only [hx]))
  simp only [affineExcessScaled, affineExcessRaw, affineDistSet, hd]

theorem affineExcessScaled_le_osc (l : ℤ) (W : Set (Vec d)) (f : Vec d → ℝ) :
    affineExcessScaled l W f ≤ cubeOscillation W l f := by
  refine (affineExcessScaled_le_dist l W f (volumeAverage W f) 0).trans_eq ?_
  simp [cubeOscillation, affineEval, vecDot]

private theorem memLp_affine (l : ℤ) (c : ℝ) (ξ : Vec d) :
    MemLp (affineEval c ξ) 2 (volume.restrict (cube (0 : Vec d) l)) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) l).2.2.1
  simpa only [affineLiftH1_toFun, affineLift_eq_affineEval, vecDot_zero_right, sub_zero] using
    (affineLiftH1 (isBox_cube (0 : Vec d) l).isDomain.isSobolevRegularDomain (0 : Vec d) c ξ).memL2

/-- The excess is subadditive. -/
theorem excess_add_le_add (l : ℤ) {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) l)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) l))) :
    affineExcessScaled l (cube 0 l) (fun x ↦ f x + g x) ≤
      affineExcessScaled l (cube 0 l) f + affineExcessScaled l (cube 0 l) g := by
  obtain ⟨a, ha⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) l) hf
  obtain ⟨b, hb⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) l) hg
  set p := affineSlope (cube (0 : Vec d) l) (cube_isDomain 0 l) (hf.toLp f)
  set q := affineSlope (cube (0 : Vec d) l) (cube_isDomain 0 l) (hg.toLp g)
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) l).2.2.1
  have h := normalizedL2On_add_le (hf.sub (memLp_affine l a p)) (hg.sub (memLp_affine l b q))
  have he : ((f - affineEval a p) + (g - affineEval b q)) =
      fun x ↦ (f x + g x) - affineEval (a + b) (p + q) x := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, affineEval, vecDot_add_left]
    ring
  change normalizedL2On _ ((f - affineEval a p) + (g - affineEval b q)) ≤ _ at h
  rw [he] at h
  refine (affineExcessScaled_le_dist l _ _ (a + b) (p + q)).trans ?_
  have h2 := mul_le_mul_of_nonneg_left h (zpow_nonneg three_pos.le (-l))
  rw [mul_add] at h2
  refine h2.trans_eq ?_
  change (3 : ℝ) ^ (-l) * affineDistOn _ f a p + (3 : ℝ) ^ (-l) * affineDistOn _ g b q = _
  rw [ha, hb]
  rfl

private theorem excess_affine (l : ℤ) (c : ℝ) (ξ : Vec d) :
    affineExcessScaled l (cube (0 : Vec d) l) (affineEval c ξ) = 0 := by
  refine le_antisymm ((affineExcessScaled_le_dist l _ _ c ξ).trans_eq ?_)
    (affineExcessScaled_nonneg' l _ _)
  simp [normalizedL2On, volumeAverage]

/-- The parent excess controls the excess two scales below. -/
theorem excess_le_parent (r : ℤ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) (r + 2)))) :
    affineExcessScaled r (cube (0 : Vec d) r) f ≤
      9 * Real.sqrt ((9 : ℝ) ^ d) * affineExcessScaled (r + 2) (cube 0 (r + 2)) f := by
  have h := excess_le_of_subset_box (isBox_cube (0 : Vec d) (r + 2)) (isBox_cube (0 : Vec d) r)
    (compare_cube_mono 0 (by omega)) hf
  rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ (three_ne_zero' ℝ),
    show r + 2 - r = 2 by omega] at h
  norm_num only at h
  exact h

/-- **The readout of Step D6.1.** -/
theorem exists_descent_readout (d : ℕ) [NeZero d] :
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ (r : ℤ) (J : ℕ), k₀ + 3 ≤ J →
      ∀ (u : H1Function (cube (0 : Vec d) (r + 2))) (ell ψ h : H1Function (cube (0 : Vec d) r))
        (c : ℝ) (ξ b : Vec d),
      ell.toFun = affineEval c ξ → IsAffineMinimizer (cube 0 r) u.toFun c ξ →
      IsWeaklyHarmonicOn (cube 0 r) h →
      let E := affineExcessScaled (r + 2) (cube 0 (r + 2)) u.toFun
      let M := cubeOscillation (cube 0 r) r ψ.toFun
      let ε := (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r)
        fun x ↦ u.toFun x - ell.toFun x - ψ.toFun x - h.toFun x
      vecNorm (originSlope (r - J) u.toFun - (ξ + b)) ≤
          vecNorm (originSlope (r - J) ψ.toFun - b) +
            affineExcessScaled (r - J) (cube 0 (r - J)) ψ.toFun +
            C * (E + M) + C * volumeLoss d J * ε ∧
      affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) u.toFun ≤
          affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) ψ.toFun +
            C * (3 : ℝ) ^ (-(J : ℤ)) * (E + M) + C * volumeLoss d J * ε := by
  obtain ⟨Cr, hCr, hread⟩ := Separation.qigrowA_active_readout d
  obtain ⟨Cs, hCs, k₀, hstep⟩ := exists_descent_excess_step d
  set P : ℝ := 9 * Real.sqrt ((9 : ℝ) ^ d) with hP
  have hP1 : 1 ≤ P := by
    have : 1 ≤ Real.sqrt ((9 : ℝ) ^ d) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
    linarith only [this, hP]
  refine ⟨Cr + 15 + 9 * Cs * P + 1, k₀, by positivity, ?_⟩
  intro r J hJ u ell ψ h c ξ b hell hmin hh E M ε
  have hε0 : 0 ≤ ε := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hE0 : 0 ≤ E := affineExcessScaled_nonneg' _ _ _
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hW1 := one_le_volumeLoss d J
  have hCsP : 0 ≤ 9 * Cs * P := by positivity
  have hmem (l : ℤ) (hl : l ≤ r) (w : H1Function (cube (0 : Vec d) r)) :
      MemLp w.toFun 2 (volume.restrict (cube (0 : Vec d) l)) :=
    w.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 hl) le_rfl)
  have hmemu (l : ℤ) (hl : l ≤ r) : MemLp u.toFun 2 (volume.restrict (cube (0 : Vec d) l)) :=
    u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
  constructor
  · have H := hread r (r - J) (by omega) u ell ψ h c ξ b hell hmin hh
    rw [originSlope_eq (hmemu _ (by omega)), originSlope_eq (hmem _ (by omega) ψ)]
    rw [show r - (r - J) = ((J : ℕ) : ℤ) by omega, zpow_natCast, ← volumeLoss_eq,
      H1Function.sub_toFun, H1Function.sub_toFun, H1Function.sub_toFun] at H
    have h0 := affineExcessScaled_nonneg' (r - J) (cube (0 : Vec d) (r - J)) u.toFun
    have H2 := (le_add_of_nonneg_right h0).trans H
    have h1 : Cr * (E + M) ≤ (Cr + 15 + 9 * Cs * P + 1) * (E + M) :=
      mul_le_mul_of_nonneg_right (by linarith only [hCsP]) (add_nonneg hE0 hM0)
    have h2 : (Cr + 15 * volumeLoss d J) * ε ≤
        (Cr + 15 + 9 * Cs * P + 1) * volumeLoss d J * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      nlinarith only [hW1, mul_nonneg hCr.le (sub_nonneg.2 hW1),
        mul_nonneg hCsP (zero_le_one.trans hW1)]
    exact H2.trans (add_le_add (add_le_add_right h1 _) h2)
  · obtain ⟨v, hv, hva⟩ := exists_harmonicRepresentative_full
      (compare_cube_domain (0 : Vec d) r).1.isOpen hh
    have hvh : v =ᵐ[volume.restrict (cube (0 : Vec d) r)] h.toFun := by
      filter_upwards [ae_restrict_of_ae hva,
        ae_restrict_mem (cube_isDomain (0 : Vec d) r).1.measurableSet] with x h1 h2
      rw [h1, Set.indicator_of_mem h2]
    set F : Vec d → ℝ := fun x ↦ u.toFun x - ell.toFun x - ψ.toFun x with hF
    have hFm (l : ℤ) (hl : l ≤ r) : MemLp F 2 (volume.restrict (cube (0 : Vec d) l)) :=
      ((hmemu l hl).sub (hmem l hl ell)).sub (hmem l hl ψ)
    have hvm : MemLp v 2 (volume.restrict (cube (0 : Vec d) r)) := h.memL2.ae_eq hvh.symm
    have H := hstep 0 r (J - 2) (by omega) F v hv (hFm r le_rfl) ((hFm r le_rfl).sub hvm)
    rw [show r - ((J - 2 : ℕ) : ℤ) = r - J + 2 by omega] at H
    have hnorm : normalizedL2On (cube (0 : Vec d) r) (fun y ↦ F y - v y) =
        normalizedL2On (cube 0 r)
          fun x ↦ u.toFun x - ell.toFun x - ψ.toFun x - h.toFun x := by
      unfold normalizedL2On volumeAverage
      refine congrArg (fun t ↦ Real.sqrt (_ * t)) (integral_congr_ae ?_)
      exact hvh.mono fun x hx ↦ by simp only [hF, hx]
    rw [hnorm] at H
    change _ ≤ _ + _ * ε at H
    -- the excess of `u - ℓ - ψ` on the large cube
    have hFE : affineExcessScaled r (cube (0 : Vec d) r) F ≤ P * (E + M) := by
      have hsub : F = fun x ↦ (u.toFun x - ell.toFun x) + -ψ.toFun x := by
        funext x; simp only [hF]; ring
      have h1 := excess_add_le_add r ((hmemu r le_rfl).sub ell.memL2) ψ.memL2.neg
      have h2 : affineExcessScaled r (cube (0 : Vec d) r) (u.toFun - ell.toFun) ≤ P * E := by
        refine le_trans ?_ (excess_le_parent r u.memL2)
        refine (affineExcessScaled_le_dist r _ _ 0 0).trans_eq ?_
        rw [affineExcessScaled, ← hmin, affineDistOn, hell]
        simp [affineEval, vecDot]
      have h3 : affineExcessScaled r (cube (0 : Vec d) r) (-ψ.toFun) ≤ M := by
        refine (affineExcessScaled_le_osc r _ _).trans_eq ?_
        have hav : volumeAverage (cube (0 : Vec d) r) (-ψ.toFun) =
            -volumeAverage (cube (0 : Vec d) r) ψ.toFun := by
          simp only [volumeAverage, Pi.neg_apply, integral_neg, mul_neg]
        change _ * _ = _ * _
        unfold normalizedL2On
        rw [hav]
        congr 3
        funext x
        simp only [Pi.neg_apply]
        ring
      rw [hsub]
      refine h1.trans ((add_le_add h2 h3).trans ?_)
      nlinarith only [mul_nonneg (sub_nonneg.2 hP1) hM0]
    have hpow : (3 : ℝ) ^ (-((J - 2 : ℕ) : ℤ)) = 9 * (3 : ℝ) ^ (-(J : ℤ)) := by
      rw [show -((J - 2 : ℕ) : ℤ) = 2 + -(J : ℤ) by omega, zpow_add₀ three_ne_zero]
      norm_num
    have hloss : (3 : ℝ) ^ (J - 2) * Real.sqrt (((3 : ℝ) ^ (J - 2)) ^ d) ≤ volumeLoss d J := by
      rw [volumeLoss_eq]
      have h3 : (3 : ℝ) ^ (J - 2) ≤ 3 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have hsplit : u.toFun = fun x ↦ (F x + ell.toFun x) + ψ.toFun x := by
      funext x; simp only [hF]; ring
    have hl : r - (J : ℤ) + 2 ≤ r := by omega
    have h4 := excess_add_le_add (r - J + 2) ((hFm _ hl).add (hmem _ hl ell)) (hmem _ hl ψ)
    have h5 := excess_add_le_add (r - J + 2) (hFm _ hl) (hmem _ hl ell)
    rw [hell, excess_affine, add_zero, ← hell] at h5
    have h6 : affineExcessScaled (r - J + 2) (cube (0 : Vec d) (r - J + 2)) u.toFun ≤
        affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) F +
          affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) ψ.toFun := by
      refine (le_of_eq ?_).trans (h4.trans (add_le_add_left h5 _))
      exact congrArg _ hsplit
    rw [hpow] at H
    have h3J : (0 : ℝ) ≤ (3 : ℝ) ^ (-(J : ℤ)) := by positivity
    have h7 : Cs * (9 * (3 : ℝ) ^ (-(J : ℤ))) * affineExcessScaled r (cube (0 : Vec d) r) F ≤
        (Cr + 15 + 9 * Cs * P + 1) * (3 : ℝ) ^ (-(J : ℤ)) * (E + M) := by
      calc _ ≤ Cs * (9 * (3 : ℝ) ^ (-(J : ℤ))) * (P * (E + M)) :=
            mul_le_mul_of_nonneg_left hFE (by positivity)
        _ = 9 * Cs * P * ((3 : ℝ) ^ (-(J : ℤ)) * (E + M)) := by ring
        _ ≤ (Cr + 15 + 9 * Cs * P + 1) * ((3 : ℝ) ^ (-(J : ℤ)) * (E + M)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCr])
            (mul_nonneg h3J (add_nonneg hE0 hM0))
        _ = _ := by ring
    have h8 : (Cs + (3 : ℝ) ^ (J - 2) * Real.sqrt (((3 : ℝ) ^ (J - 2)) ^ d)) * ε ≤
        (Cr + 15 + 9 * Cs * P + 1) * volumeLoss d J * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      have hCsle : Cs ≤ 9 * Cs * P := by nlinarith only [mul_nonneg hCs (sub_nonneg.2 hP1), hCs]
      have h9 : Cs ≤ 9 * Cs * P * volumeLoss d J :=
        hCsle.trans (le_mul_of_one_le_right hCsP hW1)
      nlinarith only [h9, hloss, mul_nonneg hCr.le (zero_le_one.trans hW1), hW1]
    linarith only [h6, H, h7, h8]

end QuenchedIntermittency.QuadrupoleGrowth
