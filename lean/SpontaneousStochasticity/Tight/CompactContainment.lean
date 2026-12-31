module

public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Tight.LargeCube
import SpontaneousStochasticity.Tight.ViscousContainment
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform compact containment after the first viscosity cutoff -/

public section

namespace SpontaneousStochasticity.Tight

open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set
open Interfaces.Tight Contain
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

private theorem tight_centered_oscillation_growth {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) :
    ∃ G : ℝ, 0 < G ∧ ∀ r : ℝ, 1 ≤ r →
      1 + (streamOscillation (openCube 0 r) (anchoredStream hg j)).toReal ≤ G * Real.sqrt r := by
  obtain ⟨B, hB, hbound⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨A, hA⟩ := j.2
  have hA' : Modulus.omegaRegWitness j.1 gamma A := hA
  let D := Real.sqrt d
  let G := 1 + 2 * (B * A) * Real.sqrt (1 + D)
  have hc : 0 ≤ B * A := mul_nonneg hB.le hA'.1
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨G, by dsimp [G]; positivity, ?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hnorm (x : Vec d) (hx : x ∈ openCube 0 r) : vecNorm x ≤ D * r := by
    have hzero : (0 : Vec d) ∈ openCube 0 r := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ hr0]
      exact Metric.mem_ball_self (half_pos hr0)
    change ‖HilbertVec.ofVec x‖ ≤ _
    simpa only [euclideanDist, sub_zero, euclideanNorm_eq_norm_ofVec] using
      tight_euclideanDist_le_cube_side hr0 hx hzero
  have hpoint (x : Vec d) (hx : x ∈ openCube 0 r) :
      matrixOperatorNorm (anchoredStream hg j x) ≤ (B * A) * Real.sqrt (1 + D) * Real.sqrt r := by
    refine ((hbound j A hA').2.1 x).trans ?_
    change (B * A) * Real.sqrt (1 + vecNorm x) ≤ _
    rw [mul_assoc (B * A), ← Real.sqrt_mul (by positivity : 0 ≤ 1 + D)]
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    have hh := hnorm x hx
    linarith only [hh, hr]
  let S := streamOscillation (openCube 0 r) (anchoredStream hg j)
  have hS : S ≤ ENNReal.ofReal (2 * ((B * A) * Real.sqrt (1 + D) * Real.sqrt r)) := by
    refine iSup_le fun x => iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
    have htri : matrixOperatorNorm (anchoredStream hg j x.1 - anchoredStream hg j y.1) ≤
        matrixOperatorNorm (anchoredStream hg j x.1) + matrixOperatorNorm (anchoredStream hg j y.1) := by
      simp only [matrixOperatorNorm_eq_l2_opNorm]
      exact norm_sub_le _ _
    exact htri.trans (by linarith only [hpoint x.1 x.2, hpoint y.1 y.2])
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  rw [ENNReal.toReal_ofReal (by positivity)] at hs
  have hroot : 1 ≤ Real.sqrt r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  change 1 + S.toReal ≤ G * Real.sqrt r
  calc
    _ ≤ Real.sqrt r + 2 * ((B * A) * Real.sqrt (1 + D) * Real.sqrt r) := add_le_add hroot hs
    _ = _ := by dsimp only [G]; ring

/-- Enlarging the coefficient bound and lowering the viscosity gives a
uniform upper bound on the right side of the containment estimate. -/
theorem tight_containment_envelope_le {C nu ν₀ A B r lam : ℝ}
    (hC : 0 < C) (hν₀ : 0 < ν₀) (hν : ν₀ ≤ nu) (hA : 0 < A) (hAB : A ≤ B)
    (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    C * (A / nu) ^ C * Real.exp (-(r * Real.sqrt (nu * lam) / (C * A))) ≤
      C * (B / ν₀) ^ C * Real.exp (-(r * Real.sqrt (ν₀ * lam) / (C * B))) := by
  have hB := hA.trans_le hAB
  have hnu := hν₀.trans_le hν
  have hp := Real.rpow_le_rpow (div_nonneg hA.le hnu.le)
    (div_le_div₀ hB.le hAB hν₀ hν) hC.le
  have he : r * Real.sqrt (ν₀ * lam) / (C * B) ≤ r * Real.sqrt (nu * lam) / (C * A) :=
    div_le_div₀ (mul_nonneg hr (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hν hlam)) hr)
      (mul_pos hC hA) (mul_le_mul_of_nonneg_left hAB hC.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le)
    (Real.exp_le_exp.mpr (neg_le_neg he)) (Real.exp_pos _).le
    (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))

private theorem tight_containment_large_radius_tail {C G ν₀ lam : ℝ}
    (hC : 0 < C) (hG : 0 < G) (hν₀ : 0 < ν₀) (hlam : 0 < lam) :
    Tendsto (fun r : ℝ =>
      Real.exp 1 * (C * (G * Real.sqrt r / ν₀) ^ C *
        Real.exp (-(r * Real.sqrt (ν₀ * lam) / (C * (G * Real.sqrt r))))))
      atTop (𝓝 0) := by
  let b := Real.sqrt (ν₀ * lam) / (C * G)
  have hb : 0 < b := by dsimp [b]; positivity
  have h := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C b hb).comp
    Real.tendsto_sqrt_atTop).const_mul ((Real.exp 1 * C) * (G / ν₀) ^ C))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have harg : r * Real.sqrt (ν₀ * lam) / (C * (G * Real.sqrt r)) = b * Real.sqrt r := by
    conv_lhs =>
      arg 1
      arg 1
      rw [← Real.mul_self_sqrt hr.le]
    dsimp only [b]
    field_simp
  dsimp only [Function.comp_def]
  rw [harg, show G * Real.sqrt r / ν₀ = G / ν₀ * Real.sqrt r by ring,
    Real.mul_rpow (by positivity) hs.le]
  simp only [mul_assoc, neg_mul]

/-- One compact-containing cube works for every positive viscosity at most one
after the initial cube and cutoff have been fixed. -/
theorem tight_compact_containment {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {c : ℝ} (hc : 0 < c)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) (cc : Set (ShellSequence d))
    (hA : ∀ m : ℤ, (d : ℤ) + 3 ≤ m → isSmallViscosityExitEvent hd hg P c m 0 0 (A m 0 0))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaTight cc A)
    (K : Set (Vec d)) (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ+, ∀ (negative : Bool) (x : Vec d), x ∈ K →
      ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 →
        let sample := if negative then Gauge.negateOmegaReg j else j
        (Viscous.livePathLawFor hd hg sample nu x).toMeasure
          {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ (R.val : ℤ))) w ≤ (T : ℝ≥0∞)} <
            ENNReal.ofReal ε := by
  obtain ⟨m₀, _, hKsub, _, he, ν₀, hν₀, _, hsmall⟩ :=
    tight_large_cube_choice hd hg P hc A cc hA j hj K hK T hT hε
  obtain ⟨C, hC, hdet⟩ := tight_viscous_containment_exit d hd
  have hC0 := zero_lt_one.trans_le hC
  obtain ⟨G, hG, hosc⟩ := tight_centered_oscillation_growth hg j
  let lam := (T : ℝ)⁻¹
  have hT0 : (0 : ℝ) < (T : ℝ) := hT
  have hlam : 0 < lam := inv_pos.mpr hT0
  have hlim := (tight_containment_large_radius_tail hC0 hG hν₀ hlam).comp
    tight_triadic_side_tendsto_atTop
  obtain ⟨M, hM, htail⟩ := ((eventually_ge_atTop (max 1 m₀)).and
    (hlim.eventually_lt_const hε)).exists
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hM)
  have hmM := (le_max_right 1 m₀).trans hM
  let R : ℕ+ := ⟨M.toNat, by omega⟩
  have hR : (R.val : ℤ) = M := Int.toNat_of_nonneg hM0.le
  refine ⟨R, ?_⟩
  intro negative x hx nu hnu sample
  rw [hR]
  by_cases hn : nu.1 ≤ ν₀
  · exact (hsmall M hmM negative x hx nu hn).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr he)
  · let r : ℝ := (3 : ℝ) ^ M
    have hr : 1 ≤ r := one_le_zpow₀ (by norm_num) hM0.le
    have hrpos := zero_lt_one.trans_le hr
    have hinner : x ∈ openCube 0 (r / 3) := by
      have hh := hKsub hx
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity),
        Metric.mem_ball] at hh
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity),
        Metric.mem_ball]
      rw [show r / 3 = (3 : ℝ) ^ (M - 1) by
        dsimp only [r]; rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]]
      exact hh.trans_le (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
        (by norm_num))
    let a := nu.1 + (streamOscillation (openCube 0 r) (anchoredStream hg j)).toReal
    have ha : 0 < a := nu.2.trans_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    have haG : a ≤ G * Real.sqrt r := (add_le_add_left hnu _).trans (hosc r hr)
    have hprob := hdet hg j negative nu 0 hrpos hlam T x hinner
    have ht : lam * (T : ℝ) = 1 := inv_mul_cancel₀ hT0.ne'
    refine hprob.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_)
    change Real.exp (lam * (T : ℝ)) * C * (a / nu.1) ^ C *
      Real.exp (-(r * Real.sqrt (nu.1 * lam) / (C * a))) < ε
    rw [ht, mul_assoc (Real.exp 1), mul_assoc (Real.exp 1)]
    exact (mul_le_mul_of_nonneg_left
      (tight_containment_envelope_le hC0 hν₀ (le_of_not_ge hn) ha haG hrpos.le hlam.le)
      (Real.exp_pos _).le).trans_lt htail

end SpontaneousStochasticity.Tight
