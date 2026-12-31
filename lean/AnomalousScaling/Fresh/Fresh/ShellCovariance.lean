module

public import AnomalousScaling.Fresh.Shell.Displays
public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Fresh.Fresh.Geometry
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Cov.Covariance
import AnomalousScaling.Fresh.Cov.Moments
import AnomalousScaling.Fresh.Shell.Average

/-!
# Covariance of an averaged one-shell matrix

Estimate (e.fr.shellcov) follows by comparing the spatial average to the
value at the centre, then comparing that value to the stationary matrix.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Real

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

/-- Estimate (e.fr.shellcov), for a positive-side cube within the inner cube. -/
theorem exists_abs_integral_oneShellAverage_mul_sub_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ (x y : Vec d) (l L k : ℤ), L ≤ k → k ≤ l →
      ∀ (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ L → sideCube y s ⊆ cube x (l - 2) →
      MeasurableSet (sideCube y s) → sideCube y s ⊆ cube x l → 0 < volume (sideCube y s) →
      ∀ i j m n : Fin d,
      |(∫ ω : ℤ → ShellField d,
        volumeAverageMat (sideCube y s) (oneShellMatrix (cube_isDomain x l) (ω k)) i j *
        volumeAverageMat (sideCube y s) (oneShellMatrix (cube_isDomain x l) (ω k)) m n ∂M.P.toMeasure)
        - cstar * Real.log 3 * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * freshC d i j m n| ≤
        C * (3 : ℝ) ^ (2 * γ * (k : ℝ)) *
          ((1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k) +
            (3 : ℝ) ^ (-((d : ℝ) * ((l - k : ℤ) : ℝ)) / 2)) := by
  obtain ⟨A, hA, havg⟩ := exists_psi2Norm_oneShellAverage_le d
  obtain ⟨P, hP, hpt⟩ := exists_psi2Norm_oneShellMatrix_le d
  obtain ⟨H, hH, hinc⟩ := exists_psi2Norm_oneShellMatrix_sub_le d
  obtain ⟨S, hS, hstat⟩ := exists_oneShellStationary_bounds d
  let B := 3 * A + 3 * P + Real.sqrt S
  let E := 6 * (d : ℝ) * H
  let F := Real.sqrt S * (3 : ℝ) ^ ((d : ℝ) / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    dsimp [E]
    positivity
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨2 * B * (E + F), by positivity,
    fun M γ cstar hM hI x y l L k hL hl s hs hside hinner hD hDV hD0 i j m n ↦ ?_⟩
  let μ := M.P.toMeasure
  let D := sideCube y s
  let U := cube_isDomain x l
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha2 : (3 : ℝ) ^ (2 * γ * (k : ℝ)) = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  let q := (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k)
  let r := (3 : ℝ) ^ (-((d : ℝ) * ((l - k : ℤ) : ℝ)) / 2)
  have hq : 0 ≤ q := mul_nonneg (by exact_mod_cast (show 0 ≤ 1 + (k - L) by omega))
    (zpow_nonneg (by norm_num) _)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hy : y ∈ D := fun b ↦ by
    rw [sub_self, abs_zero]
    positivity
  have hyV : y ∈ cube x l := hDV hy
  let av (ω : ℤ → ShellField d) := volumeAverageMat D (oneShellMatrix U (ω k))
  let pt (ω : ℤ → ShellField d) := oneShellMatrix U (ω k) y
  let st (ω : ℤ → ShellField d) := oneShellStationary y (ω k)
  have mav (b c : Fin d) : Measurable (fun ω ↦ av ω b c) :=
    (measurable_average_oneShellMatrix U hD hDV hD0 b c).comp (measurable_pi_apply k)
  have mpt (b c : Fin d) : Measurable (fun ω ↦ pt ω b c) :=
    (measurable_oneShellMatrix U hyV b c).comp (measurable_pi_apply k)
  have mst (b c : Fin d) : Measurable (fun ω ↦ st ω b c) :=
    (measurable_oneShellStationary_apply y b c).comp (measurable_pi_apply k)
  have entry (G : (ℤ → ShellField d) → Mat d) (b c : Fin d) :
      psi2Norm (fun ω ↦ G ω b c) μ ≤ psi2Norm (fun ω ↦ matrixOperatorNorm (G ω)) μ := by
    refine psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    exact abs_entry_le_matrixOperatorNorm _ _ _
  have av₂ (b c : Fin d) := memLp_two_and_integral_sq_le_of_psi2Norm (mav b c)
    (mul_nonneg hA.le ha.le) ((entry av b c).trans (havg M γ cstar hM k l x D hD hDV hD0))
  have pt₂ (b c : Fin d) := memLp_two_and_integral_sq_le_of_psi2Norm (mpt b c)
    (mul_nonneg hP.le ha.le) ((entry pt b c).trans (hpt M γ cstar hM k l x y hyV))
  have st₂ (b c : Fin d) := memLp_two_and_integral_sq_le_of_lintegral (mst b c)
    (B := Real.sqrt S * a) ((lintegral_oneShellEntry_sq_le μ st b c).trans
      ((hstat M γ cstar hM k y).2.1.trans_eq (by
        rw [ha2, mul_pow, Real.sq_sqrt hS.le])))
  have hmav (b c : Fin d) : ∫ ω, av ω b c ^ 2 ∂μ ≤ (B * a) ^ 2 :=
    (av₂ b c).2.trans (pow_le_pow_left₀ (by positivity)
      (by dsimp [B]; nlinarith only [mul_nonneg (Real.sqrt_nonneg S) ha.le, mul_nonneg hP.le ha.le]) 2)
  have hmpt (b c : Fin d) : ∫ ω, pt ω b c ^ 2 ∂μ ≤ (B * a) ^ 2 :=
    (pt₂ b c).2.trans (pow_le_pow_left₀ (by positivity)
      (by dsimp [B]; nlinarith only [mul_nonneg (Real.sqrt_nonneg S) ha.le, mul_nonneg hA.le ha.le]) 2)
  have hmst (b c : Fin d) : ∫ ω, st ω b c ^ 2 ∂μ ≤ (B * a) ^ 2 :=
    (st₂ b c).2.trans (pow_le_pow_left₀ (by positivity)
      (by dsimp [B]; nlinarith only [mul_nonneg hP.le ha.le, mul_nonneg hA.le ha.le]) 2)
  have hE₂ (b c : Fin d) : ∫ ω, (av ω b c - pt ω b c) ^ 2 ∂μ ≤ (E * a * q) ^ 2 := by
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hψ := psi2Norm_oneShellAverage_sub_entry_le M U hD hDV hD0 k b c (mpt b c)
      (B := H * a * (2 * (d : ℝ) * q)) (by positivity) fun z hz ↦ ?_
    · have hmoment := (memLp_two_and_integral_sq_le_of_psi2Norm
        ((mav b c).sub (mpt b c)) (by positivity) hψ).2
      refine hmoment.trans_eq ?_
      dsimp [E]
      ring
    · have hstep := shellModulus_sideCube_le hd hs hside hL hz
      have h := (entry (fun ω ↦ oneShellMatrix U (ω k) z - pt ω) b c).trans
        (hinc M γ cstar hM k l x z (hDV hz) y hyV)
      have hd' : Real.sqrt (vecNormSq (z - y)) = euclideanDist z y := rfl
      rw [hd'] at h
      change psi2Norm (fun ω ↦ (oneShellMatrix U (ω k) z - pt ω) b c) μ ≤ _
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc (H * a), ← inv_div (euclideanDist z y)]
      refine mul_le_mul_of_nonneg_left (hstep.trans_eq ?_) (by positivity)
      dsimp [q]
      ring
  have hF₂ (b c : Fin d) : ∫ ω, (pt ω b c - st ω b c) ^ 2 ∂μ ≤ (F * a * r) ^ 2 := by
    have hρ : 0 < (3 : ℝ) ^ (l - 1) := zpow_pos (by norm_num) _
    have hb := euclideanBall_subset_cube_of_mem_inner (hinner hy)
    have h := ((lintegral_oneShellEntry_sq_le μ (fun ω ↦ pt ω - st ω) b c).trans
      ((hstat M γ cstar hM k y).2.2 _ U _ hρ hb))
    have hweight : ((3 : ℝ) ^ k / (3 : ℝ) ^ (l - 1)) ^ d =
        ((3 : ℝ) ^ ((d : ℝ) / 2) * r) ^ 2 := by
      rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      dsimp only [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    apply (memLp_two_and_integral_sq_le_of_lintegral ((mpt b c).sub (mst b c)) _).2
    refine h.trans_eq ?_
    rw [ha2, hweight]
    congr 1
    dsimp [F]
    rw [show Real.sqrt S * (3 : ℝ) ^ ((d : ℝ) / 2) * a * r =
      Real.sqrt S * (a * ((3 : ℝ) ^ ((d : ℝ) / 2) * r)) by ring,
      mul_pow (Real.sqrt S), Real.sq_sqrt hS.le, mul_pow a, mul_assoc S]
  have h₁ := abs_integral_mul_sub_le_of_secondMoments (av₂ i j).1 (av₂ m n).1
    (pt₂ i j).1 (pt₂ m n).1 (by positivity) (by positivity) (hmav m n) (hmpt i j)
    (hE₂ i j) (hE₂ m n)
  have h₂ := abs_integral_mul_sub_le_of_secondMoments (pt₂ i j).1 (pt₂ m n).1
    (st₂ i j).1 (st₂ m n).1 (by positivity) (by positivity) (hmpt m n) (hmst i j)
    (hF₂ i j) (hF₂ m n)
  have hst : (∫ ω, st ω i j * st ω m n ∂μ) =
      cstar * Real.log 3 * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * freshC d i j m n := by
    have h := congrArg (fun law : Measure (Mat d) ↦ ∫ A, A i j * A m n ∂law)
      (map_oneShellStationary_translate M hI k y)
    have hev (b c : Fin d) : Measurable (fun A : Mat d ↦ A b c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply b)
    have hf : Measurable (fun A : Mat d ↦ A i j * A m n) := (hev i j).mul (hev m n)
    rw [integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval y k).aemeasurable hf.aestronglyMeasurable,
      integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 k).aemeasurable hf.aestronglyMeasurable] at h
    exact h.trans (integral_oneShellStationary_mul_eq_freshC M γ cstar hM hI k i j m n)
  change |(∫ ω, av ω i j * av ω m n ∂μ) - _| ≤ 2 * B * (E + F) * _ * (q + r)
  rw [← hst, ha2]
  refine (abs_sub_le (∫ ω, av ω i j * av ω m n ∂μ)
    (∫ ω, pt ω i j * pt ω m n ∂μ) _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hB.le hE.le) (sq_nonneg a)) hr,
    mul_nonneg (mul_nonneg (mul_nonneg hB.le hF.le) (sq_nonneg a)) hq]

end AnomalousScaling.Fresh
