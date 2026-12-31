module

public import SpontaneousStochasticity.LocalBlock.AffineApproximation
public import SpontaneousStochasticity.LocalBlock.HarmonicInterior
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.LocalBlock.SlopeCoordinates
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common slope and child affine approximations -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- A single harmonic slope is chosen at the parent center before the
child is chosen. The child intercept is then the harmonic value at that
child center minus the common linear term. -/
theorem localBlock_parentTaylor (d : ℕ) [NeZero d] :
    ∃ C' C : ℝ, 0 < C' ∧ 0 < C ∧
    ∀ (j k1 k2 : ℤ) (_hk2 : 2 ≤ k2) (z : Vec d) (c A : ℝ),
      let n1 := j + k1
      let n2 := n1 + k2
      let Q := openCube z ((3 : ℝ) ^ (n2 + 1))
      ∀ (u v : H1Function Q),
        IsWeaklyHarmonicOn Q v →
        (∀ᵐ x ∂volume.restrict Q, |v.toFun x - c| ≤ 54 * (d : ℝ) * (3 : ℝ) ^ n2) →
        (3 : ℝ) ^ (-n2) * normalizedL2On Q (fun x => u.toFun x - v.toFun x) ≤ A →
        ∃ p : Vec d, vecNorm p ≤ C' ∧
          ∀ y : Vec d, let V := openCube y ((3 : ℝ) ^ (j + 2))
          V ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)) →
          ∃ c' : ℝ,
            (3 : ℝ) ^ (-j) * normalizedL2On V (fun x => u.toFun x - vecDot p x - c') ≤
              C * (3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) * A := by
  obtain ⟨C, hC, hH⟩ := localBlock_weakHarmonicInterior d
  let Cs := Real.sqrt (d : ℝ) * (18 * d * C)
  let H := 6 * (d : ℝ) * C
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hH₀ : 0 < H := by dsimp only [H]; positivity
  refine ⟨Cs, 81 / 4 * (d : ℝ) * H, by dsimp only [Cs]; positivity, by positivity, ?_⟩
  intro j k1 k2 hk2 z c A n1 n2 Q u v hv hOsc hpar
  let R := (3 : ℝ) ^ (n2 + 1)
  let B := (3 : ℝ) ^ n2
  let M := 54 * (d : ℝ) * B
  have hB : 0 < B := by dsimp only [B]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hr : R = 3 * B := by
    dsimp only [R, B]
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  obtain ⟨vR, hvR, ha, hp, hess⟩ := hH z R c M hR (by dsimp only [M]; positivity) v hv hOsc
  let V := vR ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)
  let pL := fderiv ℝ V (toEuc z)
  obtain ⟨p, hpL, hpn⟩ := localBlock_slopeCoordinates pL
  have hp' : ‖pL‖ ≤ 18 * (d : ℝ) * C := hp.trans_eq (by
    rw [hr]
    dsimp only [M]
    field_simp
    ring)
  refine ⟨p, hpn.trans (mul_le_mul_of_nonneg_left hp' (Real.sqrt_nonneg _)), ?_⟩
  intro y U hU
  have hR₃ : R / 3 = B := by rw [hr]; ring
  have hScale : (3 : ℝ) ^ (n1 + 2) ≤ B :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp only [B, n2]; omega)
  have hsub {r r' : ℝ} (h₁ : 0 < r) (h₂ : 0 < r') (hr : r ≤ r') :
      openCube z r ⊆ openCube z r' := by
    rw [Classical.openCube_eq_supBall z h₁, Classical.openCube_eq_supBall z h₂]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right hr (by norm_num))
  have hsmall : openCube z ((3 : ℝ) ^ (n1 + 2)) ⊆ openCube z (R / 3) := by
    rw [hR₃]
    exact hsub (by positivity) hB hScale
  have hU₂ : U ⊆ openCube z (2 * R / 3) := hU.trans (hsmall.trans
    (hsub (by positivity) (by positivity) (by linarith only [hR])))
  have hUQ : U ⊆ Q := hU₂.trans (hsub (by positivity) hR (by linarith only [hR]))
  have hV : ContDiff ℝ 2 V := (hvR.of_le (by simp)).comp toEuc.symm.contDiff
  have hvEq : (fun x => V (toEuc x)) = vR := by
    funext x
    simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hAE : v.toFun =ᵐ[volume.restrict U] V ∘ toEuc := by
    rw [show V ∘ toEuc = vR from hvEq]
    exact ha.symm.filter_mono (ae_mono (Measure.restrict_mono hU₂ le_rfl))
  have hess' (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (n1 + 2))) :
      ‖fderiv ℝ (fderiv ℝ V) (toEuc x)‖ ≤ H * (3 : ℝ) ^ (-n2) := by
    refine (hess x (hsmall hx)).trans_eq ?_
    rw [hr, zpow_neg]
    dsimp only [M, H, B]
    field_simp
    ring
  refine ⟨V (toEuc y) - pL (toEuc y), ?_⟩
  have hApprox := localBlock_affineApproximation u.toFun v.toFun V hV j k1 k2 z y hH₀.le
    hUQ hU hAE (u.memL2.sub v.memL2) hpar hess'
  change (3 : ℝ) ^ (-j) * normalizedL2On U
    (fun x => u.toFun x - pL (toEuc x) - (V (toEuc y) - pL (toEuc y))) ≤ _ at hApprox
  simpa only [hpL] using hApprox

end SpontaneousStochasticity.LocalBlock
