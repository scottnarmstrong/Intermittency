module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Shared.WindowCoord
import AnomalousScaling.Prelim.HomogDet.Transport
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Calculus of the normalized size

The scale comparison, seminorm laws and rigid invariance of AZ
sections/05-preliminaries.tex:313.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem holderHalfSup_add_le (U : Set (Vec d)) (f g : Vec d → Vec d) :
    holderHalfSup U (f + g) ≤ holderHalfSup U f + holderHalfSup U g := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  let a := vecNorm (x - y) ^ (1 / 2 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Homogenization.Book.Ch02.vecNorm_nonneg _) _
  have hb : vecNorm ((f + g) x - (f + g) y) ≤ vecNorm (f x - f y) + vecNorm (g x - g y) := by
    change vecNorm (f x + g x - (f y + g y)) ≤ _
    rw [add_sub_add_comm]
    unfold vecNorm
    rw [WithLp.toLp_add]
    exact norm_add_le _ _
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hb ha)).trans ?_
  rw [add_div, ENNReal.ofReal_add (div_nonneg (Homogenization.Book.Ch02.vecNorm_nonneg _) ha)
    (div_nonneg (Homogenization.Book.Ch02.vecNorm_nonneg _) ha)]
  exact add_le_add (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl))
    (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl))

private theorem regHolderHalfSeminorm_add_le (U : Set (Vec d)) (f g : Vec d → Vec d) :
    holderHalfSeminorm U (f + g) ≤ holderHalfSeminorm U f + holderHalfSeminorm U g := by
  conv_rhs => rw [holderHalfSeminorm, holderHalfSeminorm]
  refine ENNReal.le_iInf₂_add_iInf₂ fun f' hf g' hg ↦ ?_
  have h : f' + g' =ᵐ[volume.restrict U] f + g :=
    hf.mp (hg.mono fun _ hy hx ↦ by simp only [Pi.add_apply, hx, hy])
  exact (iInf₂_le (f' + g') h).trans (holderHalfSup_add_le U f' g')

private theorem holderHalfSup_smul_eq (U : Set (Vec d)) (c : ℝ) (g : Vec d → Vec d) :
    holderHalfSup U (c • g) = ENNReal.ofReal |c| * holderHalfSup U g := by
  simp only [holderHalfSup, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  simp only [Pi.smul_apply, ← smul_sub, vecNorm_smul, mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg c)]

private theorem regHolderHalfSeminorm_smul_le (U : Set (Vec d)) {c : ℝ} (hc : c ≠ 0)
    (g : Vec d → Vec d) :
    holderHalfSeminorm U (c • g) ≤ ENNReal.ofReal |c| * holderHalfSeminorm U g := by
  conv_rhs => rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne'
    ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun g' hg ↦ ?_
  have h : (c • g' : Vec d → Vec d) =ᵐ[volume.restrict U] c • g :=
    hg.mono fun x hx ↦ by simp only [Pi.smul_apply, hx]
  exact (iInf₂_le (f := fun f (_ : f =ᵐ[volume.restrict U] c • g) ↦ holderHalfSup U f)
    (c • g') h).trans_eq (holderHalfSup_smul_eq U c g')

private theorem regHolderHalfSeminorm_smul_eq (U : Set (Vec d)) (c : ℝ) (g : Vec d → Vec d) :
    holderHalfSeminorm U (c • g) = ENNReal.ofReal |c| * holderHalfSeminorm U g := by
  by_cases hc : c = 0
  · have hs : holderHalfSup U ((0 : ℝ) • g) = 0 := by
      simpa only [abs_zero, ENNReal.ofReal_zero, zero_mul] using holderHalfSup_smul_eq U 0 g
    subst c
    rw [abs_zero, ENNReal.ofReal_zero, zero_mul]
    have h : holderHalfSeminorm U ((0 : ℝ) • g) ≤ holderHalfSup U ((0 : ℝ) • g) :=
      iInf₂_le (f := fun f (_ : f =ᵐ[volume.restrict U] (0 : ℝ) • g) ↦ holderHalfSup U f) _
        Filter.EventuallyEq.rfl
    exact le_antisymm (h.trans_eq hs) bot_le
  refine le_antisymm (regHolderHalfSeminorm_smul_le U hc g) ?_
  have h := regHolderHalfSeminorm_smul_le U (inv_ne_zero hc) (c • g)
  rw [inv_smul_smul₀ hc, abs_inv] at h
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c),
    mul_inv_cancel₀ (abs_ne_zero.2 hc), ENNReal.ofReal_one, one_mul]

/-- The Hölder forcing size is subadditive. -/
theorem sizeDelta_add_le (σbar : ℤ → ℝ) (l : ℤ) (U : Set (Vec d)) (f g : Vec d → Vec d) :
    sizeDelta σbar l U (f + g) ≤ sizeDelta σbar l U f + sizeDelta σbar l U g := by
  simp only [sizeDelta, ← mul_add]
  exact mul_le_mul' le_rfl (regHolderHalfSeminorm_add_le U f g)

/-- The Hölder forcing size is absolutely homogeneous. -/
theorem sizeDelta_smul (σbar : ℤ → ℝ) (l : ℤ) (U : Set (Vec d)) (c : ℝ) (g : Vec d → Vec d) :
    sizeDelta σbar l U (c • g) = ENNReal.ofReal |c| * sizeDelta σbar l U g := by
  rw [sizeDelta, sizeDelta, regHolderHalfSeminorm_smul_eq, mul_left_comm]

/-- The joint normalized size is subadditive on square-integrable scalar fields. -/
theorem normalizedSize_add_le (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (U : Set (Vec d))
    [IsFiniteMeasure (volume.restrict U)] {u v : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hv : MemLp v 2 (volume.restrict U))
    (f g : Vec d → Vec d) :
    normalizedSize σbar Cδ l U (u + v) (f + g) ≤
      normalizedSize σbar Cδ l U u f + normalizedSize σbar Cδ l U v g := by
  have hav : volumeAverage U (u + v) = volumeAverage U u + volumeAverage U v := by
    unfold volumeAverage
    rw [show (u + v) = (fun x ↦ u x + v x) from rfl,
      integral_add (hu.integrable one_le_two) (hv.integrable one_le_two), mul_add]
  have h := normalizedL2On_add_le (hu.sub (memLp_const (volumeAverage U u)))
    (hv.sub (memLp_const (volumeAverage U v)))
  have hosc : cubeOscillation U l (u + v) ≤ cubeOscillation U l u + cubeOscillation U l v := by
    simp only [cubeOscillation, hav, Pi.add_apply, add_sub_add_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hosc0 (w : Vec d → ℝ) : 0 ≤ cubeOscillation U l w :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  unfold normalizedSize
  rw [add_add_add_comm, ← ENNReal.ofReal_add (hosc0 _) (hosc0 _), ← mul_add]
  exact add_le_add (ENNReal.ofReal_le_ofReal hosc)
    (mul_le_mul' le_rfl (sizeDelta_add_le σbar l U f g))

/-- The joint normalized size is absolutely homogeneous. -/
theorem normalizedSize_smul_abs (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (U : Set (Vec d)) (c : ℝ)
    (u : Vec d → ℝ) (g : Vec d → Vec d) :
    normalizedSize σbar Cδ l U (c • u) (c • g) =
      ENNReal.ofReal |c| * normalizedSize σbar Cδ l U u g := by
  have hav : volumeAverage U (c • u) = c * volumeAverage U u := by
    simp only [volumeAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  have hosc : cubeOscillation U l (c • u) = |c| * cubeOscillation U l u := by
    simp only [cubeOscillation, hav, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      normalizedL2On_const_mul, mul_left_comm]
  rw [normalizedSize, normalizedSize, hosc, ENNReal.ofReal_mul (abs_nonneg c),
    sizeDelta_smul, mul_add, mul_left_comm (ENNReal.ofReal Cδ)]

/-- Scale decay from the diffusivity comparison in e.pre.ratio. -/
theorem sizeDelta_le_of_diffusivityRatio {σbar : ℤ → ℝ} (hσ : ∀ k, 0 < σbar k)
    {l' l : ℤ} {γ : ℝ} {Q W : Set (Vec d)} (hQW : Q ⊆ W)
    (hratio : σbar l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * σbar l') (g : Vec d → Vec d) :
    sizeDelta σbar l' Q g ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-((1 / 2 - γ) * ((l : ℝ) - l')))) *
        sizeDelta σbar l W g := by
  refine (sizeDelta_le_of_subset hσ hQW g).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have h := (div_le_iff₀ (hσ l')).2 hratio
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 2
  ring

end AnomalousScaling.Prelim
