module

public import AnomalousScaling.FirstOrder.Defs.Lattice
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.OneShellA.Affine
import all AnomalousScaling.FirstOrder.OneShellA.Add
import all AnomalousScaling.FirstOrder.OneShell12.CentredSolution
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Oscillations on the cover of the child

The local comparison in AZ 13:392–396 transfers the two affine defects
and the fractional oscillations from the covering cube to the forcing
cube.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Volume comparison for the difference of the parent and child solutions,
including the affine datum mismatch in the oscillation term. -/
theorem oneShell_band_cover_osc_le {d : ℕ} [NeZero d] {s : ℝ} (hs : 0 ≤ s)
    {x y : Vec d} {l l' : ℤ} {N : ℕ} (hsub : cube x l ⊆ cube y l') (hgap : l' ≤ l + N)
    {u v : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (cube y l')))
    (hv : MemLp v 2 (volume.restrict (cube y l'))) (ξ η : Vec d)
    {a b : ℝ}
    (hU : cubeOscillation (cube y l') l' (fun z ↦ u z - vecDot ξ z) ≤ a)
    (hV : cubeOscillation (cube y l') l' (fun z ↦ v z - vecDot η z) ≤ b) :
    cubeOscillation (cube x l) l (fun z ↦ u z - v z) ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * N) * (a + b) + d * vecNorm (η - ξ) ∧
    foOsc s x l (fun z ↦ u z - v z) ≤
      2 * ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * N)) *
        (foOsc s y l' u + foOsc s y l' v) := by
  let Q := cube x l
  let R := cube y l'
  let K : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * N)
  have hK : 0 ≤ K := Real.rpow_nonneg zero_le_three _
  let f (z : Vec d) := u z - vecDot ξ z
  let g (z : Vec d) := v z - vecDot η z
  let b₀ (z : Vec d) := vecDot (η - ξ) z
  have hmem {z : Vec d} {r : ℤ} (ζ : Vec d) :
      MemLp (fun p ↦ vecDot ζ p) 2 (volume.restrict (cube z r)) := by
    let hU := (compare_cube_domain z r).1.isSobolevRegularDomain
    have : IsFiniteMeasure (volumeMeasureOn (cube z r)) := hU.2.isFiniteMeasure_restrict_volume
    let F := H1Function.affineOnIsSobolevRegularDomain hU ζ
    have hF : F.toFun = fun p ↦ vecDot ζ p := funext
      (H1Function.affineOnIsSobolevRegularDomain_apply hU ζ)
    exact hF ▸ F.memL2
  have hfR : MemLp f 2 (volume.restrict R) := hu.sub (hmem ξ)
  have hgR : MemLp g 2 (volume.restrict R) := hv.sub (hmem η)
  have hm : volume.restrict Q ≤ volume.restrict R := Measure.restrict_mono hsub le_rfl
  have hsplit : (fun z ↦ u z - v z) = fun z ↦ (f z - g z) - b₀ z := by
    funext z
    simp only [f, g, b₀, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    abel
  constructor
  · rw [hsplit]
    have hdiff := osa_cubeOscillation_sub_le x l
      ((hfR.mono_measure hm).sub (hgR.mono_measure hm)) (hmem (η - ξ))
    have hf := (foGood_oscillation_le hsub hgap hfR).trans (mul_le_mul_of_nonneg_left hU hK)
    have hg := (foGood_oscillation_le hsub hgap hgR).trans (mul_le_mul_of_nonneg_left hV hK)
    refine hdiff.trans (add_le_add ?_ (oneShell_cubeOscillation_linear_le x (η - ξ) l))
    rw [mul_add]
    exact (osa_cubeOscillation_sub_le x l (hfR.mono_measure hm) (hgR.mono_measure hm)).trans
      (add_le_add hf hg)
  · have hneg : foOsc s y l' (fun z ↦ -v z) = foOsc s y l' v := by
      have hlinear : (fun z ↦ Pi.single (0 : Fin d) (-v z)) =
          (fun z ↦ -(Pi.single (0 : Fin d) (v z) : Vec d)) := by
        funext z
        rw [Pi.single_neg]
      have hM : cubeOscillation R l' (fun z ↦ -v z) = cubeOscillation R l' v := by
        have hmean : volumeAverage R (fun z ↦ -v z) = -(volumeAverage R v) := by
          unfold volumeAverage
          rw [integral_neg, mul_neg]
        unfold cubeOscillation normalizedL2On
        change (3 : ℝ) ^ (-l') * Real.sqrt (volumeAverage R
            (fun z ↦ (-v z - volumeAverage R (fun z ↦ -v z)) ^ 2)) = _
        rw [hmean]
        have hsq (z : Vec d) : (-v z - -volumeAverage R v) ^ 2 = (v z - volumeAverage R v) ^ 2 := by ring
        simp only [hsq]
      rw [foOsc, foOsc, hlinear, fracSeminorm_neg, hM]
    calc
      _ ≤ ENNReal.ofReal K * foOsc s y l' (fun z ↦ u z - v z) :=
        foGood_osc_le hs hsub hgap (hu.sub hv)
      _ ≤ ENNReal.ofReal K * (2 * (foOsc s y l' u + foOsc s y l' v)) := by
        apply mul_le_mul_right
        rw [← hneg]
        have H := osa_foOsc_add_le s y l' hu hv.neg
        change foOsc s y l' (fun z ↦ u z + -v z) ≤ 2 *
          (foOsc s y l' u + foOsc s y l' (fun z ↦ -v z)) at H
        simpa only [sub_eq_add_neg] using H
      _ = _ := by
        change ENNReal.ofReal K * (2 * _) = 2 * ENNReal.ofReal K * _
        ac_rfl

end AnomalousScaling.FirstOrder
