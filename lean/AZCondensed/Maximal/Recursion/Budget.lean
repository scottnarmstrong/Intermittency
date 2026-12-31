module

public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.normalizedSize
import AZCondensed.Prelim.AffineFit.Formula
import AZCondensed.Prelim.Cubes.Affine
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddClassCornerMoments

/-! # Splitting the remainder budget after subtracting the affine solution -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem restriction_sizeDelta_add_le (M : ABKModel d) (i : ℤ)
    (Q : Set (Vec d)) (f g : Vec d → Vec d) :
    sizeDelta M i Q (f + g) ≤ sizeDelta M i Q f + sizeDelta M i Q g := by
  rw [sizeDelta, sizeDelta, sizeDelta, ← mul_add]
  apply (fun h ↦ mul_le_mul_right h _)
  let N := fun u : Vec d → Vec d ↦ ⨆ x ∈ Q, ⨆ y ∈ Q, ⨆ _ : x ≠ y,
    ENNReal.ofReal (vecNorm (u x - u y) / vecNorm (x - y) ^ (1 / 2 : ℝ))
  change (⨅ u, ⨅ _ : u =ᵐ[volume.restrict Q] f + g, N u) ≤
    (⨅ u, ⨅ _ : u =ᵐ[volume.restrict Q] f, N u) +
    (⨅ v, ⨅ _ : v =ᵐ[volume.restrict Q] g, N v)
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro u hu v hv
  have hsum : u + v =ᵐ[volume.restrict Q] f + g := by
    simpa only [add_comm] using hu.add hv
  have hh : (⨅ _ : u + v =ᵐ[volume.restrict Q] f + g, N (u + v)) ≤ N (u + v) :=
    iInf_le (fun _ : u + v =ᵐ[volume.restrict Q] f + g ↦ N (u + v)) hsum
  refine ((iInf_le _ (u + v)).trans hh).trans ?_
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun hxy ↦ ?_
  have hdiv : 0 ≤ vecNorm (x - y) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (vecNorm_nonneg _) _
  have hle (w : Vec d → Vec d) :
      ENNReal.ofReal (vecNorm (w x - w y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) ≤ N w :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  simp only [Pi.add_apply, add_sub_add_comm]
  have ht : vecNorm ((u x - u y) + (v x - v y)) ≤ vecNorm (u x - u y) + vecNorm (v x - v y) :=
    norm_add_le (WithLp.toLp 2 (u x - u y)) (WithLp.toLp 2 (v x - v y))
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ht hdiv)).trans ?_
  rw [add_div, ENNReal.ofReal_add (div_nonneg (vecNorm_nonneg _) hdiv)
    (div_nonneg (vecNorm_nonneg _) hdiv), add_comm]
  exact add_le_add (hle v) (hle u)

private theorem restriction_oscillation_sub_le {z : Vec d} {i : ℤ} {u v : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (cube z i))) (hv : MemLp v 2 (volume.restrict (cube z i))) :
    oscillationScaled i (cube z i) (u - v) ≤ affineExcessScaled i (cube z i) u +
      oscillationScaled i (cube z i) (fun x ↦ v x - vecDot (affineSlope z i u) x) := by
  let Q := cube z i
  let P := affineMinimizerPair Q u
  let ℓ := affineEval P.1 P.2
  have hfit : affineSlope z i u = P.2 := by
    funext l
    rw [(Prelim.affineMinimizerPair_cube_formula z i u hu).2.1 l]
    change 12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in Q, u x * (x l - z l)) =
      12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in Q, (x l - z l) * u x)
    simp only [mul_comm (u _) (_ - _)]
  obtain ⟨ho, hb, hn⟩ := Model.cube_isDomain z i
  have hvol : (volume Q).toReal ≠ 0 :=
    (ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hb.measure_lt_top.ne).ne' 
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hL : MemLp ℓ 2 (volume.restrict Q) :=
    memLp_affineEval_of_sandwich (by positivity) ho.measurableSet
      (Prelim.cube_eq_axisCube z i).le _ _
  let f := u - ℓ
  let g := v - ℓ
  have hf : MemLp f 2 (volume.restrict Q) := hu.sub hL
  have hg : MemLp g 2 (volume.restrict Q) := hv.sub hL
  have hfInt := hf.integrable (by norm_num)
  have hgInt := hg.integrable (by norm_num)
  have hmean : volumeAverage Q f = 0 := by
    change volumeAverage Q (fun x ↦ u x - affineEval P.1 P.2 x) = 0
    simpa only [P, Q, affineEval, vecDot_zero_left, add_zero, mul_one] using
      Prelim.volumeAverage_residual_mul_affine_eq_zero z i u hu 1 0
  have hE : affineExcessRaw Q u = normalizedL2On Q f :=
    (isAffineMinimizer_affineMinimizerPair
      (Prelim.affineMinimizerPair_cube_formula z i u hu).2.2.1.exists).symm
  have hd : (u - v) = f - g := by dsimp [f, g]; abel
  have hcenter : (fun x ↦ (u - v) x - volumeAverage Q (u - v)) =
      fun x ↦ f x - (g x - volumeAverage Q g) := by
    rw [hd, volumeAverage_sub hfInt hgInt, hmean]
    funext x
    simp only [Pi.sub_apply, zero_sub]
    ring
  have hgc : (fun x ↦ g x - volumeAverage Q g) =
      fun x ↦ (v x - vecDot (affineSlope z i u) x) -
        volumeAverage Q (fun x ↦ v x - vecDot (affineSlope z i u) x) := by
    let s := fun x ↦ v x - vecDot P.2 x
    have hg' : g = fun x ↦ s x - P.1 := by
      funext x
      dsimp [g, ℓ, s, affineEval]
      ring
    have hs : Integrable s (volume.restrict Q) := by
      convert hgInt.add (integrable_const P.1) using 1
      funext x
      rw [Pi.add_apply, hg', sub_add_cancel]
    simp only [hfit]
    change (fun x ↦ g x - volumeAverage Q g) = fun x ↦ s x - volumeAverage Q s
    have hav : volumeAverage Q g = volumeAverage Q s - P.1 := by
      rw [show g = s - (fun _ ↦ P.1) from hg', volumeAverage_sub hs (integrable_const _),
        volumeAverage_const hvol]
    rw [hav, hg']
    funext x
    ring
  let w := fun x ↦ v x - vecDot (affineSlope z i u) x
  change (3 : ℝ) ^ (-i) * normalizedL2On Q (fun x ↦ (u - v) x - volumeAverage Q (u - v)) ≤
    (3 : ℝ) ^ (-i) * affineExcessRaw Q u +
      (3 : ℝ) ^ (-i) * normalizedL2On Q (fun x ↦ w x - volumeAverage Q w)
  rw [hcenter, hE, show (fun x ↦ w x - volumeAverage Q w) = _ from hgc.symm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hgcenter : MemLp (fun x ↦ g x - volumeAverage Q g) 2 (volume.restrict Q) :=
    hg.sub (memLp_const _)
  exact Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_sub_le hf hgcenter

/-- The budget splits into the affine excess, the defect of the affine
solution, the parent forcing restricted to the child, and the change in
forcing. This is the first inequality in the proof of Lemma 6.2. -/
theorem restriction_budget_split (M : ABKModel d) (z : Vec d) (i : ℤ)
    (u v : Vec d → ℝ) (g g' : Vec d → Vec d)
    (hu : MemLp u 2 (volume.restrict (cube z i))) (hv : MemLp v 2 (volume.restrict (cube z i))) :
    let Q := cube z i
    ENNReal.ofReal (oscillationScaled i Q (u - v)) + sizeDelta M i Q g' ≤
      ENNReal.ofReal (affineExcessScaled i Q u) +
        ENNReal.ofReal (oscillationScaled i Q (fun x ↦ v x - vecDot (affineSlope z i u) x)) +
        sizeDelta M i Q g + sizeDelta M i Q (g' - g) := by
  intro Q
  have hosc : ENNReal.ofReal (oscillationScaled i Q (u - v)) ≤
      ENNReal.ofReal (affineExcessScaled i Q u) +
        ENNReal.ofReal (oscillationScaled i Q (fun x ↦ v x - vecDot (affineSlope z i u) x)) := by
    have hE : 0 ≤ affineExcessScaled i Q u := by
      unfold affineExcessScaled
      exact mul_nonneg (by positivity) (affineExcessRaw_nonneg ..)
    rw [← ENNReal.ofReal_add hE (oscillationScaled_nonneg ..)]
    exact ENNReal.ofReal_le_ofReal (restriction_oscillation_sub_le hu hv)
  have hδ := restriction_sizeDelta_add_le M i Q g (g' - g)
  rw [show g + (g' - g) = g' by abel] at hδ
  exact (add_le_add hosc hδ).trans_eq (by ac_rfl)


end AZCondensed.Maximal
