module

public import AZCondensed.Prelim.Cubes.Affine
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # Explicit least-squares affine fit on a cube -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem fit_formula (z : Vec d) (i : ℤ)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube z i))) :
    let p := affineMinimizerPair (cube z i) F
    affineEval p.1 p.2 z = volumeAverage (cube z i) F ∧
      ∀ l, p.2 l = 12 * (3 : ℝ) ^ (-2 * i) *
        volumeAverage (cube z i) (fun x ↦ (x l - z l) * F x) := by
  classical
  intro p
  let U := cube z i
  let s : ℝ := (3 : ℝ) ^ i
  let a : Vec d := fun j ↦ z j - s / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hU : U = axisCube a s := cube_eq_axisCube z i
  have hc : axisCubeCenter a s = z := by
    funext j
    simp only [axisCubeCenter_apply, a]
    ring
  have hv : (volume U).toReal = s ^ d := volume_cube_toReal z i
  have hpos : 0 < (volume U).toReal := hv ▸ pow_pos hs _
  have hm : MeasurableSet U := hU ▸ measurableSet_axisCube a s
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2
    (hU ▸ volume_axisCube_ne_top a s)
  have haff (c : ℝ) (g : Vec d) : MemLp (affineEval c g) 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich hs hm (le_of_eq hU) c g
  have hcoord_eval (l : Fin d) (x : Vec d) :
      affineEval (-z l) (Pi.single l 1) x = x l - z l := by
    simp [affineEval, vecDot, Pi.single_apply, Finset.sum_ite_eq']
    ring
  have hcoord (l : Fin d) : MemLp (fun x ↦ x l - z l) 2 (volume.restrict U) := by
    rw [← funext (hcoord_eval l)]
    exact haff (-z l) (Pi.single l 1)
  have hmean := volumeAverage_residual_mul_affine_eq_zero z i F hF 1 0
  have hconst (x : Vec d) : affineEval 1 0 x = 1 := by simp [affineEval, vecDot]
  change volumeAverage U (fun x ↦ (F x - affineEval p.1 p.2 x) * affineEval 1 0 x) = 0 at hmean
  simp only [hconst, mul_one, volumeAverage] at hmean
  rw [integral_sub (hF.integrable one_le_two) ((haff p.1 p.2).integrable one_le_two),
    mul_sub, sub_eq_zero] at hmean
  change volumeAverage U F = volumeAverage U (affineEval p.1 p.2) at hmean
  constructor
  · rw [hmean, hU, volumeAverage_axisCube_affineEval a hs, hc]
  · intro l
    have horth := volumeAverage_residual_mul_affine_eq_zero z i F hF (-z l) (Pi.single l 1)
    change volumeAverage U (fun x ↦ (F x - affineEval p.1 p.2 x) *
      affineEval (-z l) (Pi.single l 1) x) = 0 at horth
    simp only [hcoord_eval, sub_mul, volumeAverage] at horth
    have h1 : Integrable (fun x ↦ F x * (x l - z l)) (volume.restrict U) :=
      hF.integrable_mul (hcoord l)
    have h2 : Integrable (fun x ↦ affineEval p.1 p.2 x * (x l - z l)) (volume.restrict U) :=
      (haff p.1 p.2).integrable_mul (hcoord l)
    rw [integral_sub h1 h2] at horth
    have horth' := sub_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left (inv_ne_zero hpos.ne'))
    have hmoment (j : Fin d) : ∫ x in U, (x j - z j) * (x l - z l) =
        if j = l then s ^ d * (s ^ 2 / 12) else 0 := by
      rw [hU, ← hc]
      exact setIntegral_axisCube_centered_mul a hs j l
    have hfirst : ∫ x in U, (x l - z l) = 0 := by
      rw [hU, ← hc]
      exact setIntegral_axisCube_centered a hs l
    have hexp (x : Vec d) : affineEval p.1 p.2 x * (x l - z l) =
        affineEval p.1 p.2 z * (x l - z l) +
          ∑ j, p.2 j * ((x j - z j) * (x l - z l)) := by
      rw [affineEval_eq_center_add p.1 p.2 z x, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint (j : Fin d) : Integrable (fun x ↦ p.2 j * ((x j - z j) * (x l - z l)))
        (volume.restrict U) := ((hcoord j).integrable_mul (hcoord l)).const_mul _
    have hprod : ∫ x in U, affineEval p.1 p.2 x * (x l - z l) =
        p.2 l * (s ^ d * (s ^ 2 / 12)) := by
      simp only [hexp]
      rw [integral_add (((hcoord l).integrable one_le_two).const_mul _) (integrable_finsetSum _ fun j _ ↦ hint j),
        integral_const_mul, hfirst, mul_zero, zero_add, integral_finsetSum _ fun j _ ↦ hint j]
      simp_rw [integral_const_mul, hmoment, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ l)]
    have hswap : (fun x ↦ (x l - z l) * F x) = fun x ↦ F x * (x l - z l) :=
      funext fun _ ↦ mul_comm _ _
    change p.2 l = 12 * (3 : ℝ) ^ (-2 * i) * volumeAverage U _
    rw [hswap, volumeAverage, horth', hprod, hv]
    have hp : (3 : ℝ) ^ (-2 * i) = (s ^ 2)⁻¹ := by
      rw [show -2 * i = -(i * 2) by ring, zpow_neg, zpow_mul, zpow_ofNat]
    rw [hp]
    field_simp

private theorem fit_unique (z : Vec d) (i : ℤ)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube z i))) :
    ∃! p : ℝ × Vec d, IsAffineMinimizer (cube z i) F p.1 p.2 := by
  let U := cube z i
  let s : ℝ := (3 : ℝ) ^ i
  let a : Vec d := fun j ↦ z j - s / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hU : U = axisCube a s := cube_eq_axisCube z i
  have hm : MeasurableSet U := hU ▸ measurableSet_axisCube a s
  have hv : 0 < (volume U).toReal := hU ▸ volume_axisCube_toReal_pos a hs
  obtain ⟨c, g, hcg⟩ := exists_isAffineMinimizer_of_axisCubeSandwich hs hs hm
    (le_of_eq hU.symm) (le_of_eq hU) F hF
  let p := affineMinimizerPair U F
  have hp : IsAffineMinimizer U F p.1 p.2 := isAffineMinimizer_affineMinimizerPair ⟨(c,g), hcg⟩
  refine ⟨p, hp, ?_⟩
  intro q hq
  have haff (c' : ℝ) (g' : Vec d) : MemLp (affineEval c' g') 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich hs hm (le_of_eq hU) c' g'
  let r : Vec d → ℝ := fun x ↦ F x - affineEval p.1 p.2 x
  let b : Vec d → ℝ := affineEval (p.1 - q.1) (p.2 - q.2)
  have hr : MemLp r 2 (volume.restrict U) := hF.sub (haff _ _)
  have hb : MemLp b 2 (volume.restrict U) := haff _ _
  have hor := volumeAverage_residual_mul_affine_eq_zero z i F hF (p.1 - q.1) (p.2 - q.2)
  change volumeAverage U (fun x ↦ r x * b x) = 0 at hor
  have hcross : ∫ x in U, r x * b x = 0 :=
    (mul_eq_zero.mp hor).resolve_left (inv_ne_zero hv.ne')
  have heq : affineDistOn U F q.1 q.2 = affineDistOn U F p.1 p.2 := hq.trans hp.symm
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [affineDistOn, affineDistOn, normalizedL2On_sq, normalizedL2On_sq,
    volumeAverage, volumeAverage] at hsq
  have hI := (mul_right_inj' (inv_ne_zero hv.ne')).mp hsq
  have hexp : (fun x ↦ (F x - affineEval q.1 q.2 x)^2) =
      fun x ↦ r x ^ 2 + 2 * (r x * b x) + b x ^ 2 := by
    funext x
    dsimp [r, b]
    rw [← affineEval_sub]
    ring
  have hcrossInt : Integrable (fun x ↦ 2 * (r x * b x)) (volume.restrict U) :=
    (hr.integrable_mul hb).const_mul 2
  have hadd : Integrable (fun x ↦ r x ^ 2 + 2 * (r x * b x)) (volume.restrict U) :=
    hr.integrable_sq.add hcrossInt
  rw [hexp, integral_add hadd hb.integrable_sq,
    integral_add hr.integrable_sq hcrossInt,
    integral_const_mul, hcross, mul_zero, add_zero] at hI
  have hbzero : ∫ x in U, b x ^ 2 = 0 := by
    change (∫ x in U, r x ^ 2) + (∫ x in U, b x ^ 2) = ∫ x in U, r x ^ 2 at hI
    linarith only [hI]
  have hzero : normalizedL2On U b = 0 := by
    rw [normalizedL2On, volumeAverage, hbzero, mul_zero, Real.sqrt_zero]
  have hlb := normalizedL2On_affineEval_ge_norm_of_sandwich hs hs
    (le_of_eq hU.symm) (le_of_eq hU) (p.1 - q.1) (p.2 - q.2)
  change lbConst d a s s * ‖(p.1 - q.1, p.2 - q.2)‖ ≤ normalizedL2On U b at hlb
  rw [hzero] at hlb
  have hn : ‖(p.1 - q.1, p.2 - q.2)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlb (lbConst_pos hs hs)) (norm_nonneg _)
  have hh := norm_eq_zero.mp hn
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hh)).symm
    (sub_eq_zero.mp (congrArg Prod.snd hh)).symm

/-- Lemma 3.7 (affine fit). The least-squares affine fit has the stated centre value and slope, is
unique, and is linear on the square-integrable functions. -/
theorem affineMinimizerPair_cube_formula (z : Vec d) (i : ℤ)
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube z i))) :
    let U := cube z i
    let p := affineMinimizerPair U F
    (affineEval p.1 p.2 z = volumeAverage U F) ∧
    (∀ l, p.2 l = 12 * (3 : ℝ) ^ (-2 * i) *
        volumeAverage U (fun x ↦ (x l - z l) * F x)) ∧
    (∃! q : ℝ × Vec d, IsAffineMinimizer U F q.1 q.2) ∧
    (∀ (a : ℝ) (G : Vec d → ℝ), MemLp G 2 (volume.restrict U) →
      affineMinimizerPair U (fun x ↦ a * F x + G x) = a • p + affineMinimizerPair U G) := by
  intro U p
  obtain ⟨hmean, hslope⟩ := fit_formula z i F hF
  refine ⟨hmean, hslope, fit_unique z i F hF, ?_⟩
  intro a G hG
  let q := affineMinimizerPair U G
  let r := affineMinimizerPair U (fun x ↦ a * F x + G x)
  have hA : MemLp (fun x ↦ a * F x + G x) 2 (volume.restrict U) :=
    (hF.const_smul a).add hG
  obtain ⟨hmG, hsG⟩ := fit_formula z i G hG
  obtain ⟨hmA, hsA⟩ := fit_formula z i _ hA
  have hU : U = axisCube (fun j ↦ z j - (3 : ℝ) ^ i / 2) ((3 : ℝ) ^ i) := cube_eq_axisCube z i
  have hs : 0 < (3 : ℝ) ^ i := by positivity
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (hU ▸ volume_axisCube_ne_top _ _)
  have hcoord (l : Fin d) : MemLp (fun x ↦ x l - z l) 2 (volume.restrict U) := by
    have hh := memLp_affineEval_of_sandwich hs (hU ▸ measurableSet_axisCube _ _)
      (le_of_eq hU) (-z l) (Pi.single l 1)
    have he : affineEval (-z l) (Pi.single l 1) = fun x ↦ x l - z l := by
      funext x
      simp [affineEval, vecDot, Pi.single_apply, Finset.sum_ite_eq']
      ring
    rwa [he] at hh
  have hgrad : r.2 = a • p.2 + q.2 := by
    funext l
    change r.2 l = a * p.2 l + q.2 l
    have hAl := hsA l
    change r.2 l = _ at hAl
    rw [hAl, hslope l, hsG l]
    have he : (fun x ↦ (x l - z l) * (a * F x + G x)) =
        fun x ↦ a * ((x l - z l) * F x) + (x l - z l) * G x := by
      funext x
      ring
    have h1 : Integrable (fun x ↦ (x l - z l) * F x) (volume.restrict U) := (hcoord l).integrable_mul hF
    have h2 : Integrable (fun x ↦ (x l - z l) * G x) (volume.restrict U) := (hcoord l).integrable_mul hG
    rw [he, volumeAverage, volumeAverage, volumeAverage,
      integral_add (h1.const_mul a) h2, integral_const_mul]
    ring
  have havg : volumeAverage U (fun x ↦ a * F x + G x) =
      a * volumeAverage U F + volumeAverage U G := by
    rw [volumeAverage, volumeAverage, volumeAverage,
      integral_add ((hF.integrable one_le_two).const_mul a) (hG.integrable one_le_two),
      integral_const_mul]
    ring
  change affineEval r.1 r.2 z = _ at hmA
  change affineEval q.1 q.2 z = _ at hmG
  change affineEval p.1 p.2 z = _ at hmean
  rw [havg, ← hmean, ← hmG, hgrad] at hmA
  simp only [affineEval, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hmA
  exact Prod.ext (by change r.1 = a * p.1 + q.1; linarith only [hmA]) hgrad

end AZCondensed.Prelim
