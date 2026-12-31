module

public import AZCondensed.Maximal.FunctionA.LocalFactor
public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.ladderScale
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Maximal.FunctionA.PairScaling
import AZCondensed.Maximal.FunctionA.PairRepresentative
import AZCondensed.Maximal.FunctionA.LocalLaw
import AZCondensed.Maximal.FunctionA.Translation
import AZCondensed.Misc2.LadderArithmetic
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Model.Solution.InteriorRepresentative
import Algsuperdiff.Section3.Cutoff.Summability
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Algsuperdiff.Section5.Support.SolutionScaling
import Homogenization.Sobolev.H1.Algebra.H1Function
import Mathlib.Analysis.MeanInequalities

/-! # Factoring the observation of a normalized solution on a child cube -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section5.Support (isDivFormWeakSolutionOn_congr_ae)
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (volumeAverageVec_congr_ae)
open DivergenceFormProcess.Decay
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem child_grid_minkowski (n i : ℤ) (hi : n + 2 ≤ i)
    (y : Vec d) {p : ℝ} (hp : 1 ≤ p) {K : ℝ} (hK : 0 ≤ K) (f g w : Vec d → ℝ)
    (h : ∀ b ∈ cellIndex d n (i - 2), let x := y + triadicLatticePoint n b
      f x = g x + K * w x) :
    let T (f : Vec d → ℝ) := (ENNReal.ofReal (latticeAverage y n (i - 2) (fun x ↦ |f x| ^ p))) ^ (1 / p)
    T f ≤ T g + ENNReal.ofReal K * T w := by
  intro T
  classical
  let s := cellIndex d n (i - 2)
  have hc : s.ncard ≠ 0 := by
    change (cellIndex d n (i - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex (by omega : n ≤ i - 2)]
    positivity
  let S := (Set.finite_of_ncard_ne_zero hc).toFinset
  have hS : (↑S : Set (Fin d → ℤ)) = s := (Set.finite_of_ncard_ne_zero hc).coe_toFinset
  let x (b : Fin d → ℤ) := y + triadicLatticePoint n b
  let E (v : Vec d → ℝ) := ∑ b ∈ S, |v (x b)| ^ p
  let m := (s.ncard : ℝ)
  have hr : 0 ≤ 1 / p := by positivity
  have hE (v : Vec d → ℝ) : 0 ≤ E v :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hT (v : Vec d → ℝ) : T v = ENNReal.ofReal ((E v) ^ (1 / p) / m ^ (1 / p)) := by
    unfold T latticeAverage
    change (ENNReal.ofReal ((∑ᶠ b ∈ s, |v (x b)| ^ p) / m)) ^ (1 / p) = _
    rw [← hS, finsum_mem_coe_finset]
    change ENNReal.ofReal (E v / m) ^ (1 / p) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr, Real.div_rpow (hE v) (by positivity)]
  have hscale : E (fun q ↦ K * w q) = K ^ p * E w := by
    simp only [E, abs_mul, abs_of_nonneg hK, Real.mul_rpow hK (abs_nonneg _), Finset.mul_sum]
  have hsum := Real.Lp_add_le S (fun b ↦ g (x b)) (fun b ↦ K * w (x b)) hp
  have hsum' : E f ^ (1 / p) ≤ E g ^ (1 / p) + (E (fun q ↦ K * w q)) ^ (1 / p) := by
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b ∈ s := by rw [← hS]; exact hb
    rw [h b hb']
  rw [hscale, Real.mul_rpow (by positivity) (hE w), one_div,
    Real.rpow_rpow_inv hK (by linarith : p ≠ 0), ← one_div] at hsum'
  rw [hT f, hT g, hT w, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hsum' (by positivity)

private theorem child_observation_split {n : ℤ} (e' : Vec d) (obs : Observation d n)
    (x : Vec d) (K : ℝ) (u v w : Vec d → ℝ) (du dv dw : Vec d → Vec d)
    (hdv : Integrable dv (volume.restrict (cube x n))) (hdw : Integrable dw (volume.restrict (cube x n)))
    (hgrad : du =ᵐ[volume.restrict (cube x n)] fun x ↦ dv x + K • dw x)
    (hvalue : ∀ rv, obs = some rv → let xυ := x + (3 : ℝ) ^ n • rv.val.2
      u xυ = v xυ + K * w xυ ∧ u (xυ + rv.val.1 • e') =
        v (xυ + rv.val.1 • e') + K * w (xυ + rv.val.1 • e')) :
    observationValue n e' obs x u du = observationValue n e' obs x v dv +
      K * observationValue n e' obs x w dw := by
  cases obs with
  | none =>
      simp only [observationValue]
      rw [volumeAverageVec_congr_ae hgrad]
      have hA : volumeAverageVec (cube x n) (fun q ↦ dv q + K • dw q) =
          volumeAverageVec (cube x n) dv + K • volumeAverageVec (cube x n) dw := by
        funext l
        simp only [volumeAverageVec, volumeAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) l
        have hv : Integrable (fun x ↦ dv x l) (volume.restrict (cube x n)) := π.integrable_comp hdv
        have hw : Integrable (fun x ↦ dw x l) (volume.restrict (cube x n)) := π.integrable_comp hdw
        rw [integral_add hv (hw.const_mul K), integral_const_mul]
        ring
      rw [hA, vecDot_add_right, vecDot_smul_right]
  | some rv =>
      obtain ⟨hl, hr⟩ := hvalue rv rfl
      simp only [observationValue, hl, hr]
      ring

/-- Equation (6.23). The observation on the child is bounded by the common restriction witness times
the local child factor. -/
theorem child_observation_le_factor_of_inputs
    (restriction_weak_equations :
      let restrictionForcing (M : ABKModel d) (i j : ℤ) (V : Set (Vec d))
          (ω : ℤ → ShellField d) (u : Vec d → ℝ) (g : Vec d → Vec d) : Vec d → Vec d :=
        fun x ↦ g x + (u x - volumeAverage V u) •
          skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
      ∀ (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
    (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
    (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
    (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
    (v : H1Function (cube z i))
    (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
    let V := cube z i
    let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
    MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
    MemVectorL2 V (restrictionForcing M i j V ω u.toFun g) ∧
    ∀ φ : H10Function V,
      let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
        (u.grad x - v.grad x)) (φ.toH1Function.grad x)
      L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
      L = -(∫ x in V, vecDot (restrictionForcing M i j V ω u.toFun g x)
          (φ.toH1Function.grad x)))
    (affine_observation_average_bounds :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
        IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n j : ℤ), n + 2 ≤ j → ∀ (p : ℝ), 2 ≤ p →
        p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
        (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
        let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
        let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
          (fun x ↦ |observationValue n e' obs x
            (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
            (harmonicCubeGrad M y j ω ζ)| ^ p)
        let η := fun x ↦ observationVector M n e' obs y j x ω
        T ξ ^ (1 / p) =
          (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
        T ξ ^ (1 / p) ≤ vecNorm ξ *
          (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
          vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p)) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (M : ABKModel d) (cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (a b : ℕ), a < b → ∀ (z : Fin d → ℤ),
      let h := blockLength γ
      let g := ladderScale g₀ h
      let i := g a
      let j := g b
      z ∈ cellIndex d (i - 2) (j - 2) →
      let y := triadicLatticePoint (i - 2) z
      let W := cube (0 : Vec d) j
      let V := cube y i
      ∀ D : (ℤ → ShellField d) → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω ∧
        ∀ (u : H1Function W) (f : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u f →
          let ξ := affineSlope y i u.toFun
          let v := harmonicCubeFun M y i ω ξ
          let f' := fun x ↦ f x + (u x - volumeAverage V u.toFun) •
            skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
          vecNorm ξ ≤ D ω ∧
          ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V f' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (8 * p * γ)) * D ω)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (f : VectorL2 W),
        IsNormalizedPair M j W (coeffField M.nu j ω) u f →
        (ENNReal.ofReal (latticeAverage y n (i - 2) (fun x ↦
          |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p))) ^ (1 / p) ≤
          ENNReal.ofReal (D ω) * childObservationFactor M n e' obs p h i z ω := by
  obtain ⟨_, δ, _, hδ, hscale⟩ := exists_child_scale_coefficient_bound
  refine ⟨min δ (1 / 4), by positivity, min_le_right _ _, ?_⟩
  intro γ hγ hsmall M cstar hM hR n p hp hpr e' he' obs g₀ hg₀ _ a b hab z h g i j hz y W V D hD
  have hγ' : γ < 1 := lt_of_le_of_lt (hsmall.trans (min_le_right _ _)) (by norm_num)
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ').ne))
  have hji : h ≤ j - i := by
    have hh' : (1 : ℤ) ≤ (b : ℤ) - a := by omega
    have hm := mul_le_mul_of_nonneg_right hh' hh.le
    change h ≤ g₀ + b * h - (g₀ + a * h)
    rw [one_mul, sub_mul] at hm
    omega
  have hij : i ≤ j := by omega
  have hi : n + 2 ≤ i := hg₀.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hh.le))
  have hy : y ∈ cube (0 : Vec d) (j - 2) := by rw [cube, zero_vadd]; exact hz
  have hV : V ⊆ W := (Prelim.cube_subset_cube_iff hij y 0).2 (by
    rw [sub_zero]
    have hmargin := Prelim.latticePoint_margin (show i - 2 ≤ j - 2 by omega) hz
    have hpow (l : ℤ) : (3 : ℝ) ^ l = 9 * (3 : ℝ) ^ (l - 2) := by
      rw [show l = 2 + (l - 2) by omega, zpow_add₀ (by norm_num)]
      norm_num
    rw [hpow i, hpow j]
    have h3 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show i - 2 ≤ j - 2 by omega)
    linarith only [hmargin, h3])
  have hs := hscale γ p hγ (hsmall.trans (min_le_left _ _)) hp hpr g₀ a b hab
  have hcoef : (3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (8 * p * γ) ≤
      2 * (3 : ℝ) ^ (-(h : ℝ) / 4) := by
    have ht := hs.1.trans hs.2
    simpa only [g, i, j, ladderScale, Int.cast_sub] using ht
  filter_upwards [hD, Cutoff.ae_lowerTailGood M] with ω hDω hgood u f hu
  let ξ := affineSlope y i u.toFun
  obtain ⟨v, hv, hvg, hvweak⟩ := factor_affine_realization M y i ω ξ
  have hvzero : IsDivFormWeakSolutionOn (coeffField M.nu i ω) V v (0 : Vec d → Vec d) :=
    (isDivFormWeakSolutionOn_congr_ae (Lp.coeFn_zero _ _ _)).1 hvweak
  let F' := fun x ↦ f x + (u x - volumeAverage V u.toFun) •
    skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
  have heq := restriction_weak_equations M γ cstar hM hR 0 y j i hy hji ω u f hu.1 v hvzero
  have hLp : MemVectorL2 V F' := heq.2.1
  let f' := hLp.toLp F'
  let u' : H1Function V := u.restrict (Model.cube_isDomain y i).1 hV
  let w := u' - v
  have hwg : w.grad = fun x ↦ u.grad x - v.grad x := H1Function.sub_grad u' v
  have hwf : w.toFun = fun x ↦ u x - v x := H1Function.sub_toFun u' v
  have hw : IsDivFormWeakSolutionOn (coeffField M.nu i ω) V w f' := by
    intro φ
    rw [hwg]
    refine ((heq.2.2 φ).2).trans (congrArg (fun t : ℝ ↦ -t) (integral_congr_ae ?_))
    filter_upwards [hLp.coeFn_toLp] with x hx
    exact congrArg (fun G : Vec d ↦ vecDot G (φ.grad x)) hx.symm
  let K := 2 * (3 : ℝ) ^ (-(h : ℝ) / 4) * D ω
  have hK : 0 < K := by dsimp [K]; have := hDω.1; positivity
  have hD₀ : 0 ≤ D ω := zero_le_one.trans hDω.1
  obtain ⟨hξ, hbudget⟩ := hDω.2 u f hu
  have hwfun : w.toFun =ᵐ[volume.restrict V] (u.toFun - harmonicCubeFun M y i ω ξ) := by
    filter_upwards [hv] with x hx
    rw [hwf]
    change u x - v x = u x - harmonicCubeFun M y i ω ξ x
    rw [hx]
  have hbudget' : normalizedSize M i V w f' ≤ ENNReal.ofReal K := by
    have hAv : volumeAverage V w.toFun = volumeAverage V (u.toFun - harmonicCubeFun M y i ω ξ) := by
      unfold volumeAverage
      rw [integral_congr_ae hwfun]
    have hosc : oscillationScaled i V w.toFun =
        oscillationScaled i V (u.toFun - harmonicCubeFun M y i ω ξ) := by
      rw [oscillationScaled, oscillationScaled, hAv]
      congr 1
      apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      filter_upwards [hwfun] with x hx
      rw [hx]
    have hδeq : sizeDelta M i V f' = sizeDelta M i V F' := by
      unfold sizeDelta holderHalfSeminorm
      have hh := hLp.coeFn_toLp
      simp only [show ∀ v, (v =ᵐ[volume.restrict V] (↑f' : Vec d → Vec d)) ↔
        (v =ᵐ[volume.restrict V] F') from fun _ ↦ ⟨(·.trans hh), (·.trans hh.symm)⟩]
    rw [normalizedSize, hosc, hδeq]
    exact hbudget.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef hD₀))
  let w' := K⁻¹ • w
  have hw' := child_normalizedPair_inv_smul M i _ w f' hw hK hbudget'
  obtain ⟨hucont, huae⟩ := child_normalized_pair_representative M 0 j ⟨ω, hgood⟩ u f hu
  obtain ⟨hvcont, hvae⟩ := harmonicCubeFun_continuousRepresentative M y i ω ξ
  let U₀ := shrinkingAverageLimit u.toFun
  let V₀ := shrinkingAverageLimit (harmonicCubeFun M y i ω ξ)
  let W₀ := shrinkingAverageLimit w'.toFun
  have hW : Set.EqOn W₀ (fun x ↦ K⁻¹ * (U₀ x - V₀ x)) V := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 (Model.cube_isDomain y i).1 x hx
    have hball : euclideanBall x s ⊆ V := fun _ hz ↦ hsub (euclideanBall_subset_metricBall hs hz)
    refine shrinkingAverageLimit_eq_of_local hs
      (continuousOn_const.mul ((hucont.mono (hball.trans hV)).sub (hvcont.mono hball))) ?_
    apply ae_restrict_of_ae_restrict_of_subset hball
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hV huae, hvae, hwfun] with x hx hxe hwx
    change K⁻¹ * (U₀ x - V₀ x) = K⁻¹ * w x
    rw [show U₀ x = u x from hx, show V₀ x = harmonicCubeFun M y i ω ξ x from hxe, hwx]
    rfl
  let obsU (x : Vec d) := observationValue n e' obs x U₀ u.grad
  let obsV (x : Vec d) := observationValue n e' obs x V₀ (harmonicCubeGrad M y i ω ξ)
  let obsW (x : Vec d) := observationValue n e' obs x W₀ w'.grad
  have hsplit (q : Fin d → ℤ) (hq : q ∈ cellIndex d n (i - 2)) :
      let x := y + triadicLatticePoint n q
      obsU x = obsV x + K * obsW x := by
    intro x
    have hcell : cube x n ⊆ V := (Prelim.cube_subset_cube_iff (by omega) x y).2 (by
      have hmargin := Prelim.latticePoint_margin (show n ≤ i - 2 by omega) hq
      have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show i - 2 ≤ i by omega)
      rw [show x - y = triadicLatticePoint n q by simp [x]]
      linarith only [hmargin, hp])
    have : IsFiniteMeasure (volume.restrict (cube x n)) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain x n).2.1.measure_lt_top.ne
    have hvMem := v.grad_memVectorL2.mono_measure (Measure.restrict_mono hcell le_rfl)
    have hwMem := w'.grad_memVectorL2.mono_measure (Measure.restrict_mono hcell le_rfl)
    have hvg' := ae_restrict_of_ae_restrict_of_subset hcell hvg
    refine child_observation_split e' obs x K U₀ V₀ W₀ u.grad (harmonicCubeGrad M y i ω ξ)
      w'.grad (((hvMem.integrable one_le_two).congr hvg')) (hwMem.integrable one_le_two) ?_ ?_
    · filter_upwards [hvg'] with q hq
      simp only [w', H1Function.smul_grad, hwg, ← hq, smul_smul, mul_inv_cancel₀ hK.ne', one_smul]
      abel
    · intro rv _
      obtain ⟨h₁, h₂⟩ := child_grid_endpoints hi q hq he'
        ((zpow_pos (by norm_num) _).le.trans rv.2.1.le) rv.2.2.1 rv.2.2.2
      let q₀ := triadicLatticePoint n q + (3 : ℝ) ^ n • rv.val.2
      have hshift : V = translateSet y (cube (0 : Vec d) i) := by rw [maximal_cube_shift, zero_add]
      have hq₀ : x + (3 : ℝ) ^ n • rv.val.2 = q₀ + y := by dsimp [x, q₀]; abel
      have hq₁ : q₀ + y + rv.val.1 • e' = q₀ + rv.val.1 • e' + y := by abel
      have hp₁ : q₀ + y ∈ V := by
        rw [hshift, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
        exact h₁
      have hp₂ : (q₀ + rv.val.1 • e') + y ∈ V := by
        rw [hshift, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
        exact h₂
      dsimp only
      rw [hq₀, hq₁, hW hp₁, hW hp₂]
      simp only [mul_inv_cancel_left₀ hK.ne', add_sub_cancel]
      exact ⟨trivial, trivial⟩
  let T (f : Vec d → ℝ) := (ENNReal.ofReal (latticeAverage y n (i - 2) (fun x ↦ |f x| ^ p))) ^ (1 / p)
  let J := (ENNReal.ofReal (latticeAverage y n (i - 2)
    (fun x ↦ vecNorm (observationVector M n e' obs y i x ω) ^ p))) ^ (1 / p)
  let R := maximalAverage M n e' obs p i z ω
  have hJ₀ : 0 ≤ latticeAverage y n (i - 2)
      (fun x ↦ vecNorm (observationVector M n e' obs y i x ω) ^ p) := by
    unfold latticeAverage
    exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
      Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
  have hTV : T obsV ≤ ENNReal.ofReal (D ω) * J := by
    have h := (affine_observation_average_bounds M γ cstar hM hR n i hi p hp hpr e' he' obs z ω ξ).2.1
    change (latticeAverage y n (i - 2) (fun x ↦ |obsV x| ^ p)) ^ (1 / p) ≤
      vecNorm ξ * (latticeAverage y n (i - 2)
        (fun x ↦ vecNorm (observationVector M n e' obs y i x ω) ^ p)) ^ (1 / p) at h
    have hV₀ : 0 ≤ latticeAverage y n (i - 2) (fun x ↦ |obsV x| ^ p) := by
      unfold latticeAverage
      exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    have h' := ENNReal.ofReal_le_ofReal h
    rw [← ENNReal.ofReal_rpow_of_nonneg hV₀ (by positivity),
      ENNReal.ofReal_mul (vecNorm_nonneg ξ), ← ENNReal.ofReal_rpow_of_nonneg hJ₀ (by positivity)] at h'
    exact h'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hξ) le_rfl)
  have hTW : T obsW ≤ R := by
    unfold R maximalAverage
    exact le_iSup_of_le w' (le_iSup_of_le (K⁻¹ • f') (le_iSup_of_le hw' le_rfl))
  refine (child_grid_minkowski n i hi y (by linarith) hK.le obsU obsV obsW hsplit).trans ?_
  refine (add_le_add hTV (mul_le_mul' le_rfl hTW)).trans_eq ?_
  change ENNReal.ofReal (D ω) * J + ENNReal.ofReal K * R =
    ENNReal.ofReal (D ω) * (J + ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * R)
  have hK' : ENNReal.ofReal K =
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * ENNReal.ofReal (D ω) :=
    ENNReal.ofReal_mul (by positivity)
  rw [mul_add, hK']
  ac_rfl

end AZCondensed.Maximal
