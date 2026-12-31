module

public import MatrixChaos.Energy.Zero.GaussianTail
public import MatrixChaos.Energy.Zero.Rare
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Energy.Pair.Stretch
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Frozen.indep_log_norm_leftBrownian
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Separable.Restart.Process
import Mathlib.Probability.Independence.Integration

/-! The restart stretch has a strict loss of mean after the large-maximum event is removed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem energyZero_cutoff_le (hd : 2 ≤ d) {a : ℝ} (ha : 2 * (d : ℝ) ≤ a)
    {n : ℕ} (hn : 1 ≤ n) :
    (d : ℝ) * n + Real.sqrt (Real.sqrt n) ≤ a * n / 2 + Real.sqrt (a * n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 1 ≤ a := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnR
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
    linarith
  · have hsn : Real.sqrt (n : ℝ) ≤ n := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), hs]
    exact Real.sqrt_le_sqrt (hsn.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg n)))

/-- At each spatial point, the conditional truncated energy across a fresh band loses at
least the fixed standard Gaussian tail mass. A nonnegative past-measurable weight may be
inserted in the inequality. -/
theorem lintegral_energy_restart_truncated (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (ha : 2 * (d : ℝ) ≤ energyExponent d σS2 β)
    (hE : IsJointVersion hX β E) (s : ℝ≥0) (n : ℕ) (hn : 1 ≤ n)
    (hA : IsJointVersion (Separable.isSepNoise_restart hX s hk.1) β A)
    {D : Set (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d))
    (hx : Real.exp (s : ℝ) • x ∈ D) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {W : Ω → ℝ≥0∞}
    (hW : Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s] W) :
    let G := energyLargeEvent A σS2 σΩ2 β n D (Real.sqrt (Real.sqrt n))
    (∫⁻ ω, Gᶜ.indicator (fun ω => W ω * ENNReal.ofReal
      (e ⬝ᵥ (energyDensity σS2 σΩ2 β E (s + n) ω x *ᵥ e))) ω ∂P) ≤
      (∫⁻ ω, W ω * ENNReal.ofReal
        (e ⬝ᵥ (energyDensity σS2 σΩ2 β E s ω x *ᵥ e)) ∂P) *
        (1 - gaussianReal 0 1 (Ioi 1)) := by
  intro G
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let hR := Separable.isSepNoise_restart hX s hk.1
  let y := Real.exp (s : ℝ) • x
  let T := sepChaos hR β n y
  let Y := fun ω => E s ω x *ᵥ e
  let L := fun ω => Real.log (euclidNorm (T ω *ᵥ Y ω) / euclidNorm (Y ω))
  let q := fun t ω => e ⬝ᵥ (energyDensity σS2 σΩ2 β E t ω x *ᵥ e)
  let c := tensorC σS2 σΩ2 * β ^ 2 * (n : ℝ)
  let a := energyExponent d σS2 β
  let v : ℝ≥0 := Real.toNNReal (a * n)
  let z := fun ω => 2 * L ω - c
  let J := Iic ((d : ℝ) * n + Real.sqrt (Real.sqrt n))
  let H := J.indicator (fun z => ENNReal.ofReal (Real.exp z))
  have hpos : 0 < a * n := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (by dsimp [a]; linarith) hnR
  have hv : (v : ℝ) = a * n := Real.coe_toNNReal _ hpos.le
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp (hv.trans_ne hpos.ne')
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at he
  have hEs := (Separable.stronglyMeasurable_sepChaos_filtration hX hk1 β hE s x).measurable
  have hY : Measurable[ℱ s] Y := by
    refine (@measurable_pi_iff _ _ _ (ℱ s) _ _).mpr fun i => ?_
    simp only [Y, mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hEs)).mul measurable_const
  have hY0 : ∀ᵐ ω ∂P, Y ω ≠ 0 := by
    filter_upwards [sepChaos_ae_det_ne_zero hd hS hΩ hk hk1 hX β s x, hE.2 s x] with ω hD hEq
    intro h
    exact he0 (mulVec_injective_of_det_ne_zero (show (E s ω x).det ≠ 0 by rw [hEq]; exact hD)
      (h.trans (mulVec_zero _).symm))
  have hT := (Separable.identDistrib_sepChaos_band hX hk hk1 (hX.isSlBrownian_apply hk1 x)
    β s (s + n) x)
  have hTi : Indep (MeasurableSpace.comap T inferInstance) (ℱ s) P := by
    have h := Separable.indep_sepChaos_restart_past hX hk hk1 β s
    let U (ω : Ω) (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
      sepChaos hR β p.1 (Real.exp (s : ℝ) • p.2) ω
    have hU : Measurable[MeasurableSpace.comap U inferInstance] U :=
      Measurable.of_comap_le le_rfl
    exact indep_of_indep_of_le_left h ((measurable_pi_apply ((n : ℝ≥0), x)).comp hU).comap_le
  rw [add_tsub_cancel_left] at hT
  obtain ⟨hi, hl⟩ := indep_log_norm_leftBrownian hd hS.le hΩ hne
    (hX.isSlBrownian_apply hk1 x) β n (ℱ.le s) hT hTi hY hY0
  have hz : HasLaw z (gaussianReal (-(v : ℝ) / 2) v) P := by
    have h := gaussianReal_sub_const (gaussianReal_const_mul hl 2) c
    have hmean : 2 * (β ^ 2 * tensorA d σS2 σΩ2 * (n : ℝ)) - c = -(v : ℝ) / 2 := by
      rw [hv]
      dsimp [c, a]
      unfold tensorA energyExponent
      ring
    have hv' : NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2) *
        Real.toNNReal (β ^ 2 * tensorB d σS2 * (n : ℝ)) = v := by
      apply NNReal.eq
      have hb : 0 ≤ tensorB d σS2 := by unfold tensorB; positivity
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), hv]
      change (2 : ℝ) ^ 2 * (β ^ 2 * tensorB d σS2 * n) = _
      dsimp [a]
      unfold energyExponent
      ring
    simpa only [NNReal.coe_natCast, hmean, hv'] using h
  have hH : Measurable H := (Real.measurable_exp.ennreal_ofReal).indicator measurableSet_Iic
  have hZ : Measurable[MeasurableSpace.comap L inferInstance] (H ∘ z) :=
    hH.comp (((Measurable.of_comap_le le_rfl :
      Measurable[MeasurableSpace.comap L inferInstance] L).const_mul 2).sub_const c)
  have hF : Measurable[ℱ s] (fun ω => W ω * ENNReal.ofReal (q s ω)) := by
    apply hW.mul
    rw [show q s = fun ω => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) *
        (euclidNorm (Y ω)) ^ 2 by funext ω; exact energyDensity_quadratic_eq β E s ω x e]
    apply Measurable.ennreal_ofReal (measurable_const.mul ((?_ : Measurable[ℱ s] _).pow_const 2))
    unfold euclidNorm dotProduct
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hY).mul ((measurable_pi_apply i).comp hY))
  have hL : Measurable L := by
    have hN : Measurable (euclidNorm (d := d)) := by
      unfold euclidNorm dotProduct
      fun_prop
    have hTm := (sepChaos hR β n y).measurable
    have hY' := hY.mono (ℱ.le s) le_rfl
    have hTY : Measurable fun ω => T ω *ᵥ Y ω := by
      rw [measurable_pi_iff]
      intro i
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hTm)).mul
          ((measurable_pi_apply j).comp hY')
    exact Real.measurable_log.comp ((hN.comp hTY).div (hN.comp hY'))
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (ℱ.le s) hL.comap_le hi.symm hF hZ
  have htr : (∫⁻ ω, H (z ω) ∂P) ≤ 1 - gaussianReal 0 1 (Ioi 1) := by
    rw [← lintegral_map' hH.aemeasurable hz.aemeasurable, hz.map_eq]
    exact gaussianReal_energy_trunc hv0 (by rw [hv]; exact energyZero_cutoff_le hd ha hn)
  calc
    _ ≤ ∫⁻ ω, (W ω * ENNReal.ofReal (q s ω)) * H (z ω) ∂P := by
      apply lintegral_mono_ae
      have hcoc := Separable.sepChaos_restart_ae hX hk hk1 β s n x
      filter_upwards [hcoc, hE.2 (s + n) x, hE.2 s x, hA.2 n y, hY0,
        sepChaos_ae_det_ne_zero hd hS hΩ hk hk1 hR β n y] with ω hc hEn hEs hAn hYω hTω
      by_cases hg : ω ∈ Gᶜ
      · rw [indicator_of_mem hg]
        have hprod : E (s + n) ω x = T ω * E s ω x := by rw [hEn, hEs]; exact hc
        have hQ : q (s + n) ω = q s ω * Real.exp (z ω) := by
          simp only [q, energyDensity_quadratic_eq, hprod]
          have hmul := energyDensity_pairStretch_mul (σS2 := σS2) (σΩ2 := σΩ2) β
            (show s ≤ s + n from le_self_add) hTω hYω
          rw [hmul]
          congr 1
          simp only [pairStretch, add_tsub_cancel_left, z, L, c, Y, sub_eq_add_neg,
            Real.exp_add, NNReal.coe_natCast]
          exact mul_comm _ _
        have hnrm {w : Fin d → ℝ} (hw : w ≠ 0) : 0 < euclidNorm w := by
          apply Real.sqrt_pos.2
          exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
            (Ne.symm (fun h => hw (dotProduct_self_eq_zero.1 h)))
        have hlen := hnrm hYω
        have hlen' := hnrm (show T ω *ᵥ Y ω ≠ 0 from fun h =>
          hYω (mulVec_injective_of_det_ne_zero hTω (h.trans (mulVec_zero _).symm)))
        have hzle : z ω ∈ J := by
          change z ω ≤ _
          apply Real.exp_le_exp.mp
          have hg' : (⨆ y ∈ D, ENNReal.ofReal
              (Real.exp (-c) * matrixOpNorm (A n ω y) ^ 2)) ≤
              ENNReal.ofReal (Real.exp ((d : ℝ) * n + Real.sqrt (Real.sqrt n))) :=
            not_lt.mp (show ω ∉ G from hg)
          have hbound := (le_iSup₂ (f := fun y (_ : y ∈ D) => ENNReal.ofReal
              (Real.exp (-c) * matrixOpNorm (A n ω y) ^ 2)) y hx).trans hg'
          apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
          refine le_trans ?_ hbound
          apply ENNReal.ofReal_le_ofReal
          dsimp [z, L]
          rw [sub_eq_add_neg, Real.exp_add, show (2 : ℝ) = (2 : ℕ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (div_pos hlen' hlen), hAn, mul_comm]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          apply pow_le_pow_left₀ (div_nonneg hlen'.le hlen.le)
          exact (div_le_iff₀ hlen).2 (euclidNorm_mulVec_le_matrixOpNorm _ _)
        have hq : 0 ≤ q s ω := by rw [show q s ω = _ from energyDensity_quadratic_eq β E s ω x e]; positivity
        rw [show e ⬝ᵥ (energyDensity σS2 σΩ2 β E (s + n) ω x *ᵥ e) = q (s + n) ω from rfl,
          hQ, ENNReal.ofReal_mul hq, show H (z ω) = ENNReal.ofReal (Real.exp (z ω)) from indicator_of_mem hzle _,
          mul_assoc]
      · rw [indicator_of_notMem hg]
        exact bot_le
    _ = _ := hprod
    _ ≤ _ := mul_le_mul_right htr _

end MatrixChaos.Energy
