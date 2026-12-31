module

public import MatrixChaos.Energy.Rank.Algebra
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Energy.Rank.Transfer
import MatrixChaos.Energy.Rank.Moment
import MatrixChaos.Energy.Restart.Identity
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.exists_isEnergyLimit
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.Instances.Matrix

/-! The area estimate for the vague energy limit, obtained from finite-time band traces
and Fatou's lemma. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem continuous_rank_trace : Continuous (Matrix.trace : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i

private theorem lintegral_vague_trace_tendsto
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsContJointVersion hX β E)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {D : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hL : IsEnergyLimit hX β ν D) (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) :
    ∀ᵐ ω ∂P, ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Continuous g → HasCompactSupport g →
      (∀ y, 0 ≤ g y) →
      Tendsto (fun n : ℕ => ∫⁻ y, ENNReal.ofReal
        (g y * (energyDensity σS2 σΩ2 β E n ω y).trace)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (g y) ∂ν ω)) := by
  filter_upwards [hL.2 E hE, ae_all_iff.2 (fun n : ℕ =>
    ae_locallyIntegrable_energyDensity hd hS hΩ hk hk1 hE.2.2 n)] with ω hω hi
  intro g hgc hgs hg
  have := (hL.1 ω).locallyFinite
  have htrace (n : ℕ) :
      (energyM σS2 σΩ2 β E n g ω).trace =
        ∫ y, g y * (energyDensity σS2 σΩ2 β E n ω y).trace := by
    simp only [energyM, trace, diag_apply, matrixIntegral, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact (integral_finsetSum _ (f := fun i y => g y * energyDensity σS2 σΩ2 β E n ω y i i)
      fun i _ => (hi n i i).integrable_smul_left_of_hasCompactSupport hgc hgs).symm
  have hnonneg (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
      0 ≤ (energyDensity σS2 σΩ2 β E n ω y).trace := by
    have h := (posSemidef_conjTranspose_mul_self (E n ω y)).smul
      (Real.exp_nonneg (-(tensorC σS2 σΩ2 * β ^ 2 * ↑(n : ℝ≥0))))
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.trace_nonneg
  have hv := (continuous_rank_trace.tendsto _).comp
    ((hω g hgc hgs).comp tendsto_natCast_atTop_atTop)
  have he (n : ℕ) : ENNReal.ofReal (energyM σS2 σΩ2 β E n g ω).trace =
      ∫⁻ y, ENNReal.ofReal (g y * (energyDensity σS2 σΩ2 β E n ω y).trace) := by
    rw [htrace, ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun y => mul_nonneg (hg y) (hnonneg n y))]
    simp only [trace, diag_apply, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      (hi n i i).integrable_smul_left_of_hasCompactSupport hgc hgs
  rw [← ofReal_integral_eq_lintegral_ofReal (hgc.integrable_of_hasCompactSupport hgs) (.of_forall hg)]
  rw [(hL.1 ω).trace_matrixIntegral_smul (hgc.integrable_of_hasCompactSupport hgs)] at hv
  exact (ENNReal.tendsto_ofReal hv).congr he

private theorem rank_lintegral_dilation (s : ℝ≥0) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ y, ENNReal.ofReal (f (Real.exp (-(s : ℝ)) • y))) =
      ENNReal.ofReal (Real.exp (d * (s : ℝ))) * ∫⁻ x, ENNReal.ofReal (f x) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(s : ℝ)) • y) :=
    (continuous_id.const_smul (Real.exp (-(s : ℝ))))
  have hcs := f.hasCompactSupport.comp_smul (Real.exp_ne_zero (-(s : ℝ)))
  have hi : Integrable (fun y => f (Real.exp (-(s : ℝ)) • y)) :=
    (f.continuous.comp hc).integrable_of_hasCompactSupport hcs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => hf _),
    ← ofReal_integral_eq_lintegral_ofReal f.integrable (.of_forall hf),
    Measure.integral_comp_smul_of_nonneg volume f _ (hR := (Real.exp_pos _).le),
    finrank_euclideanSpace_fin, ← Real.exp_nat_mul, ← Real.exp_neg, mul_neg, neg_neg, smul_eq_mul,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem exists_restart_area_bound
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk₂ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    {E A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsContJointVersion hX β E) (hA : IsJointVersion hX β A)
    (hAc : ∀ t ω, Continuous (A t ω))
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {D : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hL : IsEnergyLimit hX β ν D)
    {e : Fin 2 → Fin d} (he : Function.Injective e)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∀ x, 0 ≤ f x) (s : ℝ≥0) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧
      (∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (f x * principalArea e (D ω x)) ∂ν ω) ≤ B ω) ∧
      (∫⁻ ω, B ω ∂P) ≤ (d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * lambdaS d σS2 * β ^ 2 * s))) *
        ∫⁻ x, ENNReal.ofReal (f x) := by
  let V := EuclideanSpace ℝ (Fin d)
  let a := Homeomorph.smulOfNeZero (α := V) (Real.exp (-(s : ℝ))) (Real.exp_ne_zero _)
  let c := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * Real.exp (-(d * (s : ℝ)))
  have hc : 0 ≤ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hk := SatisfiesK2.satisfiesK1 hd hk₂
  have hk1 := Kernel.k2_apply_zero hk₂
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  let hXr := Separable.isSepNoise_restart hX s hk.1
  obtain ⟨R, hR⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne hk hk1 hXr β
  obtain ⟨νr, Dr, hLr⟩ := exists_isEnergyLimit hd hS hΩ hk₂ hXr hβ
  let g (ω : Ω) (y : V) := f (a y) * wedgeNorm (fun i => (A s ω (a y)).col (e i))
  let p (u : ℕ) (ω : Ω) (y : V) := (energyDensity σS2 σΩ2 β R u ω y).trace
  let T (u : ℕ) (ω : Ω) := ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (g ω y * p u ω y)
  have hgm : Measurable (Function.uncurry g) :=
    ((f.continuous.comp a.continuous).measurable.comp measurable_snd).mul
      ((continuous_coordinateWedge e).measurable.comp ((hA.1 s).comp
        (measurable_fst.prodMk (a.continuous.measurable.comp measurable_snd))))
  have hpm (u : ℕ) : Measurable (Function.uncurry (p u)) := by
    let r := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * ↑(u : ℝ≥0)))
    have hm : Continuous (fun H : Matrix (Fin d) (Fin d) ℝ => r • (Hᵀ * H)) :=
      (continuous_id.matrix_transpose.mul continuous_id).const_smul r
    exact (continuous_rank_trace.comp hm).measurable.comp (hR.2.2.1 (u : ℝ≥0))
  have hTm (u : ℕ) : Measurable (T u) :=
    (((hgm.mul (hpm u)).ennreal_ofReal).lintegral_prod_right').const_mul _
  refine ⟨fun ω => liminf (fun u => T u ω) atTop, Measurable.liminf hTm, ?_, ?_⟩
  · filter_upwards [energyLimit_restart hd hS hΩ hk hk1 s hE hA (.of_forall (hAc s)) hR hL hLr,
      lintegral_vague_trace_tendsto hR hLr hd hS hΩ hk hk1] with ω hr ht
    have hgc : Continuous (g ω) := (f.continuous.comp a.continuous).mul
      ((continuous_coordinateWedge e).comp ((hAc s ω).comp a.continuous))
    have hgs : HasCompactSupport (g ω) :=
      (f.hasCompactSupport.comp_smul (Real.exp_ne_zero (-(s : ℝ)))).mul_right
    have hg₀ (y : V) : 0 ≤ g ω y := mul_nonneg (hf _) (Real.sqrt_nonneg _)
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) (ht (g ω) hgc hgs hg₀) (Or.inr ENNReal.ofReal_ne_top)
    rw [hlim.liminf_eq]
    exact lintegral_principalArea_le_of_restart (hL.1 ω) (hLr.1 ω)
      ((hAc s ω).comp a.continuous) a hc
      (fun q => hr q q.continuous q.hasCompactSupport) e f.continuous.measurable hf
  · refine (lintegral_liminf_le hTm).trans ?_
    have hT (u : ℕ) : (∫⁻ ω, T u ω ∂P) = (d : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(2 * lambdaS d σS2 * β ^ 2 * s))) * ∫⁻ x, ENNReal.ofReal (f x) := by
      have hm : Measurable (Function.uncurry (fun ω y => ENNReal.ofReal (g ω y * p u ω y))) :=
        (hgm.mul (hpm u)).ennreal_ofReal
      dsimp only [T]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal (g ω y * p u ω y)) hm.aemeasurable]
      have hpoint (y : V) : (∫⁻ ω, ENNReal.ofReal (g ω y * p u ω y) ∂P) =
          ENNReal.ofReal (f (a y)) *
            (ENNReal.ofReal (Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * s)) * d) := by
        have hprod (ω : Ω) : ENNReal.ofReal (g ω y * p u ω y) =
            ENNReal.ofReal (f (a y)) *
              (ENNReal.ofReal (wedgeNorm (fun i => (A s ω (a y)).col (e i))) *
                ENNReal.ofReal (p u ω y)) := by
          change ENNReal.ofReal ((f (a y) * wedgeNorm (fun i => (A s ω (a y)).col (e i))) *
            p u ω y) = _
          rw [mul_assoc, ENNReal.ofReal_mul (hf _),
            ENNReal.ofReal_mul (show 0 ≤ wedgeNorm (fun i => (A s ω (a y)).col (e i)) from
              Real.sqrt_nonneg _)]
        simp_rw [hprod]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_coordinateWedge_mul_restartTrace hd hS hΩ hk hk1 hβ s u hA hR.2.2 he y
      simp_rw [hpoint]
      have hfm : Measurable (fun y : V => ENNReal.ofReal (f (a y))) :=
        (f.continuous.comp a.continuous).measurable.ennreal_ofReal
      rw [lintegral_mul_const _ hfm]
      change ENNReal.ofReal c * ((∫⁻ y, ENNReal.ofReal (f (Real.exp (-(s : ℝ)) • y))) * _) = _
      rw [rank_lintegral_dilation s f hf]
      simp only [c, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have hprod (v w : ℝ) : ENNReal.ofReal (Real.exp v) * ENNReal.ofReal (Real.exp w) =
          ENNReal.ofReal (Real.exp (v + w)) := by rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      calc
        _ = (d : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s))) *
            (ENNReal.ofReal (Real.exp (-(d * (s : ℝ)))) *
              (ENNReal.ofReal (Real.exp (d * (s : ℝ))) *
                ENNReal.ofReal (Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * s))))) *
              ∫⁻ x, ENNReal.ofReal (f x) := by ac_rfl
        _ = _ := by
          rw [hprod, hprod, hprod]
          congr 4
          ring
    simp_rw [hT, liminf_const]
    rfl

/-- Every compactly supported nonnegative test detects zero principal area in the limit. -/
theorem ae_lintegral_principalArea_eq_zero
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    {E A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsContJointVersion hX β E) (hA : IsJointVersion hX β A) (hAc : ∀ t ω, Continuous (A t ω))
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {D : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hL : IsEnergyLimit hX β ν D) {e : Fin 2 → Fin d} (he : Function.Injective e)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (f x * principalArea e (D ω x)) ∂ν ω) = 0 := by
  choose B hm hpoint hbound using fun n : ℕ =>
    exists_restart_area_bound hd hS hΩ hk hβ hE hA hAc hL he f hf (n : ℝ≥0)
  have hlambda : 0 < 2 * lambdaS d σS2 * β ^ 2 := by
    have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have hd₀ : (0 : ℝ) < d := zero_lt_one.trans hd'
    unfold lambdaS
    positivity
  have hfin : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable (.of_forall hf)]
    exact ENNReal.ofReal_ne_top
  have hdecay : Tendsto (fun n : ℕ => (d : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(2 * lambdaS d σS2 * β ^ 2 * (n : ℝ)))) *
        ∫⁻ x, ENNReal.ofReal (f x)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ => Real.exp (-(2 * lambdaS d σS2 * β ^ 2 * (n : ℝ))))
        atTop (𝓝 0) := by
      rw [show (fun n : ℕ => Real.exp (-(2 * lambdaS d σS2 * β ^ 2 * (n : ℝ)))) =
          (fun n : ℕ => Real.exp (-(2 * lambdaS d σS2 * β ^ 2) * (n : ℝ))) from
        funext fun n => congrArg Real.exp (neg_mul _ _).symm]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hlambda))
    simpa only [ENNReal.ofReal_zero, mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) (ENNReal.tendsto_ofReal hexp) (Or.inr (by simp)))
        (Or.inr hfin)
  have hz : (∫⁻ ω, liminf (fun n => B n ω) atTop ∂P) = 0 := by
    apply le_antisymm _ bot_le
    exact (lintegral_liminf_le hm).trans
      ((liminf_le_liminf (Eventually.of_forall (by
        intro n
        simpa only [NNReal.coe_natCast] using hbound n))).trans_eq hdecay.liminf_eq)
  filter_upwards [ae_all_iff.2 hpoint, (lintegral_eq_zero_iff (Measurable.liminf hm)).1 hz] with ω hω hzero
  apply le_antisymm _ bot_le
  have hh := liminf_le_liminf (Eventually.of_forall (f := atTop) hω)
  rwa [liminf_const, hzero] at hh

end MatrixChaos.Energy
