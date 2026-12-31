module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Energy.Pair.Step
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2

/-! Proof of `MatrixChaos.energy_pair_bounds`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

open Energy

variable {d : ℕ}

private theorem energyPair_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (fun ω => sepChaos hX β 0 x ω) =ᵐ[P] fun _ => 1 := by
  refine (sepChaos_spec hX β 0 x).1.ae_eq ?_
  refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
  simp [eulerProduct_eq_eulerProd]

private theorem energyPair_iterate {f : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ i, κ * f i ≤ f (i + 1)) (l k : ℕ) :
    κ ^ k * f l ≤ f (l + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hκ).trans (h (l + k))

/-- Theorem 4.5(ii), (e.energy.pair): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, there
is `c₋ > 0`, depending only on `(d, 𝖢, β, k₀)`, such that for every integer `n ≥ 0`, every
`e ∈ S^{d-1}` and all `x, y` with `0 < |x - y| < 1`, with `j := n ∧ ⌈log(1/|x - y|)⌉`,
`c₋ e^{a_E j} ≤ E[(e · 𝓟_n(x) e)(e · 𝓟_n(y) e)] ≤ e^{a_E j}`. -/
theorem energy_pair_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {β : ℝ}
    (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (n : ℕ) (e : Fin d → ℝ), e ⬝ᵥ e = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ < 1 →
        Integrable (fun ω =>
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e))) P ∧
        c * Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) ≤
          ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ∧
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ≤
          Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) :=
  by
    obtain ⟨r, hr, _, hnear⟩ := exists_integral_energyDensity_pair_ge_half hd hS hΩ hβ k₀
    obtain ⟨κ, hκ, hκ₁, hstep⟩ := exists_mul_integral_energyDensity_pair_le_succ hd hS hΩ β
    obtain ⟨m, hm⟩ := exists_nat_gt (1 - Real.log r)
    have hm' : Real.exp (1 - (m : ℝ)) < r := (Real.lt_log_iff_exp_lt hr).1 (by linarith)
    let a := energyExponent d σS2 β
    have ha : 0 ≤ a := by
      unfold a energyExponent tensorB
      positivity
    refine ⟨κ ^ m * Real.exp (-(a * m)) / 2, by positivity, ?_⟩
    intro φ hk Ω mΩ P inst X hX n e he x y hxy hxy₁
    let hk₀ := SatisfiesK2.satisfiesK1 hd hk
    have hk₀1 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
    let j := min n ⌈Real.log (1 / ‖x - y‖)⌉₊
    let l := j - m
    let F (i : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
      e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) i ω z *ᵥ e)
    let J (i : ℕ) := ∫ ω, F i x ω * F i y ω ∂P
    change Integrable (fun ω => F n x ω * F n y ω) P ∧
      κ ^ m * Real.exp (-(a * m)) / 2 * Real.exp (a * j) ≤ J n ∧
      J n ≤ Real.exp (a * j)
    have hmoment (i : ℕ) :
        Integrable (fun ω => F i x ω * F i y ω) P ∧ J i ≤ Real.exp (a * i) :=
      integral_energyDensity_pair_le_moment hd hS hΩ hk₀ hk₀1 hX β i x y he
    have hlog : Real.log (1 / ‖x - y‖) = -Real.log ‖x - y‖ := by rw [one_div, Real.log_inv]
    have hj : j ≤ n := min_le_left _ _
    have hcut : J n = J j := by
      rcases hj.eq_or_lt with h | h
      · rw [h]
      have hceil : j = ⌈Real.log (1 / ‖x - y‖)⌉₊ := by
        dsimp only [j] at h ⊢
        omega
      have hdist : Real.exp (-(j : ℝ)) ≤ ‖x - y‖ := by
        apply (Real.le_log_iff_exp_le hxy).1
        have hceil' := Nat.le_ceil (Real.log (1 / ‖x - y‖))
        rw [← hceil, hlog] at hceil'
        linarith
      exact integral_energyDensity_pair_eq_of_separated hd hS hΩ hk hk₀1 hX β
        (by exact_mod_cast hj) x y (by simpa only [NNReal.coe_natCast] using hdist) he
    have hbase : Real.exp (a * l) / 2 ≤ J l := by
      by_cases hl : l = 0
      · have hJ : J 0 = 1 := by
          calc
            _ = ∫ _ : Ω, (1 : ℝ) ∂P := by
              apply integral_congr_ae
              filter_upwards [energyPair_zero_ae hX β x, energyPair_zero_ae hX β y] with ω hx hy
              change sepChaos hX β 0 x ω = 1 at hx
              change sepChaos hX β 0 y ω = 1 at hy
              simp only [F, Nat.cast_zero, energyDensity_quadratic_eq, hx, hy, NNReal.coe_zero,
                mul_zero, neg_zero, Real.exp_zero, one_mulVec, euclidNorm, he,
                Real.sqrt_one, one_pow, mul_one]
            _ = 1 := by simp
        rw [hl, hJ]
        norm_num
      have hlog₀ : 0 ≤ Real.log (1 / ‖x - y‖) :=
        Real.log_nonneg ((le_div_iff₀ hxy).2 (by simpa only [one_mul] using hxy₁.le))
      have hjlt : (j : ℝ) < -Real.log ‖x - y‖ + 1 := by
        have h := (Nat.cast_le (α := ℝ)).2 (min_le_right n ⌈Real.log (1 / ‖x - y‖)⌉₊)
        exact h.trans_lt (hlog ▸ Nat.ceil_lt_add_one hlog₀)
      have hlm : j = l + m := by dsimp only [l] at hl ⊢; omega
      have hclose : ‖x - y‖ < r * Real.exp (-(l : ℝ)) := by
        have hdist : ‖x - y‖ < Real.exp ((1 - (m : ℝ)) + -(l : ℝ)) := by
          apply (Real.log_lt_iff_lt_exp hxy).1
          rw [hlm, Nat.cast_add] at hjlt
          linarith
        rw [Real.exp_add] at hdist
        exact hdist.trans_le (mul_le_mul_of_nonneg_right hm'.le (Real.exp_nonneg _))
      exact hnear φ hk P X hX l e he x y hclose
    have hone (i : ℕ) : κ * J i ≤ J (i + 1) := by
      simpa only [J, F, Nat.cast_add, Nat.cast_one] using hstep k₀ hk₀ hk₀1 P X hX i e he x y
    have hiter : κ ^ (j - l) * J l ≤ J j := by
      have hl : l ≤ j := Nat.sub_le j m
      have hsum : l + (j - l) = j := by omega
      simpa only [hsum] using energyPair_iterate hκ.le hone l (j - l)
    have hpow : κ ^ m ≤ κ ^ (j - l) :=
      pow_le_pow_of_le_one hκ.le hκ₁ (by dsimp only [l]; omega)
    have hle : (j : ℝ) ≤ (l : ℝ) + (m : ℝ) := by
      exact_mod_cast (show j ≤ l + m by dsimp only [l]; omega)
    have hexp : Real.exp (-(a * m)) * Real.exp (a * j) ≤ Real.exp (a * l) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hle ha
      rw [mul_add] at h
      linarith
    refine ⟨(hmoment n).1, ?_, hcut ▸ (hmoment j).2⟩
    rw [hcut]
    calc
      _ = κ ^ m * ((Real.exp (-(a * m)) * Real.exp (a * j)) / 2) := by ring
      _ ≤ κ ^ (j - l) * (Real.exp (a * l) / 2) := by
        exact mul_le_mul hpow (div_le_div_of_nonneg_right hexp (by norm_num)) (by positivity)
          (pow_nonneg hκ.le _)
      _ ≤ κ ^ (j - l) * J l := mul_le_mul_of_nonneg_left hbase (pow_nonneg hκ.le _)
      _ ≤ J j := hiter

end MatrixChaos.Provider
