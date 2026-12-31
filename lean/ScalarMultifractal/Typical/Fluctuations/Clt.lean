module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ScalarMultifractal.Typical.Height.SampledLaw
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Defs.Box
import ScalarMultifractal.Typical.Fluctuations.Curvature
import ScalarMultifractal.Typical.Fluctuations.Sequence
import ScalarMultifractal.Typical.Fluctuations.Weak
import ScalarMultifractal.Typical.Height.Limits
import ScalarMultifractal.Typical.Height.Trace

/-! # Fluctuations at slowly growing height (Proposition 10.11)

Source: `sections/10b-heights.tex:122-148`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
  AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The two energies are multiples of the densities of Proposition 10.8. -/
private theorem exists_density {mass : Mat d → ℝ}
    (h : mass = Matrix.trace ∨ ∃ ξ : Vec d, vecNorm ξ = 1 ∧ mass = fun A ↦ vecDot ξ (matVecMul A ξ))
    (hd : 2 ≤ d) :
    (∀ (a : ℝ) (A : Mat d), mass (a • A) = a * mass A) ∧
      ((∀ A, mass A = d * Height.cellDensity none A) ∨
      ∃ ξ : {ξ : Vec d // vecNorm ξ = 1}, ∀ A, mass A = 1 * Height.cellDensity (some ξ) A) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rcases h with rfl | ⟨ξ, hξ, rfl⟩
  · exact ⟨fun a A ↦ by rw [Matrix.trace_smul, smul_eq_mul], .inl fun A ↦ by
      rw [Height.cellDensity, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]⟩
  · refine ⟨fun a A ↦ ?_, .inr ⟨⟨ξ, hξ⟩, fun A ↦ by rw [one_mul]; rfl⟩⟩
    simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The variance is close to one if the first two moments are close to those of the standard normal
law. -/
private theorem tendsto_variance {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    {A B V : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hV : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, V n ω = b * (B n ω - A n ω ^ 2))
    (hA : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | η ≤ |A n ω - 0|}) atTop (𝓝 0))
    (hB : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | η ≤ |B n ω - 1|}) atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | η ≤ |V n ω - b|}) atTop (𝓝 0) := by
  set δ := η / b with hδ
  have hδ0 : 0 < δ := by positivity
  have h := (hB (δ / 2) (by positivity)).add (hA (min (δ / 4) 1) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ bot_le)
    ?_
  filter_upwards [hV] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hn] with ω hω h1
  change η ≤ |V n ω - b| at h1
  by_contra h2
  rw [Set.mem_union, not_or] at h2
  obtain ⟨h3, h4⟩ := h2
  have h3 : |B n ω - 1| < δ / 2 := not_le.1 h3
  have h4 : |A n ω - 0| < min (δ / 4) 1 := not_le.1 h4
  rw [sub_zero, lt_min_iff] at h4
  have h5 : A n ω ^ 2 ≤ δ / 4 := by
    rw [← sq_abs, sq]
    calc _ ≤ |A n ω| * 1 := mul_le_mul_of_nonneg_left h4.2.le (abs_nonneg _)
      _ ≤ _ := by linarith [h4.1]
  have h6 : |B n ω - A n ω ^ 2 - 1| < δ := by
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2, sq_nonneg (A n ω)]
  rw [hω, show b * (B n ω - A n ω ^ 2) - b = b * (B n ω - A n ω ^ 2 - 1) by ring, abs_mul,
    abs_of_pos hb] at h1
  have h7 := mul_lt_mul_of_pos_left h6 hb
  rw [hδ, mul_div_cancel₀ _ hb.ne'] at h7
  linarith

/-- **Proposition 10.11 of *The multifractal structure*** (fluctuations at slowly growing height,
`p.typical.clt`). The data are `d ≥ 2`, `c⋆` and `κ`. Take a sequence as in the joint limit of
Proposition 10.8: laws `Ms n` of the shells with the same data, `γ = γs n → 0`, `ν = 0`, heights
`H n = (Ns n - 2) γ log 3 → ∞` with `Ns n ≥ 2`, and the energy measures `μs n` of `A = □_0`; suppose
in addition `H = o(log h)`, `h = blockLength κ γ`. The parameter `mass` is the choice of the energy,
`μ = τ` (the trace) or `μ = μ_ξ` for a fixed unit vector `ξ`. `Q n y` are the cells of scale `-Ns n`
in `A_* = □_{-2}`, `Y = μ(Q)/|Q|`, `w` is the normalized mass of the cells, `c = c_d = 2/(d + 2)`,
`z = (log Y - c_d H)/√(2 c_d H)`, and `L n ω q = (Ns n - 2)^{-1} log_3 ∑_Q w_Q^q`.

* `w` is eventually, almost surely, a probability on the cells.
* **Weak convergence in probability** of the law of `z` under `w` to the standard normal law: for
  every bounded continuous `F` the `w`-mean of `F(z)` tends in probability to the Gaussian mean of
  `F`. (Finitely many such tests describe the weak neighborhoods.)
* **The first two moments** of `z` under `w` tend in probability to `0` and `1`, those of the
  standard normal law.
* **Curvature**: `L n''(1)/γ → 2 c_d` in probability.

Conventions. The probabilities are outer measures, so no measurability is implicit. On zero total
mass `w` is the uniform law, by the definition of `cellWeight`, and `Real.log 0 = 0`; the
probability of this event tends to zero, and cells with `w_Q = 0` do not contribute to any of the
sums. The second derivative is that of a function which is smooth near `q = 1`, so `iteratedDeriv`
has no junk value. -/
theorem fluctuations_slow_height (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (γs : ℕ → ℝ) (Ms : ℕ → ABKModel d) (Ns : ℕ → ℕ)
    (μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hN : ∀ n, 2 ≤ Ns n)
    (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar) (hrot : ∀ n, IsRotationInvariant (Ms n))
    (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n))
    (hγ0 : Tendsto γs atTop (𝓝 0)) :
    let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
    Tendsto H atTop atTop → Tendsto (fun n ↦ H n / Real.log (blockLength κ (γs n))) atTop (𝓝 0) →
    ∀ mass : Mat d → ℝ, (mass = Matrix.trace ∨ ∃ ξ : Vec d, vecNorm ξ = 1 ∧ mass = fun A ↦
      vecDot ξ (matVecMul A ξ)) →
    let c : ℝ := 2 / ((d : ℝ) + 2)
    let I := fun n ↦ cellIndex d (-(Ns n : ℤ)) (-2)
    let Q := fun (n : ℕ) (y : I n) ↦ cube (latticePt (-(Ns n : ℤ)) y) (-(Ns n : ℤ))
    let Y := fun (n : ℕ) (ω : ℤ → ShellField d) (y : I n) ↦
      mass ((volume (Q n y)).toReal⁻¹ • μs n ω (Q n y))
    let w := fun (n : ℕ) (ω : ℤ → ShellField d) ↦ Height.cellWeight fun y : I n ↦
      mass (μs n ω (Q n y))
    let z := fun (n : ℕ) (ω : ℤ → ShellField d) (y : I n) ↦ (Real.log (Y n ω y) - c * H n) /
      Real.sqrt (2 * c * H n)
    let L := fun (n : ℕ) (ω : ℤ → ShellField d) (q : ℝ) ↦ ((Ns n : ℝ) - 2)⁻¹ *
      Real.logb 3 (∑ᶠ y, w n ω y ^ q)
    (∀ᶠ n in atTop, ∀ᵐ ω ∂(Ms n).P.toMeasure, (∀ y, 0 ≤ w n ω y) ∧ ∑ᶠ y, w n ω y = 1) ∧
    (∀ F : ℝ → ℝ, Continuous F → (∃ K, ∀ x, |F x| ≤ K) → ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * F (z n ω y) -
        ∫ x, F x ∂gaussianReal 0 1|}) atTop (𝓝 0)) ∧
    (∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * z n ω y - 0|}) atTop (𝓝 0)) ∧
    (∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * z n ω y ^ 2 - 1|}) atTop
      (𝓝 0)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |iteratedDeriv 2 (L n ω) 1 / γs n - 2 *
      c|}) atTop (𝓝 0) := by
  intro H hH hlog mass hmass c I Q Y w z L
  have hc : 0 < c := by positivity
  obtain ⟨hsmul, hcases⟩ := exists_density hmass hd
  have hw (n : ℕ) (ω : ℤ → ShellField d) : w n ω = Height.cellWeight (Y n ω) := by
    have hv : (((3 : ℝ) ^ (-(Ns n : ℤ))) ^ d)⁻¹ ≠ 0 := by positivity
    refine (Height.cellWeight_const_mul hv _).symm.trans (congrArg _ (funext fun y ↦ ?_))
    rw [← hsmul]
    simp only [Y, Q, TwoLevel.chain_volume_cube]
  obtain ⟨k, s, hk, hY, hsm⟩ : ∃ (k : ℝ) (s : Option {ξ : Vec d // vecNorm ξ = 1}), 1 ≤ k ∧
      (∀ n ω (y : I n), Y n ω y =
        k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
        Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal
        |(cellAvg (I n) fun y ↦ logTest f (c * H n) (Real.sqrt (2 * c * H n)) (k *
          Height.cellDensity s
          (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) - k *
            ∫ x, f x ∂gaussianReal 0 1| ∂(Ms n).P.toMeasure) atTop (𝓝 0) := by
    rcases hcases with h | ⟨ξ, h⟩
    · exact ⟨d, none, by exact_mod_cast (by omega : 1 ≤ d), fun n ω y ↦ h _, fun f hf hfc ↦
        tendsto_trace_test hd hcstar hκ hN hγ hM hrot hμ hγ0 hH hlog hf hfc⟩
    · refine ⟨1, some ξ, le_rfl, fun n ω y ↦ h _, fun f hf hfc ↦ ?_⟩
      simp only [one_mul]
      exact tendsto_direction_test hd hcstar hκ hγ hM hrot hμ hγ0 hH hlog ξ hf hfc
  obtain ⟨γ₀, hγ₀, T⟩ := Height.exists_inviscid_measurable_nonneg d hd cstar hcstar
  have hT := hγ0.eventually_le_const hγ₀
  have hY0 : ∀ᶠ n in atTop, ∀ᵐ ω ∂(Ms n).P.toMeasure, ∀ y, 0 ≤ Y n ω y := by
    filter_upwards [hT] with n hn
    refine (T (γs n) (hγ n) hn (Ms n) (hM n) (hrot n) (μs n) (hμ n) s).2.mono fun ω hω y ↦ ?_
    rw [hY]
    exact mul_nonneg (by linarith) (hω _ y)
  have hmY : ∀ᶠ n in atTop, ∀ y, Measurable fun ω ↦ Y n ω y := by
    filter_upwards [hT] with n hn y
    simp only [hY]
    exact ((T (γs n) (hγ n) hn (Ms n) (hM n) (hrot n) (μs n) (hμ n) s).1 _ y).const_mul k
  have hI (n : ℕ) : (I n).Finite := finite_cellIndex d _ _
  have hne (n : ℕ) : Nonempty (I n) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩⟩
  have hprob : ∀ᶠ n in atTop, ∀ᵐ ω ∂(Ms n).P.toMeasure, (∀ y, 0 ≤ w n ω y) ∧ ∑ᶠ y, w n ω y = 1 := by
    filter_upwards [hY0] with n hn
    filter_upwards [hn] with ω hω
    have := (hI n).fintype
    rw [hw, finsum_eq_sum_of_fintype]
    exact Height.cellWeight_nonneg_sum hω
  obtain ⟨B, hB⟩ := exists_exponential_bound hd hcstar hκ hN hγ hM hrot hμ hγ0 hH hlog s hk
  have key {F : ℝ → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ x, |F x| ≤ K * (1 + x ^ 2)) {η : ℝ}
    (hη : 0 < η) :
      Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * F (z n ω y) -
        ∫ x, F x ∂gaussianReal 0 1|}) atTop (𝓝 0) := by
    simp only [hw]
    refine tendsto_weighted_test (P := fun n ↦ (Ms n).P.toMeasure) hI (Y := fun n y ω ↦ Y n ω y) hmY
      hY0 (k := k) (by linarith)
      (m := fun n ↦ c * H n) (σ := fun n ↦ Real.sqrt (2 * c * H n))
        (fun f hf hfc ↦ ?_) ?_ (B := B) ?_ hF hK hη
    · simp only [hY]
      exact hsm f hf hfc
    · simp only [hY]
      exact tendsto_total_mass hd hcstar hN hγ hM hrot hμ hγ0 s (by linarith)
    · simp only [hY]
      exact hB
  have hmom1 (η : ℝ) (hη : 0 < η)
    : Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * z n ω y - 0|}) atTop (𝓝 0) := by
    have h := key (F := fun x ↦ x) continuous_id (K := 1) (fun x ↦ by
      rw [one_mul, abs_le]; constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]) hη
    rwa [integral_id_gaussianReal] at h
  have hmom2 (η : ℝ) (hη : 0 < η)
    : Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ |∑ᶠ y, w n ω y * z n ω y ^ 2 - 1|}) atTop
    (𝓝 0) := by
    have h := key (F := fun x ↦ x ^ 2) (by fun_prop) (K := 1)
      (fun x ↦ by rw [one_mul, abs_of_nonneg (sq_nonneg x)]; linarith) hη
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      have h3 := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h3
      simpa using h3
    rwa [h2] at h
  refine ⟨hprob, fun F hF ⟨K, hK⟩ η hη ↦ key hF (K := K) (fun x ↦ (hK x).trans ?_) hη, hmom1, hmom2,
    fun η hη ↦ ?_⟩
  · have := (abs_nonneg _).trans (hK x)
    nlinarith [sq_nonneg x]
  · refine tendsto_variance (P := fun n ↦ (Ms n).P.toMeasure)
      (V := fun n ω ↦ iteratedDeriv 2 (L n ω) 1 / γs n)
      (A := fun n ω ↦ ∑ᶠ y, w n ω y * z n ω y) (B := fun n ω ↦ ∑ᶠ y, w n ω y * z n ω y ^ 2)
        (by positivity : 0 < 2 * c) ?_ hmom1 hmom2 hη
    filter_upwards [hY0, hprob, hH.eventually_gt_atTop 0] with n n1 n2 n3
    filter_upwards [n1, n2] with ω o1 o2
    have := (hI n).fintype
    have hσ : 0 < Real.sqrt (2 * c * H n) := Real.sqrt_pos.2 (by positivity)
    have hg := hγ n
    have hNn : (Ns n : ℝ) - 2 ≠ 0 := by
      intro h
      simp only [H, h, zero_mul, lt_irrefl] at n3
    have hl : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h1 := iteratedDeriv_two_partition o2.1 (by rw [← finsum_eq_sum_of_fintype]; exact o2.2)
      ((Ns n : ℝ) - 2)
    have h2 := variance_log_cellWeight o1 (m := c * H n) hσ.ne'
    rw [← hw, Real.sq_sqrt (by positivity)] at h2
    simp only [L]
    rw [h1, h2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [z, H]
    field_simp

end ScalarMultifractal.Typical.Fluctuations
