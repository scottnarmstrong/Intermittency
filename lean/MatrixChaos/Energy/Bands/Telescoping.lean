module

public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.IsJointVersion
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Law.Convergence

/-! The finite telescoping identity for the separable chaos on consecutive unit bands. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The chaos of the increments in the time band `[s,t]`, in the original spatial coordinates. -/
@[expose] noncomputable def bandsChaos (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk : SatisfiesK1 k₀) (β : ℝ) (s t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Ω → Matrix (Fin d) (Fin d) ℝ :=
  sepChaos (Separable.isSepNoise_restart hX s hk.1) β (t - s) (Real.exp (s : ℝ) • y)

private theorem bands_version_zero (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hE : IsJointVersion hX β E) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, E 0 ω x = 1 := by
  refine (hE.2 0 x).trans ((sepChaos_spec hX β 0 x).1.ae_eq ?_)
  refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
  simp [eulerProduct_eq_eulerProd]

private theorem bands_version_det_unit (hd : 2 ≤ d) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, IsUnit (E n ω x).det := by
  have hdet := Brownian.ae_det_dyadicLimit hd (hX.isSlBrownian_apply hk0 x) β n
    (sepChaos_spec hX β n x).1
  filter_upwards [hE.2 n x, hdet] with ω he hdω
  change E n ω x = sepChaos hX β n x ω at he
  rw [he, hdω]
  exact isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)

theorem bands_zero_start_ae (hd : 2 ≤ d) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    bandsChaos hX hk β 0 t x =ᵐ[P] fun ω => E t ω x := by
  filter_upwards [Separable.sepChaos_band_eq_mul_inv_ae hd hX hk hk0 β hE (show 0 ≤ t from zero_le) x,
    bands_version_zero hX hE x] with ω hb h0
  change E t ω x * (E 0 ω x)⁻¹ = bandsChaos hX hk β 0 t x ω at hb
  simpa only [h0, inv_one, mul_one] using hb.symm

/-- Telescope by changing one spatial argument at a time in the ordered product. -/
theorem bands_telescope_ae (hd : 2 ≤ d) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, E n ω y - E n ω x = ∑ i ∈ Finset.range n,
      bandsChaos hX hk β ((i : ℝ≥0) + 1) n y ω *
        (bandsChaos hX hk β i ((i : ℝ≥0) + 1) y ω -
          bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω) * E i ω x := by
  have hs : ∀ i : ℕ, ∀ᵐ ω ∂P, (i : ℝ≥0) ≤ n →
      E n ω y * (E i ω y)⁻¹ = bandsChaos hX hk β i n y ω := by
    intro i
    by_cases hi : (i : ℝ≥0) ≤ n
    · exact (Separable.sepChaos_band_eq_mul_inv_ae hd hX hk hk0 β hE hi y).mono
        fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hi h).elim
  have hm (z : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
      ∀ᵐ ω ∂P, E (i + 1 : ℝ≥0) ω z * (E i ω z)⁻¹ =
        bandsChaos hX hk β i (i + 1 : ℝ≥0) z ω :=
    Separable.sepChaos_band_eq_mul_inv_ae hd hX hk hk0 β hE le_self_add z
  filter_upwards [ae_all_iff.2 hs, ae_all_iff.2 (hm x), ae_all_iff.2 (hm y),
    ae_all_iff.2 (fun i => bands_version_det_unit hd hX hk0 hE i x),
    ae_all_iff.2 (fun i => bands_version_det_unit hd hX hk0 hE i y),
    bands_version_zero hX hE x, bands_version_zero hX hE y]
    with ω hsω hx hy hdx hdy hzeroX hzeroY
  let F (i : ℕ) := E n ω y * (E i ω y)⁻¹ * E i ω x
  have hF0 : F 0 = E n ω y := by simp [F, hzeroX, hzeroY]
  have hFn : F n = E n ω x := by simp [F, Matrix.mul_nonsing_inv _ (hdy n)]
  rw [← hF0, ← hFn, ← neg_sub, ← Finset.sum_range_sub F, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : (((i + 1 : ℕ) : ℝ≥0)) ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have he := hsω (i + 1) hi'
  push_cast at he
  rw [← he, ← hx i, ← hy i, mul_sub, sub_mul, neg_sub]
  have hdy' : IsUnit (E (i + 1 : ℝ≥0) ω y).det := by simpa only [Nat.cast_add, Nat.cast_one] using hdy (i + 1)
  simp only [F, Nat.cast_add, Nat.cast_one, mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdy',
    Matrix.nonsing_inv_mul _ (hdx i), mul_one]

end MatrixChaos.Energy
