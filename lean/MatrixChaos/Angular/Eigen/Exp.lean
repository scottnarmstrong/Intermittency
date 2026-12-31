module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.radialHarmonic
import MatrixChaos.Angular.Eigen.Step
import MatrixChaos.Angular.Regularity.Radial
import MatrixChaos.Angular.Semigroup.Restart
import MatrixChaos.Angular.SmallTime.Expansion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # `E g(𝐅_t ξ) = e^{A_d(p, j) t} g(ξ)` (Proposition 2.10, Itô-free)

With `δ = t / N` and `u_k = E g(𝐅_{kδ} ξ)`: the restart identity gives `u_{k+1} = E[(T_δ g)(𝐅_{kδ} ξ)]`, the
small-time step gives `|u_{k+1} - (1 + δA) u_k| ≤ K δ^{3/2} e^{|Â| t} |ξ|^p`, so that `|u_N - (1 + At/N)^N g(ξ)|`
is `O(N^{-1/2})`, while `u_N = E g(𝐅_t ξ)` does not depend on `N` and `(1 + At/N)^N → e^{At}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularEigen_ae_zero_mulVec (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (ξ : Fin d → ℝ) : ∀ᵐ ω ∂P, brownianSL hG 0 ω *ᵥ ξ = ξ := by
  obtain ⟨K, -, hK⟩ := integral_euclidNorm_mulVec_brownianSL_sub_rpow_le hd hG 2 le_rfl
  obtain ⟨hi, hle⟩ := hK 0 zero_le_one ξ
  have h0 : ∫ ω, euclidNorm ((brownianSL hG 0 ω - 1) *ᵥ ξ) ^ (2 : ℝ) ∂P = 0 :=
    le_antisymm (by simpa using hle) (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) hi).1
    h0] with ω hω
  have hv : (brownianSL hG 0 ω - 1) *ᵥ ξ = 0 := by
    by_contra hne
    have := angularEigen_euclidNorm_pos hne
    simp only [Pi.zero_apply] at hω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hω
    exact (pow_pos this 2).ne' hω
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at hv

private theorem angularEigen_telescope (u : ℕ → ℝ) (l E β : ℝ) (hE : 1 ≤ E) (hl : |l| ≤ E) (hβ : 0 ≤ β)
    (n : ℕ) (h : ∀ k < n, |u (k + 1) - l * u k| ≤ β) : |u n - l ^ n * u 0| ≤ n * β * E ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h1 := h n n.lt_succ_self
    have hEn : 1 ≤ E ^ n := one_le_pow₀ hE
    have hbE : β ≤ β * E ^ (n + 1) := le_mul_of_one_le_right hβ (one_le_pow₀ hE)
    calc |u (n + 1) - l ^ (n + 1) * u 0|
        = |(u (n + 1) - l * u n) + l * (u n - l ^ n * u 0)| := by ring_nf
      _ ≤ β + E * (n * β * E ^ n) := by
          refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rw [abs_mul]
          exact mul_le_mul hl ih (abs_nonneg _) (zero_le_one.trans hE)
      _ ≤ ((n + 1 : ℕ) : ℝ) * β * E ^ (n + 1) := by
          push_cast
          have : E * (n * β * E ^ n) = n * β * E ^ (n + 1) := by ring
          linarith

private theorem angularEigen_step_exp (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (p : ℝ)
    {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ s : ℝ≥0, δ ≤ 1 →
      |∫ ω, radialHarmonic p h (brownianSL hG (δ + s) ω *ᵥ ξ) ∂P -
        (1 + δ * angularEigenvalue d p j) * ∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ ξ) ∂P| ≤
        K * (δ : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (chatAExp d p * s) * euclidNorm ξ ^ p := by
  obtain ⟨K, hK, hstep⟩ := exists_abs_integral_radialHarmonic_brownianSL_sub_le hd hG p hh
  obtain ⟨C, -, hC⟩ := exists_abs_radialHarmonic_le p hh
  refine ⟨K, hK, fun δ s hδ => ?_⟩
  have hf := measurable_radialHarmonic p hh
  obtain ⟨-, i2, heq⟩ := integral_comp_mulVec_brownianSL_add hd hG hf hC hξ s δ
  have ig : Integrable (fun ω => radialHarmonic p h (brownianSL hG s ω *ᵥ ξ)) P := by
    simpa using (integral_comp_mulVec_brownianSL_add hd hG hf hC hξ 0 s).1
  obtain ⟨hmi, hmeq⟩ := integral_euclidNorm_mulVec_brownianSL_rpow hd hG s hξ p
  have hnz := ae_mulVec_ne_zero_brownianSL hd hG s hξ
  have hmain : ∫ ω, radialHarmonic p h (brownianSL hG (δ + s) ω *ᵥ ξ) ∂P -
      (1 + δ * angularEigenvalue d p j) * ∫ ω, radialHarmonic p h (brownianSL hG s ω *ᵥ ξ) ∂P =
      ∫ ω, ((∫ ω', radialHarmonic p h (brownianSL hG δ ω' *ᵥ (brownianSL hG s ω *ᵥ ξ)) ∂P) -
        (1 + δ * angularEigenvalue d p j) * radialHarmonic p h (brownianSL hG s ω *ᵥ ξ)) ∂P := by
    rw [heq, integral_sub i2 (ig.const_mul _), integral_const_mul]
  rw [hmain, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hmi.const_mul (K * (δ : ℝ) ^ ((3 : ℝ) / 2))) ?_).trans
    (le_of_eq ?_)
  · filter_upwards [hnz] with ω hω
    rw [Real.norm_eq_abs]
    exact hstep δ hδ _ hω
  · rw [integral_const_mul, hmeq]; ring

/-- The Euler-step bound: `|E g(𝐅_t ξ) - (1 + At/N)^N g(ξ)| ≤ C N^{-1/2}`, for every `N ≥ max 1 t`. -/
private theorem angularEigen_bound (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (p : ℝ)
    {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    (t : ℝ≥0) : ∃ Cst : ℝ, ∀ N : ℕ, 1 ≤ N → (t : ℝ) ≤ N →
      |∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P -
        (1 + angularEigenvalue d p j * t / N) ^ N * radialHarmonic p h ξ| ≤
        Cst * Real.sqrt (t / N) := by
  obtain ⟨K, hK, hstep⟩ := angularEigen_step_exp hd hG p hh hξ
  set A := angularEigenvalue d p j
  set c := chatAExp d p
  refine ⟨t * K * Real.exp (|c| * t) * euclidNorm ξ ^ p * Real.exp (t * |A|), fun N hN htN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set δ : ℝ≥0 := t / N with hδdef
  have hδ : (δ : ℝ) = t / N := by simp [hδdef]
  have hδ1 : δ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hδ]; exact (div_le_one hN0).mpr htN
  have hNδ : (N : ℝ≥0) * δ = t := by
    rw [← NNReal.coe_inj]; push_cast; rw [hδ]; field_simp
  set u : ℕ → ℝ := fun k => ∫ ω, radialHarmonic p h (brownianSL hG ((k : ℝ≥0) * δ) ω *ᵥ ξ) ∂P with hu
  have hkδ : ∀ k : ℕ, k ≤ N → (((k : ℝ≥0) * δ : ℝ≥0) : ℝ) ≤ t := fun k hk => by
    have : (k : ℝ≥0) * δ ≤ (N : ℝ≥0) * δ := mul_le_mul_left (by exact_mod_cast hk) δ
    rw [hNδ] at this; exact_mod_cast this
  set β : ℝ := K * (δ : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (|c| * t) * euclidNorm ξ ^ p with hβ
  have hxp : 0 ≤ euclidNorm ξ ^ p := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hβ0 : 0 ≤ β := by positivity
  have hE : 1 ≤ Real.exp ((δ : ℝ) * |A|) := Real.one_le_exp (by positivity)
  have hl : |1 + (δ : ℝ) * A| ≤ Real.exp ((δ : ℝ) * |A|) :=
    calc |1 + (δ : ℝ) * A| ≤ 1 + (δ : ℝ) * |A| := (abs_add_le _ _).trans (by
            rw [abs_one, abs_mul, abs_of_nonneg (NNReal.coe_nonneg δ)])
      _ ≤ _ := by linarith [Real.add_one_le_exp ((δ : ℝ) * |A|)]
  have hsteps : ∀ k < N, |u (k + 1) - (1 + (δ : ℝ) * A) * u k| ≤ β := fun k hk => by
    have h1 := hstep δ ((k : ℝ≥0) * δ) hδ1
    have hk' : ((k + 1 : ℕ) : ℝ≥0) * δ = δ + (k : ℝ≥0) * δ := by push_cast; ring
    simp only [hu, hk']
    refine h1.trans ?_
    have : Real.exp (c * (((k : ℝ≥0) * δ : ℝ≥0) : ℝ)) ≤ Real.exp (|c| * t) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (hkδ k hk.le) (abs_nonneg c)))
    rw [hβ]
    gcongr
  have htel := angularEigen_telescope u _ _ β hE hl hβ0 N hsteps
  have hu0 : u 0 = radialHarmonic p h ξ := by
    simp only [hu, Nat.cast_zero, zero_mul]
    rw [integral_congr_ae ((angularEigen_ae_zero_mulVec hd hG ξ).mono fun ω hω => by rw [hω])]
    simp
  have huN : u N = ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P := by
    simp only [hu, hNδ]
  rw [hu0, huN] at htel
  have hexp : Real.exp ((δ : ℝ) * |A|) ^ N = Real.exp (t * |A|) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hδ]; field_simp
  have hδ32 : (δ : ℝ) ^ ((3 : ℝ) / 2) = δ * Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add' (NNReal.coe_nonneg δ) (by norm_num), Real.rpow_one]
  rw [hexp] at htel
  have hl' : (1 + (δ : ℝ) * A) = 1 + A * t / N := by rw [hδ]; ring
  rw [hl'] at htel
  refine htel.trans (le_of_eq ?_)
  rw [hβ, hδ32, hδ]
  field_simp

/-- Proposition 2.10, last assertion, first half: `E g(𝐅_t ξ) = e^{A_d(p, j) t} g(ξ)` for `ξ ≠ 0`. -/
theorem integral_radialHarmonic_brownianSL_eq_exp (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (p : ℝ) {j : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : IsSphericalHarmonic j h) {ξ : Fin d → ℝ}
    (hξ : ξ ≠ 0) (t : ℝ≥0) :
    Integrable (fun ω => radialHarmonic p h (brownianSL hG t ω *ᵥ ξ)) P ∧
      ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P =
        Real.exp (angularEigenvalue d p j * t) * radialHarmonic p h ξ := by
  obtain ⟨C, -, hC⟩ := exists_abs_radialHarmonic_le p hh
  refine ⟨by simpa using (integral_comp_mulVec_brownianSL_add hd hG (measurable_radialHarmonic p hh) hC
    hξ 0 t).1, ?_⟩
  obtain ⟨Cst, hCst⟩ := angularEigen_bound hd hG p hh hξ t
  set U := ∫ ω, radialHarmonic p h (brownianSL hG t ω *ᵥ ξ) ∂P
  set x := angularEigenvalue d p j * t
  have hX : Tendsto (fun N : ℕ => (1 + x / N) ^ N * radialHarmonic p h ξ) atTop
      (𝓝 (Real.exp x * radialHarmonic p h ξ)) :=
    (Real.tendsto_one_add_div_pow_exp x).mul_const _
  have hb : Tendsto (fun N : ℕ => Cst * Real.sqrt (t / N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (t : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h1).const_mul Cst
  have hU : Tendsto (fun N : ℕ => (1 + x / N) ^ N * radialHarmonic p h ξ) atTop (𝓝 U) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [eventually_ge_atTop (⌈(t : ℝ)⌉₊ + 1)] with N hN
    have hN1 : 1 ≤ N := by omega
    have htN : (t : ℝ) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
    rw [Real.dist_eq, abs_sub_comm]
    exact hCst N hN1 htN
  exact tendsto_nhds_unique hU hX

end MatrixChaos
