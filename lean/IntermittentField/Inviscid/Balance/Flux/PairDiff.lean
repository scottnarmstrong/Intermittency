module

public import IntermittentField.Inviscid.Balance.Flux.Limit
public import IntermittentField.Inviscid.Balance.Flux.Conv
public import IntermittentField.Inviscid.Balance.Flux.Admiss
import IntermittentField.Inviscid.Balance.Event.Duality
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# The error term of (e.inv.error) tends to zero (Lemma 7.3)

`sections/07-inviscid.tex:200-215`. With `ψ_n = u^{ν_n} ∇χ` and `ψ = u_ξ ∇χ`, `⟨𝟙_D J^{ν_n}ξ, 𝐤_0ᵗ(ψ_n - ψ)⟩ → 0`
(`ivbal_pair_diff`): the first factor is bounded in `H^{-s₀}` (`ivbal_G_bound`) and
`‖𝐤_0ᵗ(ψ_n - ψ)‖_{H^{s₀}} ≤ C ‖𝟙_D (u^{ν_n} - u_ξ)‖_{H^{1-s₀}} → 0` (`ivbal_conv`, the multiplier bound).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- **The error term tends to zero** (07:200-215): `ivbalPair n (u^{ν_n}∇χ) - ivbalPair n (u_ξ∇χ) → 0`. -/
theorem ivbal_pair_diff (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D) :
    Tendsto (fun n ↦ ivbalPair σ₀ ω ξ n (fun x i ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * fderiv ℝ χ x (basisVec i)) -
      ivbalPair σ₀ ω ξ n (fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i))) atTop (𝓝 0) := by
  obtain ⟨A, t, ht, hGb⟩ := ivbal_G_bound M hγ σ₀ hω ξ
  obtain ⟨ε, hε, hεb⟩ := ivbal_conv M hγ σ₀ hω ξ (ivbal_inviscidSolution_spec hu)
  have hζ j : ContDiff ℝ 1 fun x ↦ fderiv ℝ χ x (basisVec j) :=
    (hχ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hζc j : HasCompactSupport fun x ↦ fderiv ℝ χ x (basisVec j) := hc.fderiv_apply ℝ _
  have hζ0 j x (hx : x ∉ D) : fderiv ℝ χ x (basisVec j) = 0 := by
    have : fderiv ℝ χ x = 0 := Function.notMem_support.1 fun h ↦ hx (hs (support_fderiv_subset ℝ h))
    simp [this]
  choose Cm hCm0 hmul using fun j ↦ ivbal_mult M hγ hω.1 (hζ j) (hζc j)
  have hψ := ivbal_I_admissible M hγ σ₀ hω hu hχ hc hs
  have hdψ i := (ivbal_dual_admissible M hγ hω.1 hψ i).choose_spec
  have hdd n i : HasSobolevNormLE (3 * M.gamma / 4) (fun x ↦
      ivbalDual ω (fun x i ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * fderiv ℝ χ x (basisVec i)) i x -
      ivbalDual ω (fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i)) i x) ((∑ j, Cm j) * ε n) := by
    have hf := ivflux_hasSobolevNormLE_mono (s := 3 * M.gamma / 4) (by linarith [hγ.2]) (hεb n)
    rw [Finset.sum_mul]
    refine ivflux_hasSobolevNormLE_congr (ivflux_hasSobolevNormLE_sum Finset.univ fun j _ ↦
      hmul j j i _ _ hf) (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ D
    · simp only [ivbalDual, matVecMul, matTranspose, Matrix.transpose_apply, Set.indicator_of_mem hx,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp [ivbalDual, matVecMul, hζ0 _ x hx, Set.indicator_of_notMem hx]
  have hmemd n i : MemLp (ivbalDual ω (fun x i ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * fderiv ℝ χ x (basisVec i)) i)
      2 volume :=
    ((ivflux_memLp (hdd n i)).add (ivflux_memLp (hdψ i))).ae_eq (Filter.Eventually.of_forall fun x ↦ by simp)
  refine squeeze_zero_norm (a := fun n ↦ (d : ℝ) * (A * ((∑ j, Cm j) * ε n))) (fun n ↦ ?_) ?_
  · rw [ivbal_pair_eq σ₀ ω ξ n _ (fun i ↦ ivflux_memLp (hGb n i).1) (hmemd n),
      ivbal_pair_eq σ₀ ω ξ n (fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i)) (fun i ↦ ivflux_memLp (hGb n i).1)
        fun i ↦ ivflux_memLp (hdψ i), ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(∫ x, ivbalG σ₀ ω ξ n i x * ivbalDual ω (fun x i ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x *
          fderiv ℝ χ x (basisVec i)) i x) - ∫ x, ivbalG σ₀ ω ξ n i x * ivbalDual ω (fun x i ↦ inviscidSolution 0 ξ ω x *
          fderiv ℝ χ x (basisVec i)) i x‖ ≤ ∑ _i : Fin d, A * ((∑ j, Cm j) * ε n) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω (fun x i ↦ ivlim_sol 0 ξ ω
              (ivbalNu σ₀ n) x * fderiv ℝ χ x (basisVec i)) i x) volume :=
            (ivflux_memLp (hGb n i).1).integrable_mul (hmemd n i)
          have h2 : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω (fun x i ↦ inviscidSolution 0 ξ ω x *
              fderiv ℝ χ x (basisVec i)) i x) volume :=
            (ivflux_memLp (hGb n i).1).integrable_mul (ivflux_memLp (hdψ i))
          rw [← integral_sub h1 h2]
          rw [Real.norm_eq_abs]
          simpa only [mul_sub] using ivbal_dual_le (hGb n i).1 (hdd n i)
      _ = (d : ℝ) * (A * ((∑ j, Cm j) * ε n)) := by simp
  · simpa using ((hε.const_mul (∑ j, Cm j)).const_mul A).const_mul (d : ℝ)

end IntermittentField
