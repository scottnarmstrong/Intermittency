module

public import IntermittentField.Inviscid.Negative.Duality
public import IntermittentField.Inviscid.Negative.Path.Avg
public import IntermittentField.Inviscid.Negative.Path.Mean
public import IntermittentField.Inviscid.PreA.Parameters
import IntermittentField.Inviscid.PreA.Affine

/-!
# Step 1 of the proof of Theorem 3.1(c), pathwise: `(e.inv.negative)`

`sections/07-inviscid.tex:155-163`. For the affine solution `u = u^ν_0[ξ] = ℓ_ξ + w`, `F = ∇u`, and
`0 < s < 1`, `a < 2s`, on the event `K_{a,ν} < ∞`:
`‖1_D (F - P_{n₀}F)‖_{H^{-s}} ≤ C 3^{(s-a/2)n₀} K_{a,ν}^{1/2} R_ν |ξ|`, and `P_0 F = ξ`. The norm is
componentwise on SS's Bessel carrier `HasSobolevNormLE`; this is an internal bound, not the
formalization of the `H^{-s}` statement (e.A.signed) of Theorem A(c).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- `P_n F - F` on `D` is the real part of `ivneg_avg`. -/
private theorem ivneg_indicator_eq (u : H1Function D) (i : Fin d) {n : ℤ} (hn : n ≤ 0) :
    Set.indicator D (fun x ↦ u.grad x i - (ivneg_avg n (fun y ↦ ((u.grad y i : ℝ) : ℂ)) x).re) =
      Set.indicator D fun x ↦ u.grad x i - ivcoarse_projection n u.grad x i := by
  funext x
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx, ivneg_avg_ofReal hn (fun y ↦ u.grad y i) hx,
      Complex.ofReal_re]
    rfl
  · simp [Set.indicator_of_notMem hx]

/-- **Step 1, abstract in `u`**: the `H^{-s}` bound of `1_D (∂_i u - P_{n₀} ∂_i u)` from the coarse
bound and the energy bound `ν ∫_D |∇u|² ≤ σ̄_0(ν) B`. -/
theorem ivneg_negative_core {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
      (u : H1Function D), IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 →
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ {B : ℝ},
      ν.1 * ∫ x in D, vecNormSq (u.grad x) ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * B →
      ∀ (i : Fin d) {n₀ : ℤ}, n₀ ≤ 0 →
        HasSobolevNormLE (-s)
          (Set.indicator D fun x ↦ u.grad x i - ivcoarse_projection n₀ u.grad x i)
          (C * Real.sqrt ((ivcoarse_K M a ν ω).toReal * B) * ((3 : ℝ) ^ n₀) ^ (s - a / 2)) := by
  obtain ⟨C, hC, h⟩ := ivneg_negative_abstract (d := d) hs hs1 ha
  refine ⟨C, hC, fun M ν ω u hu hK B hE i n₀ hn₀ ↦ ?_⟩
  have hF : MemLp (fun y ↦ u.grad y i) 2 (volume.restrict D) := u.gradMemL2 i
  have hb := fun n (hn : n ≤ 0) ↦ ivneg_avg_bound M a ν ω u hu hK hE i hn
  rw [← ivneg_indicator_eq u i hn₀]
  exact h (Real.sqrt_nonneg _) hn₀ hF (fun n hn ↦ (hb n (hn.trans hn₀)).1)
    (fun n hn ↦ (hb n (hn.trans hn₀)).2)

/-- **`P_0 F = ξ`** (07:157): for `F = ξ + ∇w` with `w ∈ H¹₀(D)`, the mean of `F` over `D = 𝒞_0(D)`
is `ξ`, since `∫_D ∇w = 0`. -/
theorem ivneg_proj_zero (ξ : Vec d) (w : H10Function D) (F : Vec d → Vec d)
    (hF : ∀ x, F x = ξ + w.toH1Function.grad x) {x : Vec d} (hx : x ∈ D) :
    ivcoarse_projection 0 F x = ξ := by
  have hc0 : ivcoarse_centre (d := d) 0 (0 : Fin d → ℤ) = 0 := by
    ext i; simp [ivcoarse_centre]
  have hc : cellOf 0 x = 0 := cellOf_eq_of_mem (n := 0) (z := 0) (by
    show x ∈ cube (ivcoarse_centre 0 0) 0; rw [hc0]; exact hx)
  have hvol : (volume D).toReal = 1 := by
    rw [ivneg_cube_volume]; simp
  have hfin : volume D ≠ ⊤ := by rw [ivneg_cube_volume]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  funext i
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa [Measure.restrict_apply_univ] using hfin.lt_top⟩
  have hint : Integrable (fun y ↦ w.toH1Function.grad y i) (volume.restrict D) :=
    (w.toH1Function.gradMemL2 i).integrable (by norm_num)
  simp only [ivcoarse_projection, hc, volumeAverageVec, volumeAverage, hF, Pi.add_apply]
  rw [hc0, integral_add (integrable_const _) hint, ivneg_integral_grad_eq_zero hfin w i]
  simp [Measure.real, hvol]

/-- **Step 1, pathwise** (e.inv.negative, 07:155-163): `u = ℓ_ξ + w` an affine solution on `D = □_0`
(see `ivneg_affine_solution`), `F = ∇u`, `0 < s < 1`, `a < 2s`, on the event `K_{a,ν} < ∞`:
`‖1_D (∂_i F - P_{n₀} ∂_i F)‖_{H^{-s}} ≤ C 3^{(s-a/2)n₀} K_{a,ν}^{1/2} R_ν |ξ|`; and `P_0 F = ξ`. -/
theorem ivneg_negative [NeZero d] {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d),
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ (u : H1Function D) (w : H10Function D),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 →
      (∀ x, u.grad x = ξ + w.toH1Function.grad x) →
      u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
      (∀ x ∈ D, ivcoarse_projection 0 u.grad x = ξ) ∧
      ∀ (i : Fin d) {n₀ : ℤ}, n₀ ≤ 0 →
        HasSobolevNormLE (-s)
          (Set.indicator D fun x ↦ u.grad x i - ivcoarse_projection n₀ u.grad x i)
          (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω * vecNorm ξ) *
            ((3 : ℝ) ^ n₀) ^ (s - a / 2)) := by
  obtain ⟨C, hC, h⟩ := ivneg_negative_core (d := d) hs hs1 ha
  refine ⟨C, hC, fun M ν ω ξ hK u w hu hug hae ↦ ⟨fun x hx ↦ ivneg_proj_zero ξ w _ hug hx, ?_⟩⟩
  obtain ⟨-, hE⟩ := ivpre_energy M ν ω ξ
  have hE' : ν.1 * ∫ x in D, vecNormSq (u.grad x) ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * (ivpre_R M ν ω ^ 2 * vecNormSq ξ) := by
    rw [← mul_assoc]
    refine le_of_eq_of_le ?_ hE
    congr 1
    exact integral_congr_ae (hae.mono fun x hx ↦ congrArg vecNormSq hx)
  intro i n₀ hn₀
  have hR := ivpre_one_le_R M ν ω
  have key : Real.sqrt ((ivcoarse_K M a ν ω).toReal * (ivpre_R M ν ω ^ 2 * vecNormSq ξ)) =
      Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω * vecNorm ξ := by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by linarith), ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (by unfold vecNorm; positivity)]
    ring
  have := h M ν ω u hu hK hE' i hn₀
  rwa [key] at this

/-- **(e.inv.negative) at `n₀ = 0`**: `P_0 F = ξ`, so `F - P_0 F = ∇w` and
`‖1_D ∂_i w‖_{H^{-s}} ≤ C K_{a,ν}^{1/2} R_ν |ξ|`. -/
theorem ivneg_negative_zero [NeZero d] {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d),
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ (u : H1Function D) (w : H10Function D),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 →
      (∀ x, u.grad x = ξ + w.toH1Function.grad x) →
      u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
      ∀ i : Fin d, HasSobolevNormLE (-s) (Set.indicator D fun x ↦ w.toH1Function.grad x i)
        (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω * vecNorm ξ)) := by
  obtain ⟨C, hC, h⟩ := ivneg_negative (d := d) hs hs1 ha
  refine ⟨C, hC, fun M ν ω ξ hK u w hu hug hae i ↦ ?_⟩
  obtain ⟨hP, hb⟩ := h M ν ω ξ hK u w hu hug hae
  have := hb i le_rfl
  simp only [zpow_zero, Real.one_rpow, mul_one] at this
  have hfun : (Set.indicator D fun x ↦ w.toH1Function.grad x i) =
      Set.indicator D fun x ↦ u.grad x i - ivcoarse_projection 0 u.grad x i := by
    funext x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx, hP x hx, hug x, Pi.add_apply]
      ring
    · simp [Set.indicator_of_notMem hx]
  rw [hfun]
  exact this

end IntermittentField
