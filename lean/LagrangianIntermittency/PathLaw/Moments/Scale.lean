module

public import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-! # Lemma 14.1(a), the fixed-slope bound at one scale

`sections/11-law.tex:45-47` and `13-tree.tex:83`: Corollary 3.3(a) with `B_R(H) ≤ (1+R)H`, `γ ≤ γ_R` and
`q ≤ p♯` (which holds as soon as `γ` is small), in a form with an explicit uniform constant: for a bounded
height at the scale `n` and a ceiling `ϱ_{n+2} ≤ R`, the normalized moments `3^{-nq} S^{L,*}_q(m,n;ξ)` and
`3^{-nq} D^L_q(m,n;ξ)` are bounded, uniformly in the unit vector `ξ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

/-- Corollary 3.3(a) at order `q ≥ 2` with the height error `B_R(H) ≤ (1 + R) H` and a uniform
constant: for `γ ≤ γ₁`, all shell models, unit slopes, scales with `ϱ_{n+2} ≤ R` and `H_m(n) ≤ H₀`,
`3^{-nq} S^{L,*}_q(m,n;ξ) ≤ C` and `3^{-nq} D^L_q(m,n;ξ) ≤ C`. -/
theorem lllaw1_scale_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R H₀ q : ℝ) (hH₀ : 0 ≤ H₀) (hq : 2 ≤ q) :
    ∃ γ₁ C : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧ 0 ≤ C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ H₀ →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * lagMaxStructureFn M hd hγ q m n ξ ≤
          ENNReal.ofReal C ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * lagDissipationFn M hd hγ q m n ξ ≤
          ENNReal.ofReal C := by
  have hκ : (2 / 3 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨cs, C₀, hcs, -, hC₀, H⟩ := lagMaxStructureFn_fixed_upper d hd cstar hcstar (3 / 4) hκ
  obtain ⟨γR, hγR, hγR32, HR⟩ := H R
  obtain ⟨γT, hγT, hγT32, HT⟩ := ljmpar_exists_threshold (κ := 3 / 4) (csharp := 3 * cs / q)
    (γthr := 1) (Creg := 1) (cloc := 1) (by norm_num) (by positivity) one_pos one_pos one_pos
    0 0 0 0 0 0 0 R
  have hq0 : 0 < q := by linarith
  set A : ℝ := growthExponent d q with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; unfold growthExponent; positivity
  refine ⟨min γR γT, (C₀ * q) ^ q * Real.exp (A * H₀ + C₀ * A * ((1 + R) * H₀)),
    lt_min hγR hγT, (min_le_left _ _).trans hγR32, by positivity, fun γ hγ hγ1 M hM hRot ξ hξ n m hnm hR hH ↦ ?_⟩
  have hγa : γ ≤ γR := hγ1.trans (min_le_left _ _)
  have hγb : γ ≤ γT := hγ1.trans (min_le_right _ _)
  have hT := HT γ hγ.1 hγb
  simp only at hT
  obtain ⟨-, -, h4, -, -, -, h3, -⟩ := hT
  have hh : (1 : ℝ) ≤ (blockLength (3 / 4) γ : ℝ) := by linarith
  have hp : q ≤ cs * (γ * (blockLength (3 / 4) γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq0] at h3
    linarith
  have hR0 : 0 ≤ R := by
    refine le_trans ?_ hR
    have := hγ.1
    have := M.nu_pos
    have := hcstar.1
    unfold molecularRatio
    positivity
  have key := HR γ hγ hγa M hM hRot ξ hξ n m hnm hR q hq hp
  simp only at key
  have hbound : ∀ H' : ℝ, H' ≤ H₀ → ∀ c : ℝ, 0 ≤ c → c ≤ C₀ * q →
      c ^ q * Real.exp (A * H' + C₀ / (blockLength (3 / 4) γ : ℝ) * A * heightError R H') ≤
        (C₀ * q) ^ q * Real.exp (A * H₀ + C₀ * A * ((1 + R) * H₀)) := fun H' hH' c hc0 hc ↦ by
    have h1 : heightError R H' ≤ (1 + R) * H₀ :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hH' (by linarith))
    have hC0h : C₀ / (blockLength (3 / 4) γ : ℝ) ≤ C₀ := div_le_self (by linarith) hh
    have h2 : C₀ / (blockLength (3 / 4) γ : ℝ) * A * heightError R H' ≤ C₀ * A * ((1 + R) * H₀) := by
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0h hA)
        (by positivity)
    refine mul_le_mul (Real.rpow_le_rpow hc0 hc hq0.le)
      (Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left hH' hA) h2)) (Real.exp_pos _).le
      (by positivity)
  obtain ⟨k1, k2⟩ := key
  have hs : Real.sqrt q ≤ q := by
    rw [Real.sqrt_le_left hq0.le]; nlinarith
  refine ⟨k1.trans (ENNReal.ofReal_le_ofReal (hbound _ hH _ (by positivity)
    (mul_le_mul_of_nonneg_left hs (by linarith)))), k2.trans (ENNReal.ofReal_le_ofReal
    (hbound _ hH _ (by positivity) le_rfl))⟩

end LagrangianIntermittency.PathLaw
