module

public import LagrangianIntermittency.Decay.Low.Frequencies
import LagrangianIntermittency.Decay.Fourier.Plancherel
import SpontaneousStochasticity.Viscous.Exist.Representative

/-!
# The mean square of `P_{t_*} g` for one sample (Proposition 4.8, Step 6)

`sections/12-decay.tex:82`: `e.decay.reduce` on the three frequency ranges `|μ| ≤ R₁/t_*`
(`e.decay.low`), `R₁/t_* < |μ| ≤ Λ` and `Λ < |μ|`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) (ω : ℤ → ShellField d)
  {ρ χ₀ : ℝ → ℝ} {g : Vec d → ℝ} {C T R₁ Λ H : ℝ}

/-- `‖P_{t_*} g‖² ≤ (2 + 8R₁/π) ‖g − g_ρ‖² + (4/π) ∫_{−R₁}^{R₁} ‖I_ϑ‖² dϑ + (2/π) (M + H)`, where
`M` is `t_*⁻¹ ∫ ‖ŵ‖²` over the frequencies `R₁/t_* < |μ| ≤ Λ` and `H` bounds the same quantity over
`|μ| > Λ`. -/
theorem lldec_pointwise (M : ABKModel d) (z : Vec d) {r : ℝ} (hω : ω ∈ OmegaReg d γ) (hr : 0 < r)
    (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (hmid : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), χ₀ t = 1) (hT : 0 < T) (hR : 0 ≤ R₁)
    (hH : T⁻¹ * (∫ μ in {μ : ℝ | Λ < |μ|}, ∫ x in openCube z r,
      ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T))
        μ x‖ ^ 2) ≤ H) :
    ∫ x in openCube z r,
        killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) T.toNNReal g x ^ 2 ≤
      (2 + 8 * R₁ / Real.pi) * (∫ x in openCube z r,
          (g x - lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g 0 x) ^ 2) +
        4 / Real.pi * (∫ ϑ in Set.Icc (-R₁) R₁, ∫ x in openCube z r,
          ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) χ₀ T g ϑ x‖ ^ 2) +
        2 / Real.pi * (T⁻¹ * (∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ Λ}, ∫ x in openCube z r,
          ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T))
            μ x‖ ^ 2) + H) := by
  have hQd := Viscous.viscousCube_domain z r
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hred := lldec1b_reduce hd hγ m ω M z hω hr hg hC hρ hρc hρs hρ0 hρ1 hs h0 h1 hmid hT
  have hlow := (lldec3_low hd hγ m ω M z hω hr hg hC hρ hρc hρs hρ0 hρ1 hs h0 h1 hT hR).2
  have hF := (lldec1b_plancherel hd hγ ⟨M.nu, M.nu_pos⟩ m ω hQd.isOpen hg hC hρ hρc hρ0 hρ1 hs
    h0 h1 hT hfin).1
  set F : ℝ → ℝ := fun μ ↦ ∫ x in openCube z r,
    ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2
    with hFdef
  have hF0 (μ : ℝ) : 0 ≤ F μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsplit : ∫ μ, F μ ≤ (∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), F μ) +
      (∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ Λ}, F μ) + ∫ μ in {μ : ℝ | Λ < |μ|}, F μ := by
    have hcover : Set.Icc (-(R₁ / T)) (R₁ / T) ∪ {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ Λ} ∪
        {μ : ℝ | Λ < |μ|} = Set.univ := by
      refine Set.eq_univ_of_forall fun μ ↦ ?_
      rcases le_or_gt |μ| (R₁ / T) with h | h
      · exact Or.inl (Or.inl (abs_le.1 h))
      · rcases le_or_gt |μ| Λ with h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr h'
    have hu (A B : Set ℝ) : ∫ μ in A ∪ B, F μ ≤ (∫ μ in A, F μ) + ∫ μ in B, F μ := by
      have h := integral_mono_measure (Measure.restrict_union_le A B) (ae_of_all _ hF0)
        (hF.integrableOn.integrable.add_measure hF.integrableOn)
      rwa [integral_add_measure hF.integrableOn hF.integrableOn] at h
    rw [← setIntegral_univ, ← hcover]
    exact (hu _ _).trans (add_le_add (hu _ _) le_rfl)
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 hT.le
  have hall := mul_le_mul_of_nonneg_left hsplit hTi
  rw [mul_add, mul_add] at hall
  have h2 := mul_le_mul_of_nonneg_left (hall.trans (add_le_add (add_le_add hlow le_rfl) hH))
    (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
  have e : 2 / (Real.pi * T) * ∫ μ, F μ = 2 / Real.pi * (T⁻¹ * ∫ μ, F μ) := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_div]
  change _ ≤ _ + 2 / (Real.pi * T) * ∫ μ, F μ at hred
  rw [e] at hred
  refine hred.trans ((add_le_add le_rfl h2).trans_eq ?_)
  ring

end LagrangianIntermittency.Decay
