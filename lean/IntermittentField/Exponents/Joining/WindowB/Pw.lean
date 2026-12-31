module

public import IntermittentField.Exponents.Joining.Window.Det

/-!
# Joining, Step 1: the pointwise window bound off the bad event (08:211–218)

`exjwin_det` for two shell sequences `ω, ω'` with `a_0(ω) = a_0(ω')` off `Q_*`, for a window of scale `L` and off the event
`{Z > Zb}` of the three variables `Z` (`exjwin_pw`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

theorem exjwin_pw (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (jd : ℕ) :
    ∃ Cdet γdet : ℝ, 0 < Cdet ∧ 0 < γdet ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdet →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (Cδ Zb : ℝ) {n L : ℤ} {e' : Vec d}, e' ≠ 0 → ∀ {p : ℝ}, 0 < p → ∀ (w : Window d), w.rot = 1 →
      w.scale = L → ∀ (x₀ : Vec d) (g : ℤ), 0 ≤ g → n + 2 ≤ L → L ≤ 0 →
      w.carrier ⊆ cube x₀ (L + g + jd) → cube x₀ (L + g + jd + 4) ⊆ cube 0 0 →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ x, x ∉ cube x₀ (L + g + jd) → coeffField M.nu 0 ω x = coeffField M.nu 0 ω' x) →
      ∀ (ξ : Vec d), exjZ M (N := 0) (fun _ ↦ w.centre) L ω ≤ Zb →
      exjZ M (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ (L + g + jd) (exjIdx j)) (L + g + jd - 2) ω ≤ Zb →
      exjZ M (N := 0) (fun _ ↦ x₀) (L + g + jd + 4) ω' ≤ Zb →
      ENNReal.ofReal (windowCellMoment n e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ≤
        ENNReal.ofReal (Cdet * Zb ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2)) ^ p *
          (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w ω *
          ENNReal.ofReal (cubeOscillation (cube x₀ (L + g + jd + 4)) (L + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω')
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω' (cube_isDomain 0 0).2.1) ξ 0)) ^ p) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exjwin_det d hd cstar hcstar jd
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hle M hM hrot Cδ Zb n L e' he p hp w hw hL x₀ g hg hn hs hwQ hU ω ω' hag
    ξ h1 h2 h3 ↦ ?_⟩
  subst hL
  have := H γ hγ hle M hM hrot Cδ he hp w hw x₀ g hg hn hs hwQ hU ω ω' hag ξ Zb h1 h2 h3
  rw [mul_comm (flatObservable _ _ _ _ _ _ _ _ _) _, ← mul_assoc]
  exact this

end IntermittentField
