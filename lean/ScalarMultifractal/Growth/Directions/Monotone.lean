module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Ext.Scale.FaceGe

/-!
# Monotonicity in the depth and the lower bound of the inviscid structure function

For every order `s ≥ 1` the inviscid structure function is nondecreasing in the depth and at least
`(3/4)^s` (Lemma 6.4(a), first two assertions).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Growth

/-- **Monotonicity and lower bound.** There is a threshold `γ0 > 0` such that for every `γ ≤ γ0`,
every model, every order `s ≥ 1` and every unit vector `e'`, the inviscid structure function is
nondecreasing in the depth `N ≥ 2` and at least `(3/4)^s`. -/
theorem exists_inviscidStructureFn_monotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ (N N' : ℤ) (hN : 2 ≤ N) (hN' : N ≤ N'),
          inviscidStructureFn M e' s N hN ≤ inviscidStructureFn M e' s N' (by omega)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          ENNReal.ofReal ((3 / 4 : ℝ) ^ s) ≤ inviscidStructureFn M e' s N hN := by
  obtain ⟨γ1, h1, H1⟩ := exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := scale_face d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot s hs e' he ↦ ⟨?_, ?_⟩⟩
  · intro N N' hN hN'
    induction N', hN' using Int.leInduction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact ih.trans
        (H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he s hs k (by omega))
  · exact (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he s hs).2

end ScalarMultifractal.Growth
