module

public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Perturb.InterfaceProof
import SpontaneousStochasticity.Shell.Actions

/-! # Moments of the unperturbed Hölder prefactor -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Perturb
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

/-- The factor in the zero-perturbation Hölder estimate has its depth
moment at each translated center. The instances in
sections/05-contraction.tex:339 and :346 use orders 15 and 8. -/
theorem exists_reinsertion_cutoff_depth_moment (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) (Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (p : ℝ),
        1 ≤ p → γ ≤ (4 * p) ^ (-(2 : ℤ)) →
        let β := Creg * Real.sqrt γ
        let Z := fun ω => ENNReal.ofReal ((3 : ℝ) ^
          (β * ((skewPerturbationDepth hP ν Creg m (ShellField.translateSequence z ω)).toNat : ℝ)))
        MemLp Z (ENNReal.ofReal p) P.toMeasure ∧
          eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨γ₀, C, hγ₀, h32, hβ, hC, HC⟩ :=
    SpontaneousStochasticity.Perturb.skewPerturbationDepthTailStmt_holds d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hγ₀, h32, hβ, hC, ?_⟩
  intro γ hγ hsmall P hP m ν z p hp hpow β Z
  let Z₀ := fun ω => (3 : ℝ) ^ (β * ((skewPerturbationDepth hP ν Creg m ω).toNat : ℝ))
  obtain ⟨_, _, _, hbound⟩ := HC γ hγ hsmall P hP m ν
  have hn : eLpNorm Z₀ (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C :=
    hbound p hp hpow
  have hm : MemLp Z₀ (ENNReal.ofReal p) P.toMeasure := memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top)
  let F := ENNReal.ofReal ∘ Z₀
  have hF : AEStronglyMeasurable F P.toMeasure := hm.aemeasurable.ennreal_ofReal.aestronglyMeasurable
  have hFn : eLpNorm F (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C := by
    refine (eLpNorm_mono_enorm (g := Z₀) hF (fun ω => ?_)).trans hn
    simp only [F, Function.comp_apply, enorm_eq_self, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hLp : MemLp F (ENNReal.ofReal p) P.toMeasure := memLp_iff.mpr (hFn.trans_lt ENNReal.ofReal_lt_top)
  have hshift := Shell.measurePreserving_translate hP z
  change MemLp (F ∘ ShellField.translateSequence z) (ENNReal.ofReal p) P.toMeasure ∧
    eLpNorm (F ∘ ShellField.translateSequence z) (ENNReal.ofReal p) P.toMeasure ≤ _
  exact ⟨hLp.comp_measurePreserving hshift,
    (eLpNorm_comp_measurePreserving (g := F) (p := ENNReal.ofReal p) hF hshift).le.trans hFn⟩

end SpontaneousStochasticity.Reinsert
