module

public import LagrangianIntermittency.InviscidRes.Semigroup.Main

/-! # The resolvent of the inviscid diffusion is defined on all of `L²(G)`

The sign-invariant event `A` of `lrsemi_event` has probability one, the path transitions of
`inviscidDiffusion` at `ω ∈ A` form an `L²(G)` semigroup (`lrsemi_semigroup`), and the resolvent
equation `L_G u = λu - f` has exactly one solution (`lrsemi_existsUnique`) (`01-statements.tex:338`,
`01-statements.tex:345`). -/

public section

open MeasureTheory Homogenization MarkovProcess MarkovProcess.Semigroup TopologicalSpace
open SpontaneousStochasticity

namespace LagrangianIntermittency.InviscidRes

noncomputable section

/-- `01-statements.tex:338`, `01-statements.tex:345`: for `γ ≤ γSS` and `P` a shell law, almost
surely, for `G = ℝ^d` and every triadic cube, every `λ > 0` and every `f ∈ L²(G)`, `L_G u = λu - f`
has exactly one solution. -/
theorem lrres_existsUnique (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
          HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) := by
  obtain ⟨γSS, h0, h1, h⟩ := lrsemi_event d hd cstar hcstar
  refine ⟨γSS, h0, h1, fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨A, hA, hsign, hmeas, hP1, hlim⟩ := h γ hγ hle P hP
  have hlaw : ∀ ω (hω : ω ∈ A),
      IsInviscidLaw hd hγ ⟨ω, hA hω⟩ (inviscidDiffusion hd hγ ω) := fun ω hω ↦
    lrsemi_isInviscidLaw_of_viscous hd hγ
      (V := Viscous.livePathLawFor hd hγ ⟨ω, hA hω⟩)
      (Viscous.livePathLawFor_isViscousPathFamily hd hγ _) (hlim.2.2.2 ⟨ω, hω⟩)
  have hAae : ∀ᵐ ω ∂P.toMeasure, ω ∈ A :=
    ae_iff.2 ((prob_compl_eq_zero_iff hmeas).2 hP1)
  filter_upwards [hAae] with ω hω G hG lam hlam f
  obtain ⟨S, hS⟩ := lrsemi_semigroup hd hγ hA hsign hlaw hω G hG
  exact (lrsemi_existsUnique hd hγ G S hS lam hlam f).1

end

end LagrangianIntermittency.InviscidRes
