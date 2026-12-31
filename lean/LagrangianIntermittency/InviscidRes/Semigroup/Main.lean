module

public import LagrangianIntermittency.InviscidRes.Semigroup.Event
public import LagrangianIntermittency.Frozen.inviscidResolvent_eq
public import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Killedgraph.Laplace
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Credit.Discharge2.Killedgraph
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1

/-! # The `L²` semigroups of the inviscid diffusion and its resolvent

On a sign-invariant set `A` of samples at which `inviscidDiffusion` is an inviscid law
(`IsInviscidLaw`), the path transitions of `inviscidDiffusion` form a strongly continuous
contraction semigroup on `L²(G)` for `G = ℝ^d` and for every triadic cube `G` (SS10:361–375:
`killedL2SemigroupExistsUniqueStmt_holds_disch2`, `killedgraph_selected_wholeSpace_cond`). The
generator relation `HasPathGeneratorValue … u (λ • u - f)` has exactly one solution, the Laplace
resolvent of that semigroup (`01-statements.tex:338`, `01-statements.tex:345`). -/

public section

open MeasureTheory Homogenization MarkovProcess MarkovProcess.Semigroup TopologicalSpace
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- On a sign-invariant set `A` of samples at which `inviscidDiffusion` is an inviscid law, the
`L²(G)` path transitions of `inviscidDiffusion` form a strongly continuous contraction
semigroup, for `G` the whole space or a triadic cube (SS10:361–375). -/
theorem lrsemi_semigroup (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ) (hsign : SignInvariant A)
    (hlaw : ∀ ω (hω : ω ∈ A), IsInviscidLaw hd hγ ⟨ω, hA hω⟩ (inviscidDiffusion hd hγ ω))
    {ω : ShellSequence d} (hω : ω ∈ A) (G : Opens (Vec d))
    (hG : G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) :
    ∃ S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
      ∀ f, IsL2PathOrbit (inviscidDiffusion hd hγ ω) G f (fun t ↦ S t f) := by
  have hcompact : ∀ j : A, Markov.selectedCompactUniform hd hγ ⟨j.1, hA j.2⟩
      (inviscidDiffusion hd hγ j.1) :=
    fun j ↦ lrsemi_selectedCompactUniform hd hγ (hlaw j.1 j.2)
  rcases hG with rfl | ⟨M, rfl⟩
  · obtain ⟨S, hS, -⟩ := Killedgraph.killedgraph_selected_wholeSpace_cond
      Invariance.dissInvarianceIiStmt_holds hd hγ hA (fun j ↦ inviscidDiffusion hd hγ j.1) hsign
      hcompact ⟨ω, hω⟩
    exact ⟨S, fun f ↦ (hS f).1⟩
  · have hsel : Event.selectedOnEvent hd hγ hA (fun j ↦ inviscidDiffusion hd hγ j.1) :=
      fun j ↦ lrsemi_isSelectedPathLaw hd hγ (hcompact j)
    have hcur : ω ∈ Oplimit.omegaCur γ (fun _ ↦ Set.univ) Set.univ A Set.univ :=
      ⟨⟨⟨⟨hA hω, Set.mem_iInter.2 fun _ ↦ Set.mem_univ _⟩, Set.mem_univ _⟩, hω⟩, Set.mem_univ _⟩
    obtain ⟨S, hS, -⟩ := Killedgraph.killedL2SemigroupExistsUniqueStmt_holds_disch2 d hd γ hγ
      (fun _ ↦ Set.univ) Set.univ A Set.univ hA (fun j ↦ inviscidDiffusion hd hγ j.1) hsign hsel
      hcompact ⟨ω, hω⟩ hcur false M
    exact ⟨Killedgraph.killedgraphSemigroupBundle hS, fun f ↦ (hS.2.2.2 f).2⟩

/-- The resolvent equation `L_G u = λu - f` of the inviscid diffusion has exactly one solution, and
`inviscidResolvent` is the Laplace resolvent of any `L²(G)` semigroup of its path transitions
(`01-statements.tex:338`, `01-statements.tex:345`). -/
theorem lrsemi_existsUnique (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {ω : ShellSequence d} (G : Opens (Vec d))
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (G : Set (Vec d)))))
    (hS : ∀ f, IsL2PathOrbit (inviscidDiffusion hd hγ ω) G f (fun t ↦ S t f))
    (lam : ℝ) (hlam : 0 < lam) (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) :
    (∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
      HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f)) ∧
    inviscidResolvent hd hγ ω G lam f = S.resolvent ⟨lam, hlam⟩ f := by
  have hiff := fun u ↦ Killedgraph.killedgraph_resolvent_iff S hS ⟨lam, hlam⟩ f u
  have hex : ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
      HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) :=
    ⟨S.resolvent ⟨lam, hlam⟩ f, (hiff _).2 rfl, fun u hu ↦ (hiff u).1 hu⟩
  exact ⟨hex, inviscidResolvent_eq hd hγ ω G lam f hex ((hiff _).2 rfl)⟩

end

end LagrangianIntermittency.InviscidRes
