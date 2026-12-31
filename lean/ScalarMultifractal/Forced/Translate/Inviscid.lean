module

public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Translate.Resolvent
import SpontaneousStochasticity.Shell.Actions

/-!
# The forced scalar of a translated sample

`sections/14-forced.tex:120-130` (the cubes `x_U + □_{m'}` of Lemma 13.5 are moved to the origin):
almost surely the inviscid resolvent `θ` of the load `f(· + z)` for the sample `j(· + z)` is
`θ(· + z)`. This is the limit `ν ↓ 0` (Lemma 13.1(a)) of the same identity for `θ^ν`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform LagrangianIntermittency
open scoped Topology

namespace ScalarMultifractal.Forced

/-- **Moving the cube, for `θ`.** Almost surely, for all `λ > 0` and `f ∈ C₀ ∩ L²`, the inviscid
resolvent of the sample `ω(· + z)` and the load `f(· + z)` is the translate of the inviscid
resolvent of `ω` and `f`. -/
theorem ae_inviscidResolvent_translate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ z : Vec d,
    ∀ᵐ ω ∂P.toMeasure, ∀ (lam : ℝ), 0 < lam → ∀ (f : Vec d → ℝ), Continuous f →
      Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ (hf : MemLp f 2 volume) (hf' : MemLp (fun x ↦ f (x + z)) 2 volume),
      ∀ᵐ x, inviscidResolvent hd hγ (ShellField.translateSequence z ω) ⊤ lam
        (MemLp.toLp _ (hf'.restrict _)) x =
        inviscidResolvent hd hγ ω ⊤ lam (MemLp.toLp f (hf.restrict _)) (x + z) := by
  obtain ⟨γ0, h0, h1, h⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  refine ⟨γ0, h0, h1, fun γ hγ hle P hP z ↦ ?_⟩
  have hae := h γ hγ hle P hP
  filter_upwards [hae, (Shell.measurePreserving_translate hP z).quasiMeasurePreserving.ae hae]
    with ω ⟨hω, H⟩ ⟨hω', H'⟩ lam hlam f hfc hf0 hf hf'
  have hq := (measurePreserving_add_right (volume : Measure (Vec d)) z).quasiMeasurePreserving
  obtain ⟨θ, v, -, hθ, -, hv, hvθ, -⟩ := H lam hlam f hfc hf0 hf
  obtain ⟨θ', v', -, hθ', -, hv', hvθ', -⟩ := H' lam hlam (fun x ↦ f (x + z))
    (hfc.comp (continuous_add_const z))
    (hf0.comp (Homeomorph.addRight z).isClosedEmbedding.tendsto_cocompact) hf'
  have hload : ∀ᵐ x, MemLp.toLp _ (hf'.restrict Set.univ) x = MemLp.toLp f (hf.restrict Set.univ)
    (x + z) := by
    have h1 := MemLp.coeFn_toLp (hf.restrict Set.univ)
    have h2 := MemLp.coeFn_toLp (hf'.restrict Set.univ)
    simp only [Measure.restrict_univ] at h1 h2
    filter_upwards [h2, hq.ae h1] with x hx hx' using hx.trans hx'.symm
  have hvv (ν : {v : ℝ // 0 < v}) (x : Vec d) : v' ν x = v ν (x + z) := by
    obtain ⟨u, hu, -⟩ := existsUnique_viscousResolvent hd hγ ⟨ω, hω⟩ ν hlam
      (MemLp.toLp f (hf.restrict _))
    obtain ⟨u', hu', -⟩ := existsUnique_viscousResolvent hd hγ ⟨_, hω'⟩ ν hlam
      (MemLp.toLp _ (hf'.restrict _))
    have h := (viscousResolvent_translate_ae hd hγ ⟨ω, hω⟩ ν hlam z hload hω' hu hu').1
    refine congrFun
      (Continuous.ae_eq_iff_eq volume (hv' ν).1 ((hv ν).1.comp (continuous_add_const z)) |>.1 ?_) x
    filter_upwards [h, (hv' ν).2.2 u' hu', hq.ae ((hv ν).2.2 u hu)] with x h1 h2 h3
    exact h2.symm.trans (h1.trans h3)
  have hθθ (x : Vec d) : θ' x = θ (x + z) := by
    have h1 := (hvθ'.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ x)
    have h2 := (hvθ.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ (x + z))
    exact tendsto_nhds_unique h1 (h2.congr' (eventually_mem_nhdsWithin.mono fun ν hν ↦
      (hvv ⟨ν, hν⟩ x).symm))
  filter_upwards [hθ', hq.ae hθ] with x h1 h2
  rw [← h1, ← h2, hθθ]

end ScalarMultifractal.Forced
