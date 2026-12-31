module

public import LagrangianIntermittency.Invariance.Resolvent.Compare

/-!
# Lemma 13.1(b) (`l.clt.resolvent`, `e.clt.compare`) for bounded Borel functions

On `Q(U, ε)`, `U = y + □_L`, the powers of `λR_λ` and `λR̄_λ` differ by at most `C_r k λ τ_L ε ‖f‖_∞`
in `L^∞(U)`, for every `f ∈ L^∞(U)`; a bounded Borel function is such an `f` through its class.
`Invariance.Resolvent.llres_compare` is the same bound for continuous `f`, at every point.
-/

public section

open SpontaneousStochasticity SpontaneousStochasticity.Brown
open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Homogenization MeasureTheory
open DivergenceFormProcess.Form Resolvent ZeroTraceSobolev
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Statements

/-- Powers of an operator which preserves the bounded classes preserve them. -/
private theorem memLp_top_pow {d : ℕ} {Q : Set (Vec d)} (T : ScalarL2 Q →L[ℝ] ScalarL2 Q)
    (hT : ∀ g : ScalarL2 Q, MemLp g ∞ (volume.restrict Q) → MemLp (T g) ∞ (volume.restrict Q))
    {f : ScalarL2 Q} (hf : MemLp f ∞ (volume.restrict Q)) (k : ℕ) :
    MemLp ((T ^ k) f) ∞ (volume.restrict Q) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ']
    exact hT _ ih

/-- **Lemma 13.1(b) (`l.clt.resolvent`, `e.clt.compare`)**, for every bounded Borel function. There are
`γ_r, C_A, C_r`, depending on `d, c*` (and on the regularity constant `C_reg` of the event) only, such that
for `γ ≤ γ_r`, every shell model, `ε ∈ (0, 1/4]`, `m ≥ L`, `y ∈ ℝ^d` and `ω ∈ Ω_♮ ∩ Q(y + □_L, ε)`, every
`λ > 0`, every `k` and every `f ∈ L^∞(y + □_L)`, `‖(λR_λ)^k f − (λR̄_λ)^k f‖_{L^∞} ≤ C_r k λ τ_L ε ‖f‖_{L^∞}`.

`R_λ` is the resolvent of the cutoff field `a_m` of `ω` (`viscous_resolvent_eq_coeffField_resolvent`)
and `R̄_λ` that of `-σ̄_L Δ`, both with zero boundary values. The sign `-` is the statement at the
sample `-ω` (`Cutoff.negateCutoffSample`), under the hypothesis `-ω ∈ Q(y + □_L, ε)`. -/
theorem resolvent_power_compare_bounded (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ γr CA Cr : ℝ, 0 < γr ∧ γr ≤ 1 / 32 ∧ 0 < CA ∧ 0 < Cr ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γr →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ (L m : ℤ), L ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω ∈ qEvent M Creg CA L y ε →
    ∀ hω : ω.1 ∈ OmegaReg d γ,
    ∀ (rate : Set.Ioi (0 : ℝ)) (k : ℕ) (f : ScalarL2 (openCube y ((3 : ℝ) ^ L))),
      let μ := volume.restrict (openCube y ((3 : ℝ) ^ L))
      let A := rate.1 • brownianViscousResolvent hγ
        ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hω⟩ y ((3 : ℝ) ^ L)
        ⟨M.nu, M.nu_pos⟩ rate.property.le
      let B := rate.1 • (toL2.comp (brownianDirichlet y ((3 : ℝ) ^ L)
        ⟨(Annealed.sigmaBar M L : ℝ), Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L⟩
        rate.property.le))
      MemLp f ∞ μ →
      MemLp ⇑((A ^ k) f - (B ^ k) f) ∞ μ ∧
        lpNorm ⇑((A ^ k) f - (B ^ k) f) ∞ μ ≤
          Cr * k * rate.1 * exitTimeScale M L * ε * lpNorm f ∞ μ := by
  obtain ⟨γr, CA, Cr, hγr0, hγr, hCA, hCr, hone⟩ :=
    Invariance.Resolvent.llres_oneFactor_qEvent d hd cstar hcstar Creg hCreg
  refine ⟨γr, CA, Cr, hγr0, hγr, hCA, hCr, ?_⟩
  intro γ hγ hγ' M hM ε hε L m hLm y ω hω hreg rate k f μ A B hf
  have hδ : 0 ≤ Cr * rate.1 * exitTimeScale M L * ε := by
    have h1 := hε.1.le
    have h2 : 0 ≤ rate.1 := rate.2.le
    have h3 := (Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L).le
    unfold exitTimeScale
    positivity
  have hA := brownianViscousResolvent_discounted_contract hγ
    ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hreg⟩ y ((3 : ℝ) ^ L)
    ⟨M.nu, M.nu_pos⟩ rate.property
  have hB := brownianDirichlet_discounted_contract y ((3 : ℝ) ^ L)
    ⟨(Annealed.sigmaBar M L : ℝ), Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L⟩
    rate.property
  refine ⟨brownian_memLp_sub _ _ (memLp_top_pow A (fun g hg ↦ (hA g hg).1) hf k)
    (memLp_top_pow B (fun g hg ↦ (hB g hg).1) hf k), ?_⟩
  refine (brownian_contracting_powers A B hδ hA hB
    (hone γ hγ hγ' M hM ε hε L m hLm y ω hω hreg rate) f hf k).trans (le_of_eq ?_)
  ring

end LagrangianIntermittency.Statements
