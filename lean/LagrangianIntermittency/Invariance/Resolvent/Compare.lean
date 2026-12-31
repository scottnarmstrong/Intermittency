module

public import LagrangianIntermittency.Invariance.Resolvent.Powers
public import LagrangianIntermittency.Invariance.Resolvent.OneFactor
public import LagrangianIntermittency.Invariance.Resolvent.Zero
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Gridholder.ABK

/-!
# Lemma 13.1(b): the resolvent comparison (10:31–35; `e.clt.compare`)

On `ω ∈ Q(y + □_L, ε)` the `k`th powers of `λ` times the viscous resolvent of the cutoff diffusion
(SS's `gaussianViscousCubeDiscountedResolvent` for the sample `ω^{(m)}`) and of `λ` times the Brownian resolvent
with diffusivity `σ̄_L` (`brownianCubeDiscountedResolvent`) differ by at most `C_r k λ τ_L ε ‖f‖`
at every point of the cube. Proof: `llres_zero` (the case `λ = 0` from ABK26 (5.13)), `llres_oneFactor`
(resolvent identity and contraction, `4 C₀ λ τ ε‖f‖`; on the event: `llres_oneFactor_qEvent`), `llres_powers_le` (telescoping, `k` factors).
-/

public section

open SpontaneousStochasticity SpontaneousStochasticity.Brown
open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Homogenization MeasureTheory
open AnomalousScaling
open DivergenceFormProcess.Form Resolvent ZeroTraceSobolev
open scoped BoundedContinuousFunction ENNReal

namespace LagrangianIntermittency.Invariance.Resolvent

/-- **One factor of the resolvent comparison** (Lemma 13.1(b), `k = 1`), on an axis cube `y + □_L`,
sign `+`, for every `f ∈ L²` with a bounded class: `‖λR_λ f − λR̄_λ f‖_∞ ≤ C_r λ τ_L ε ‖f‖_∞` on
`Q(y + □_L, ε)`. Constants `γ_r, C_A, C_r` depend on `d, c*, C_reg` only. -/
theorem llres_oneFactor_qEvent (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ γr CA Cr : ℝ, 0 < γr ∧ γr ≤ 1 / 32 ∧ 0 < CA ∧ 0 < Cr ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γr →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ (L m : ℤ), L ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω ∈ qEvent M Creg CA L y ε →
    ∀ hω : ω.1 ∈ OmegaReg d γ,
    ∀ (rate : Set.Ioi (0 : ℝ)) (f : ScalarL2 (openCube y ((3 : ℝ) ^ L))),
      let μ := volume.restrict (openCube y ((3 : ℝ) ^ L))
      MemLp f ∞ μ →
      lpNorm ⇑((rate.1 • brownianViscousResolvent hγ
            ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hω⟩ y ((3 : ℝ) ^ L)
            ⟨M.nu, M.nu_pos⟩ rate.property.le) f -
          (rate.1 • (toL2.comp (brownianDirichlet y ((3 : ℝ) ^ L)
            ⟨(Annealed.sigmaBar M L : ℝ), Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L⟩
            rate.property.le))) f) ∞ μ ≤
        Cr * rate.1 * exitTimeScale M L * ε * lpNorm f ∞ μ := by
  obtain ⟨C1, hC1, hNewton⟩ := brownian_newton_divergence d hd
  obtain ⟨γ0, CA, hγ0, hCA, hzero⟩ := llres_zero d cstar hcstar Creg hCreg
  set F := Real.sqrt (Real.sqrt d) with hF
  have hF0 : 0 < F := Real.sqrt_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d)))
  refine ⟨min (1 / 32) γ0, CA, 4 * C1 * F * CA, lt_min (by norm_num) hγ0, min_le_left _ _, hCA,
    by positivity, ?_⟩
  intro γ hγ hγr M hM ε hε L m hLm y ω hω hreg rate f μ hf
  have hsig : (0 : ℝ) < (Annealed.sigmaBar M L : ℝ) :=
    Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L
  have hE : 0 ≤ CA * ε * F := by have := hε.1; positivity
  refine (llres_oneFactor hγ ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hreg⟩ y L
    ⟨M.nu, M.nu_pos⟩ ⟨(Annealed.sigmaBar M L : ℝ), hsig⟩ (CA * ε * F) hE C1 hC1 hNewton
    (fun g K hK hgK u v hu hv => hzero γ hγ (hγr.trans (min_le_right _ _)) M hM ε hε L m hLm y ω hω
      hreg _ (Gridholder.gridholder_cubeSetAt_eq_openCube y L) g K hK hgK u v hu hv) rate f
      hf).trans (le_of_eq ?_)
  rw [exitTimeScale, ← zpow_natCast, ← zpow_mul, mul_comm L, Nat.cast_ofNat]
  ring

/-- **Lemma 13.1(b), the resolvent comparison (`e.clt.compare`), on an axis cube `y + □_L`, sign `+`.**
Constants `γ_r, C_A, C_r` depend on `d, c*, C_reg` only. -/
theorem llres_compare (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ γr CA Cr : ℝ, 0 < γr ∧ γr ≤ 1 / 32 ∧ 0 < CA ∧ 0 < Cr ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γr →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ (L m : ℤ), L ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω ∈ qEvent M Creg CA L y ε →
    ∀ hω : ω.1 ∈ OmegaReg d γ,
    ∀ (rate : Set.Ioi (0 : ℝ)) (k : ℕ) (f : openCube y ((3 : ℝ) ^ L) →ᵇ ℝ)
      (x : openCube y ((3 : ℝ) ^ L)),
      let hr : (0 : ℝ) < (3 : ℝ) ^ L := zpow_pos (by norm_num) L
      let A := Gauss.gaussianViscousCubeDiscountedResolvent hd hγ
        ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hω⟩ ⟨M.nu, M.nu_pos⟩ y hr rate
      let B := Brown.brownianCubeDiscountedResolvent hd y hr
        ⟨(Annealed.sigmaBar M L : ℝ), Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L⟩ rate
      |A^[k] f x - B^[k] f x| ≤ Cr * k * rate.1 * exitTimeScale M L * ε * ‖f‖ := by
  obtain ⟨γr, CA, Cr, hγr0, hγr, hCA, hCr, hone⟩ :=
    llres_oneFactor_qEvent d hd cstar hcstar Creg hCreg
  refine ⟨γr, CA, Cr, hγr0, hγr, hCA, hCr, ?_⟩
  intro γ hγ hγ' M hM ε hε L m hLm y ω hω hreg rate k f x hr A B
  have hsig : (0 : ℝ) < (Annealed.sigmaBar M L : ℝ) :=
    Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L
  have hδ : 0 ≤ Cr * rate.1 * exitTimeScale M L * ε := by
    have h1 := hε.1.le
    have h2 : 0 ≤ rate.1 := rate.2.le
    unfold exitTimeScale
    positivity
  refine (llres_powers_le hd hγ ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hreg⟩
    ⟨M.nu, M.nu_pos⟩ ⟨(Annealed.sigmaBar M L : ℝ), hsig⟩ y hr rate hδ
    (hone γ hγ hγ' M hM ε hε L m hLm y ω hω hreg rate) k f x).trans (le_of_eq ?_)
  ring

end LagrangianIntermittency.Invariance.Resolvent
