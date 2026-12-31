module

public import LagrangianIntermittency.InviscidRes.Viscous.Local
public import LagrangianIntermittency.InviscidRes.Viscous.Approx
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The viscous resolvents on interior subcubes (SS10:461–463, SS10:510)

`lrvisc_local` is Step 1 of the proof of SS Prop. 2.16 in the form used in `HolderViscous` and
`Holder`. At a sample `ω` of the event of `lrsemi_event` (and of SS's closed-cube event `Acc`), for
`G = ℝ^d` or a triadic cube and a bounded `f ∈ L²(G)`, the viscous unit resolvents `v_ν` converge to
the solution `u` of `L_G u = u − f` in `L²(G)`; they satisfy `‖v_ν‖_∞ ≤ ‖f‖_∞`; and on every open
cube `y + □_m ⊆ G` they are `H¹` weak solutions of `−∇·((ν + k)∇v_ν) = ∇·g` with a divergence datum
`g` of half-Hölder seminorm `≤ C 3^{m/2} ‖f‖_∞`, `C = C(d)`. -/

public section

open SpontaneousStochasticity SpontaneousStochasticity.Holdercut Filter Homogenization MeasureTheory
  Set TopologicalSpace Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Interfaces.Closed SpontaneousStochasticity.Interfaces.Killedgraph
open scoped Distributions Topology ENNReal

namespace LagrangianIntermittency.InviscidRes

noncomputable section

/-- An `L^∞` function is bounded a.e. by the real part of its essential supremum. -/
theorem lrvisc_ae_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g ⊤ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hx
  have := ENNReal.toReal_mono hg.eLpNorm_lt_top.ne hx
  rwa [toReal_enorm, Real.norm_eq_abs] at this

/-- **`lrvisc_local`** (SS10:461–463, SS10:510). Constants first: `C = C(d)`. Let `ω` lie in the
locally uniform inviscid-limit locus `A` of `inviscidDiffusion` and in the closed-cube event `Acc`.
For `G = ℝ^d` or a triadic cube, `f ∈ L²(G) ∩ L^∞` and `u` with `L_G u = 1 • u − f`, there are
`v_ν` with: (a) `v_ν → u` in `L²(G)`; (b) `|v_ν| ≤ ‖f‖_∞` a.e. on `G`; (c) on every `y + □_m` with
closure in `G`, `v_ν = U` a.e. for an `H¹` weak solution `U` of `−∇·((ν + k_ω)∇U) = ∇·g`, with
`[g]_{C^{0,1/2}(y + □_m)} ≤ C 3^{m/2} ‖f‖_∞` (`holdercutDataSeminorm`). -/
theorem lrvisc_local (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
      (P : ProbabilityMeasure (ShellSequence d)) {A Acc : Set (ShellSequence d)}
      (hA : A ⊆ OmegaReg d γ),
      IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA
        (fun j ↦ inviscidDiffusion hd hγ j.1) →
      isClosedCubeEvent hd hγ P Acc → SignInvariant Acc →
      ∀ {ω : ShellSequence d} (hω : ω ∈ A), ω ∈ Acc →
      ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ f u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))) →
        HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u ((1 : ℝ) • u - f) →
      ∃ v : {ν : ℝ // 0 < ν} → Vec d → ℝ,
        Tendsto (fun ν : {ν : ℝ // 0 < ν} ↦
            eLpNorm (v ν - ⇑u) 2 (volume.restrict (G : Set (Vec d))))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
        (∀ ν, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)),
          |v ν x| ≤ (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal) ∧
        ∀ (ν : {ν : ℝ // 0 < ν}) (y : Vec d) (m : ℤ),
          closure (openCube y ((3 : ℝ) ^ m)) ⊆ (G : Set (Vec d)) →
          ∃ (U : H1Function (openCube y ((3 : ℝ) ^ m))) (g : Vec d → Vec d),
            U.toFun =ᵐ[volume.restrict (openCube y ((3 : ℝ) ^ m))] v ν ∧
            IsDivFormWeakSolutionOn
              (fun x ↦ ν.1 • (1 : Mat d) + anchoredStream hγ ⟨ω, hA hω⟩ x)
              (openCube y ((3 : ℝ) ^ m)) U g ∧
            holdercutDataSeminorm (openCube y ((3 : ℝ) ^ m)) g ≤ ENNReal.ofReal
              (C * (3 : ℝ) ^ ((m : ℝ) / 2) *
                (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal) := by
  obtain ⟨C, hC, hsub⟩ := lrvisc_subcube hd
  refine ⟨C, hC, fun {γ} hγ P {A Acc} hA hL hAcc hAccSign {ω} hω hωAcc G hG f u hf hu ↦ ?_⟩
  obtain ⟨v, w, hlim, hv⟩ := lrvisc_approx hd hγ P hA hL hAcc hAccSign hω hωAcc G hG f u hf hu
  have hfb := lrvisc_ae_le_eLpNorm_top hf
  have hvb ν := (lrvisc_ae_le_eLpNorm_top (hv ν).2.2.1).mono fun x hx ↦ hx.trans (hv ν).2.2.2
  refine ⟨fun ν ↦ ⇑(v ν), ?_, fun ν ↦ hvb ν, fun ν y m hQ ↦ ?_⟩
  · -- (a) `L²` convergence
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
    have h2 : Tendsto (fun ν : Ioi (0 : ℝ) ↦ ENNReal.ofReal ‖v ν - u‖)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlim
    refine h2.congr fun ν ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  · -- (c) the subcube data
    obtain ⟨U, g, hUv, hdiv, hhol⟩ := hsub hγ ⟨ω, hA hω⟩ G ν.2 (w ν) (⇑(v ν)) (⇑f)
      ENNReal.toReal_nonneg (Lp.memLp _) (Lp.memLp _) (hvb ν) hfb
      ((w ν).coeFn_toScalarL2.symm.trans (by rw [(hv ν).1])) (hv ν).2.1 y m
      (subset_closure.trans hQ)
    exact ⟨U, g, hUv, hdiv, hhol⟩

end

end LagrangianIntermittency.InviscidRes
