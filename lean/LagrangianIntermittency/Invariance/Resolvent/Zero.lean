module

public import LagrangianIntermittency.ABK5.Package.Holder
public import LagrangianIntermittency.ABK5.Package.Carrier
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import SpontaneousStochasticity.ABKHomogenization.Forcing
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Resolvent.Weak

/-!
# Lemma 13.1(b), the case `λ = 0` (`e.clt.zero`, 10:31–34)

For a divergence load `g` which is half-Hölder on the cube `U = y + □_L`, the `H¹₀(U)` solutions `u` of
`-∇·(νI + anchored stream)∇u = ∇·g` and `v` of `-σ̄_L Δv = ∇·g` differ in `L^∞` by at most
`C₀ ε τ_L 3^{L/2}[g]` on the event `Q(U, ε)` (ABK26 (5.13), `liabk5_sup_comparison`). The two carriers are
joined by `coeffField_eq_anchoredStream_truncateShells` (the constant skew `K` drops out) and
`liabk5_isDirichletSolutionAt_coeffField`.
-/

public section

open SpontaneousStochasticity MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Invariance.Resolvent

variable {d : ℕ}

/-- **(e.clt.zero) for the anchored viscous problem.** Constants `γ₀, C_A` depend on `d, c*, C_reg` only.
On `ω ∈ Q(y + □_L, ε)`, for the cube `Q = cubeSetAt y L` (stated for any set equal to it, to transport
`H¹₀` carriers; use `Gridholder.gridholder_cubeSetAt_eq_openCube` for `openCube y (3^L)`), a load `∇·g` with
`|g(x) − g(x')| ≤ K |x − x'|^{1/2}` has `H¹₀` solutions `u` (anchored viscous field of `ω^{(m)}`, `m ≥ L`) and
`v` (`σ̄_L Δ`) with `3^{-L}‖u − v‖_{L^∞} ≤ C_A ε √√d σ̄_L^{-1} 3^{L/2} K` (the constant `√√d` converts
Euclidean to product norms). -/
theorem llres_zero (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ γ0 CA : ℝ, 0 < γ0 ∧ 0 < CA ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ (L m : ℤ), L ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω ∈ qEvent M Creg CA L y ε →
    ∀ hω : ω.1 ∈ OmegaReg d γ, ∀ Q : Set (Vec d), cubeSetAt y L = Q →
    ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
      (∀ x ∈ Q, ∀ x' ∈ Q, vecNorm (g x - g x') ≤ K * Real.sqrt (vecNorm (x - x'))) →
    ∀ u v : H10Function Q,
      IsDivFormWeakSolutionOn (fun x => M.nu • (1 : Mat d) +
        anchoredStream hγ ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hω⟩ x) Q
        u.toH1Function g →
      IsDivFormWeakSolutionOn (fun _ => (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) Q v.toH1Function g →
      ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ))) *
          eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x) ⊤ (volume.restrict Q) ≤
        ENNReal.ofReal (CA * ε * Real.sqrt (Real.sqrt d) * (Annealed.sigmaBar M L : ℝ)⁻¹ *
          (3 : ℝ) ^ ((L : ℝ) / 2) * K) := by
  obtain ⟨γ0, CA, hγ0, hCA, hcmp⟩ := liabk5_sup_comparison d cstar hcstar Creg hCreg
  refine ⟨γ0, CA, hγ0, hCA, ?_⟩
  intro γ hγ hγγ0 M hM ε hε L m hLm y ω hω hreg Q hQ g K hK hgK u v hu hv
  subst hQ
  obtain ⟨hMγ, hMc⟩ := liabk5_isShellModel hM
  set F := Real.sqrt (Real.sqrt d) with hF
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have h3 : (0 : ℝ) < (3 : ℝ) ^ ((L : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h3' : (3 : ℝ) ^ (-(L : ℝ)) = ((3 : ℝ) ^ L)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_intCast]
  have hsig : (0 : ℝ) < (Annealed.sigmaBar M L : ℝ) :=
    Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M L
  have h33 : (3 : ℝ) ^ ((L : ℝ) / 2) * (3 : ℝ) ^ ((L : ℝ) / 2) = (3 : ℝ) ^ L := by
    rw [← Real.rpow_add (by norm_num), show (L : ℝ) / 2 + (L : ℝ) / 2 = (L : ℝ) by ring,
      Real.rpow_intCast]
  -- the Hölder datum
  set Λ := F * K / (3 : ℝ) ^ ((L : ℝ) / 2) with hΛ
  have hΛ0 : 0 ≤ Λ := div_nonneg (mul_nonneg hF0 hK) h3.le
  have hΛ' : Λ * Real.rpow 3 ((L : ℝ) / 2) = F * K := by
    show Λ * (3 : ℝ) ^ ((L : ℝ) / 2) = _
    rw [hΛ, div_mul_cancel₀ _ h3.ne']
  have hH : holderSeminormOn (cubeSetAt y L) (1 / 2) g ≤
      ENNReal.ofReal (Λ * Real.rpow 3 ((L : ℝ) / 2)) := by
    rw [hΛ']
    exact (holderSeminormOn_le_ofReal_iff (mul_nonneg hF0 hK)).2
      (SpontaneousStochasticity.ABKHomogenization.abk_halfHolderBound_of_euclidean hK hgK)
  -- the two Dirichlet problems
  have huD : IsDirichletSolutionAt (Cutoff.coefficientCutoff M.nu m ω).toCoeffField y L u.toH1Function g := by
    rw [← liabk5_isDirichletSolutionAt_coeffField]
    refine ⟨⟨u, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    obtain ⟨K₀, hK₀, hcoeff⟩ := coeffField_eq_anchoredStream_truncateShells hγ M.nu m (ω := ω.1) hreg
    have : (coeffField M.nu m ω.1).toCoeffField =
        fun x => (M.nu • (1 : Mat d) + anchoredStream hγ
          ⟨truncateShells m ω.1, truncateShells_mem_omegaReg m hreg⟩ x) + K₀ := funext hcoeff
    rw [this]
    exact Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_add_const_of_skew hK₀ hu
  have hvD : IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) y L
      v.toH1Function g := ⟨⟨v, fun _ => rfl, fun _ => rfl⟩, hv⟩
  have hb := hcmp M hMc (hMγ ▸ hγγ0) ε hε L y g Λ hH hΛ0 ω hω m hLm u.toH1Function v.toH1Function
    huD hvD
  have hbpos : 0 ≤ (3 : ℝ) ^ (-(L : ℝ)) := Real.rpow_nonneg (by norm_num) _
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ENNReal.ofReal_mul hbpos]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [h3', exitTimeScale, hΛ, ← h33]
  have hh : (3 : ℝ) ^ ((L : ℝ) / 2) ≠ 0 := h3.ne'
  have hs : (Annealed.sigmaBar M L : ℝ) ≠ 0 := hsig.ne'
  field_simp

end LagrangianIntermittency.Invariance.Resolvent
