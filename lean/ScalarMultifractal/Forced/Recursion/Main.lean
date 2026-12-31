module

public import ScalarMultifractal.Forced.Recursion.Contraction
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Quenched.Cells
import ScalarMultifractal.Forced.Recursion.Truncated
import ScalarMultifractal.Forced.Resolvent.Basic

/-! # The recursion with a source (Proposition 13.6(c), (e.fo.rec))

Source: `sections/14-forced.tex:243-253`. Let `I₀ = z + □_{-2}`, `N = K M_b + 2`, and let `E_good`
be the good leaves of Section 5.4 for the cell `I₀`. For the energies `y_P = ⨍_P ν|∇θ^ν|²` of the
viscous resolvent, `⨍_{P ∈ C_{-N}(I₀)} 1_{E_good}(P) y_P^q ≤ 2 (2ρ^{1-δ_b})^{K-2} e^{C_Ξ κ̄^{2q}}
(y_{I₀}^q + A₀ (1 + κ̄^{2q}))`. The recursion holds for the shells up to every scale `K₁ ≥ 0` with
the same constants, and at fixed `ν` the resolvents converge as `K₁ → ∞`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField LagrangianIntermittency
open ScalarMultifractal.WeightedRecursion
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `y_Q` is a continuous function of the gradient in `L²(ℝ^d)`. -/
theorem tendsto_cellDissipation {ι : Type*} {l : Filter ι} (ν : ℝ)
    {v : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    {v₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))} (hv : Tendsto v l (𝓝 v₀))
    (Q : Set (Vec d)) :
    Tendsto (fun i ↦ cellDissipation ν (v i) Q) l (𝓝 (cellDissipation ν v₀ Q)) := by
  have he (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
      cellDissipation ν g Q = (volume Q).toReal⁻¹ * (ν * ∫ x in Q, ‖g x‖ ^ 2) := by
    refine congrArg (_ * ·)
      ((integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_const_mul ν _))
    exact congrArg (ν * ·) (vecNorm_sq_eq_vecNormSq _).symm
  simp only [he]
  exact ((tendsto_setIntegral_norm_sq_of_tendsto_L2 hv Q).const_mul ν).const_mul _

private theorem tendsto_cellAvg {ι : Type*} {l : Filter ι} {S : Set (Fin d → ℤ)} (hS : S.Finite)
    {F : ι → (Fin d → ℤ) → ℝ} {F₀ : (Fin d → ℤ) → ℝ} (h : ∀ y, Tendsto (fun i ↦ F i y) l (𝓝 (F₀ y)))
      :
    Tendsto (fun i ↦ cellAvg S fun y ↦ F i y) l (𝓝 (cellAvg S fun y ↦ F₀ y)) := by
  rw [quenched_cellAvg_eq hS, funext fun i ↦ quenched_cellAvg_eq hS (F i)]
  exact (tendsto_finsetSum _ fun y _ ↦ h y).div_const _

open Classical in
/-- **(e.fo.rec), the recursion with a source.** For every regular sample for which `κ̄` converges,
for the viscous resolvent of the field with all shells. The conditions on `b`, `ε₂`, `Λ` are
(P2)-(P4) of Section 5.4; that on `γ` is the one of the source; that on the block depth `M` is
`2 e^ϖ ≤ 3^{qM}`, in place of `(2-γ) q M log 3 ≥ Λ + log 4`. Only `ϱ_{2-N}(ν) ≤ 1` is used. -/
theorem forced_recursion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (k : ℕ) (εs Cexc Ccmp S γ₀ : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Ccmp ∧
      0 ≤ S ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε ε₂ q Λ : ℝ), ε ∈ Set.Ioo 0 (1 / 4) → k + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs →
      Cexc * b * ε₂ ≤ 1 →
      q ∈ Set.Ioo 0 1 → 0 ≤ Λ → Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤
        ε / 10 * decayExponent d Λ q →
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-decayExponent d Λ q) →
      ε₂ ^ (2 * q) ≤ Real.exp (-decayExponent d Λ q) →
      4 * ((3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4)) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ Mdep : ℕ, 2 * Real.exp (decayExponent d Λ q) ≤ (3 : ℝ) ^ (q * Mdep) →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u → (∀ᵐ x, |f x| ≤ c) →
    ∀ (z : Fin d → ℤ) (K : ℕ), 4 ≤ K →
    let N : ℤ := 2 + K * (Mdep + b + 2 : ℕ)
    molecularRatio M.nu γ cstar (2 - N) ≤ 1 → HasFarShellSum γ z ω →
    (cellAvg (cellIndex d (-N) (-2)) fun y ↦
      if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep 2 z K (latticePt (-2) z + latticePt (-N) y) ω then
        cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q else 0) ≤
      2 * (2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10)) ^ (K - 2) *
        Real.exp (shellConstant d b Λ q * farShellSum γ z ω ^ (2 * q)) *
        (cellDissipation M.nu u.2 (cube (latticePt (-2) z) (-2)) ^ q +
          sourceConstant d Ccmp ε₂ q S c * (1 + farShellSum γ z ω ^ (2 * q))) := by
  obtain ⟨k, εs, Cexc, Ccmp, S, γ₀, hk, hεs, hCexc, hCcmp, hS, hγ₀, H⟩ :=
    forced_recursion_truncateShells d hd hcstar
  refine ⟨k, εs, Cexc, Ccmp, S, γ₀, hk, hεs, hCexc, hCcmp, hS, hγ₀, ?_⟩
  intro γ M hM hγ0 b ε ε₂ q Λ hε hb hε₂ hsmall hq hΛ hP2 hP3 hP4 hP7 Mdep hdepth hγ ω hω lam c hlam
    hc f u hu hf
    z K hK N hmol hfar
  choose w hw _ using fun K₁ : ℤ ↦ existsUnique_viscousResolvent hd hγ
    ⟨truncateShells K₁ ω, truncateShells_mem_omegaReg K₁ hω⟩ ⟨M.nu, M.nu_pos⟩ hlam f
  have hlim : Tendsto (fun K₁ ↦ (w K₁).2) atTop (𝓝 u.2) := (continuous_snd.tendsto u).comp
    (tendsto_viscousResolvent_truncateShells hd hγ hω ⟨M.nu, M.nu_pos⟩ hlam f u hu w hw)
  have hy (Q : Set (Vec d)) : Tendsto (fun K₁ ↦ cellDissipation M.nu (w K₁).2 Q ^ q) atTop
      (𝓝 (cellDissipation M.nu u.2 Q ^ q)) :=
    (tendsto_cellDissipation M.nu hlim Q).rpow_const (.inr hq.1.le)
  have hle (K₁ : ℤ) (hK₁ : 0 ≤ K₁) := H M hM hγ0 b ε ε₂ q Λ hε hb hε₂ hsmall hq hΛ hP2 hP3 hP4 hP7
    Mdep hdepth hγ hω
    hlam hc K₁ hK₁ f (w K₁) (hw K₁) hf z K hK hmol (farShellSum γ z ω)
      (windowShellSum_le_farShellSum hfar K₁)
  refine le_of_tendsto_of_tendsto (b := atTop) (tendsto_cellAvg (finite_cellIndex d (-N) (-2))
    (F := fun K₁ y ↦ if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep 2 z K (latticePt (-2) z +
      latticePt (-N) y) ω then
      cellDissipation M.nu (w K₁).2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q else 0)
    (F₀ := fun y ↦ if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep 2 z K (latticePt (-2) z +
      latticePt (-N) y) ω then
      cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q else 0) fun y ↦
        ?_)
    (((hy _).add_const _).const_mul _) ((eventually_ge_atTop 0).mono hle)
  split_ifs
  · exact hy _
  · exact tendsto_const_nhds

end ScalarMultifractal.Forced
