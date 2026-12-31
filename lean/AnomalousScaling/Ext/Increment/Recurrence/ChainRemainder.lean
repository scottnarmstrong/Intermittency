module

public import AnomalousScaling.Ext.Increment.Recurrence.ChainVector
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.TwoLevel.Defs.Config
import AnomalousScaling.Ext.Increment.Recurrence.SecondRemainder
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.SecondOrder.Chain1.Transport
import AnomalousScaling.SecondOrder.Crude.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Translate

/-!
# The defects of the increments along the chain

AZ, Proposition 14.18, Step 2 (iii) (`sections/14-increments.tex:252-275`): the defect
`v_{s+2} - (1 + T)ᵗ v_{s+1} - Σᵗ v_s` of the increment vectors of the chain is the second remainder
of the increments in parent-centred coordinates, and has `p`-th moments at most `(C p γ)^p 𝒟(L_s)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted AnomalousScaling.SecondOrder
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {n : ℤ} {r : ℝ} {e' : Vec d}

/-- The defect `v_{s+2} - (1 + T)ᵗ v_{s+1} - Σᵗ v_s` of the increment vectors at three consecutive
levels of the chain. -/
@[expose] noncomputable def incrementChainDefect (M : ABKModel d) {k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Vec d :=
  incrementChain M (hs.1.trans (hs.2.1.trans hs.2.2)) ϑ hr he' y ω -
      matVecMul (matTranspose (1 + soFresh M (hs.1.trans hs.2.1) hs.2.2 y ω))
        (incrementChain M (hs.1.trans hs.2.1) ϑ hr he' y ω) -
      matVecMul (matTranspose (so_chain_slope M hs y ω))
        (incrementChain M hs.1 ϑ hr he' y ω)

/-- The defect of the vectors of the chain is `𝐫^w` in parent-centred coordinates. -/
private theorem incrementChain_defect_eq (hd : 2 ≤ d) (M : ABKModel d) {k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    incrementChainDefect M hs ϑ hr he' y ω =
      incrementRemW M hs (so_chain_pair n k₀ k l hs y) (so_chain_cell n k₀ k l hs y) ϑ hr he'
        (envPull 1 (latticePt n (soCentre n l y)) ω) := by
  let x := soCentre n l y
  let i := so_chain_pair n k₀ k l hs y
  let z := so_chain_cell n k₀ k l hs y
  let η := envPull 1 (latticePt n x) ω
  have hx : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ x j := soCentre_dvd n l y
  have hx' {t : ℤ} (ht : t ≤ l) (j : Fin d) : (3 : ℤ) ^ (t - 2 - n).toNat ∣ x j :=
    (pow_dvd_pow 3 (by omega)).trans (hx j)
  have hy : x + z.1 = y := add_sub_cancel x y
  have h1 := incrementChain_translate ϑ hr he' hd M (hs.1.trans (hs.2.1.trans hs.2.2)) hx z.1 ω
  have h2 := incrementChain_translate ϑ hr he' hd M (hs.1.trans hs.2.1) (hx' hs.2.2) z.1 ω
  have h3 := incrementChain_translate ϑ hr he' hd M hs.1 (hx' (hs.2.1.trans hs.2.2)) z.1 ω
  have h4 := soFresh_translate M (hs.1.trans hs.2.1) hs.2.2 hx z.1 ω
  rw [hy] at h1 h2 h3 h4
  have h0 : soCentre n l z.1 = 0 :=
    soCentre_eq (x := 0) (hs.1.trans (hs.2.1.trans hs.2.2)) (fun _ ↦ dvd_zero _)
      ((sub_zero z.1).symm ▸ sub_soCentre_mem (hs.1.trans (hs.2.1.trans hs.2.2)) y)
  have hc := (so_chain_grandchild_centres (l := l) hs i z).2.1
  have hfresh : ∀ (u u₁ w w₁ : Fin d → ℤ) (_ : u = u₁) (_ : w = w₁) h h₁,
      freshMatrix M (latticePt n u) l (l - k).toNat (cube (latticePt n w) (k - 2)) h η =
        freshMatrix M (latticePt n u₁) l (l - k).toNat (cube (latticePt n w₁) (k - 2)) h₁ η := by
    rintro u _ w _ rfl rfl h h₁
    rfl
  have h5 : soFresh M (hs.1.trans hs.2.1) hs.2.2 z.1 η = blockFresh M hs i η :=
    hfresh _ _ _ _ h0 hc _ _
  rw [incrementChainDefect, h1, h2, h3, h4, h5, so_chain_slope_eq, incrementRemW, incrementParent_eq_chain,
    incrementChild_eq_chain, incrementGrand_eq_chain ϑ hr he' M hs]

/-- The defects are measurable for the completed σ-algebra. -/
theorem incrementChainDefect_measurable (hd : 2 ≤ d) (M : ABKModel d) (hrot : IsRotationInvariant M)
    {k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) (y : Fin d → ℤ) :
    Measurable[completedSigma M] (incrementChainDefect M hs ϑ hr he' y) := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  rw [funext (incrementChain_defect_eq hd M hs ϑ hr he' y)]
  exact (so_measurable_completed M (incrementRemW_aemeasurable hd M hs _ _ ϑ hr he')).comp
    (so_measurePreserving_completed M hrot _).measurable

variable (d) in
/-- **The defects of the increments along the chain**: at a scale `k₀ = m_a` of a residue where
`𝒟` is almost monotone, for a weight `X` of the shells above
`k₀` and any window of scale `k₀`. -/
theorem exists_increment_chain_defect_le (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) (J₀ Nstar : ℕ)
    (hNstar : 1 ≤ Nstar) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat)
      (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
      {e' : Vec d} (he' : vecNorm e' = 1),
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ →
    ∀ (k₀ k l : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l) (a : ℕ),
      k₀ = residueScale n (blockLength κ M.gamma) res a →
      𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨k₀, hs.order.1⟩ →
      (∀ u : ℕ, u ≤ a → 𝒟 ⟨residueScale n (blockLength κ M.gamma) res u,
        residueScale_ge_base n _ res u⟩ ≤ 2 * 𝒟 ⟨k₀, hs.order.1⟩) →
      ∀ (m : ℤ) (i : pairIndex d n k₀ k m) (X : (ℤ → ShellField d) → ℝ≥0∞),
      Measurable[sigmaGT M k₀] X →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg _ fun y : pairCells d n k₀ i.1 ↦
        vecNorm (incrementChainDefect M hs.order ϑ hr he' y.1 ω) ^ p) ∂completedLaw M ≤
        (ENNReal.ofReal (C * p * γ) * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M)) ^ p *
          𝒟 ⟨k₀, hs.order.1⟩ := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_increment_remW_weighted_le d hd hcstar hκ J₀ Nstar hNstar
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hp M hM hrot n res ϑ r hr e' he' 𝒟 hhalf k₀ k l hs a hk₀ hD hmono m i X hX
  have hXc := hX.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioi k₀))) le_rfl
  let x := latticePt n (soCentre n l i.1.2)
  refine (so_lintegral_translate_of_vectors M hrot hs.order i
    (R := fun j z ↦ incrementRemW M hs.order j z ϑ hr he')
    (incrementChain_defect_eq hd M hs.order ϑ hr he')
    (fun j z ↦ incrementRemW_aemeasurable hd M hs.order j z ϑ hr he') p X hXc).trans_le ?_
  refine (H hp M hM hrot n res ϑ hr he' hhalf k₀ k l hs a hk₀ hD hmono _
    (fun ω ↦ X (envPull 1 (-x) ω)) (hX.comp (so_envPull_measurable_sigmaGT M hrot k₀ (-x)))).trans_eq ?_
  rw [show (fun ω ↦ X (envPull 1 (-x) ω)) = X ∘ envPull 1 (-x) from rfl,
    eLpNorm_comp_measurePreserving hXc.aestronglyMeasurable
      (so_measurePreserving_completed M hrot (-x))]

end AnomalousScaling
