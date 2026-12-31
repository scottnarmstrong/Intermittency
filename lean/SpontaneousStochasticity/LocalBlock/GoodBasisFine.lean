module

public import SpontaneousStochasticity.LocalBlock.GoodBasisData
public import SpontaneousStochasticity.LocalBlock.GoodFineHolder
import SpontaneousStochasticity.LocalBlock.GoodFineTests
import SpontaneousStochasticity.LocalBlock.ChildEnergyRestriction
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The uniform fine pair norm for the basis potentials -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Common Interfaces.Dirmean Pairing
open scoped ENNReal

/-- On the child good event, every basis potential has fine pair norm at
most (C3^{dk/2}). The statement is uniform over signed potentials and
child centers on the common regularity event of the fixed fine window. -/
theorem localBlock_goodBasisFine (d : ℕ) (hd : 2 ≤ d) (cstar Creg : ℝ)
    (hcs : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ), γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (l : Fin d → ℤ),
        let s := (effectiveDiffusivity P hP m ν).1
        let β := Creg * Real.sqrt γ
        let y : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
        let V := openCube y ((3 : ℝ) ^ (m + 1))
        ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
          (k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (δ : ℝ), 0 ≤ δ →
          l ∈ localBlock_fineNeighbors m k z →
          ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
          let Q := openCube z ((3 : ℝ) ^ (m + k + 2))
          let A : CoeffField d := fun x => ν.1 • (1 : Mat d) +
            (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩) x
          ∀ (e : Vec d) (w : H1Function Q), ‖HilbertVec.ofVec e‖ = 1 →
            isDirichletCellPotential Q A e w →
            ∃ r : H1Function V, r.grad = w.grad ∧ ContinuousOn r.toFun (closure V) ∧
              IsDivFormWeakSolutionOn A V r 0 ∧
              holderPairNorm m β s V r.toFun 0 ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨_, _, hBasis⟩ := localBlock_goodBasisData d hd
  obtain ⟨γ₀, C, hg₀, hg₁, hC, HH⟩ := localBlock_goodFineHolder d cstar Creg hcs hreg
  refine ⟨γ₀, C * Real.sqrt 40, hg₀, hg₁, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m l s β y V
  let U := openCube y ((3 : ℝ) ^ (m + 2))
  filter_upwards [HH hγ hsmall hP ν m y] with ω hh
  intro hω k hk z b δ hδ hl hgood Q A e w he hw
  obtain ⟨hL, hD⟩ := localBlock_goodChild_fineTests hP hγ ν ⟨ω, hω⟩ Creg δ 40 m k hk z hgood l hl
  have hU : U ⊆ Q :=
    localBlock_fineNeighbor_window_subset m k hk z y ((localBlock_mem_fineNeighbors m k z l).mp hl)
  let hDom := Resolvent.killed_openCube_domain y ((3 : ℝ) ^ (m + 2))
  let wU := w.restrict hDom.isOpen hU
  have hwU := isDivFormWeakSolutionOn_restrict hDom.isOpen hU hw.2
  have hB := (hBasis hP hγ ν ⟨ω, hω⟩ m k hk z b Creg δ hδ hgood e w he hw).1
  let D := (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hE := (localBlock_childEnergyRestriction m k z y ν.1 s hU w).trans
    (mul_le_mul_of_nonneg_left hB hD₀)
  have hZero : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
    unfold pairingHolderSeminormOn
    simp
  have hCont : ContinuousOn (0 : Vec d → Vec d) (closure U) := continuous_zero.continuousOn
  obtain ⟨r, hr, hCr, hWeak, hNorm⟩ := hh hω hL hD b 0 wU (D * Real.sqrt 40) 0
    (mul_nonneg hD₀ (Real.sqrt_nonneg _)) le_rfl hwU hCont hE (by rw [hZero, mul_zero]; exact bot_le)
  refine ⟨r, hr, hCr, hWeak, hNorm.trans_eq ?_⟩
  rw [add_zero]
  dsimp only [D]
  congr 1
  ring

end SpontaneousStochasticity.LocalBlock
