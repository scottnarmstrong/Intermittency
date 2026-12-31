module

public import SpontaneousStochasticity.Interfaces.Event

/-! # Killed occupation and null-set occupation on the selected events -/

public section

namespace SpontaneousStochasticity.Interfaces.Occupation

open DivergenceFormProcess.Form Filter Homogenization MarkovProcess MeasureTheory Resolvent TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open SpontaneousStochasticity.CutoffRegularity
open Event Gridselect
open scoped ENNReal NNReal Topology

/-- The positive-viscosity operator on real L², specified by its Sobolev resolvent
(`sections/03-model.tex:180–188`). -/
@[expose] def isViscousKilledOperator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (M : ℕ+) (lam : ℝ) (hlam : 0 ≤ lam) (nu : {r : ℝ // 0 < r})
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d))) : Prop :=
  ∀ f, R f = ZeroTraceSobolev.toL2
    (killedResolvent hg j 0 ((3 : ℝ) ^ (M : ℕ)) nu.property hlam f)

/-- The statement of `e.killed.identification` (`sections/02-ideas.tex:204–208`). The uniform limit is the
killed occupation. -/
@[expose] def killedIdentificationStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
    ∀ (j : A) (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
    ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
      (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
      ∀ u, isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u →
        u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
            ∂(L j x).toMeasure

/-- The statement of `p.occupation.modulus`(i) (`sections/02-ideas.tex:204–208`). The killed resolvent
identity in part (i). -/
@[expose] def occupationModulusIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d)),
    ∀ (Acc Astar : Set (ShellSequence d)) (hA : Astar ⊆ OmegaReg d gamma)
      (L : Astar → Vec d → PathLaw d), selectedOnEvent hd hg hA L →
      Closed.isClosedCubeEvent hd hg P Acc → Astar ⊆ Acc →
    ∀ (j : Astar) (x : Vec d) (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
      ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
        (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
        ∃! u, isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
          ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u ∧
          u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
            ∂(L j x).toMeasure

/-- The statement of `p.occupation.modulus` (null on occupation) (`sections/08-limit.tex:195–201`). Discounted
occupation of every Borel null set vanishes under the standing smallness threshold
(`sections/01-introduction.tex:44–48`). -/
@[expose] noncomputable def occupationModulusNullOnOccupationStmt : Prop := by
  classical
  exact
    ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
      ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
        ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1),
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (C1 Creg : ℝ) (kC : ℕ), 0 < Creg → Creg * Real.sqrt gamma ≤ 1 / 4 →
          ∀ (V : OmegaReg d gamma → {r : ℝ // 0 < r} → Vec d → PathLaw d),
            (∀ j nu, IsViscousPathFamily hg j nu (V j nu)) →
          ∀ (Acc Asel : Set (ShellSequence d)),
            Closed.isClosedCubeEvent hd hg P Acc → Asel ⊆ Acc →
          ∀ holderEvents : ℕ+ → ℕ+ → Set (ShellSequence d),
            (∀ M l, isOccupationHolderEvent hg P hP Creg C1 kC M l (holderEvents M l)) →
            let X := fun (M l : ℕ+) => literalCutoffDepth hP (Cellprob.cellDyadicViscosity l.val)
              C1 (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
            let Aocc := omegaOcc gamma Asel X holderEvents
            ∀ (hSel : Asel ⊆ OmegaReg d gamma)
              (L : Asel → Vec d → PathLaw d), IsInviscidLimitFamily P V Asel hSel L →
            ∀ (j : Aocc) (x : Vec d) (Z : Set (Vec d)), MeasurableSet Z → volume Z = 0 →
              (∫⁻ w, (∫⁻ t in Set.Ici (0 : ℝ),
                  ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
                  ∂(L ⟨j.1, Set.mem_of_mem_inter_left j.2⟩ x).toMeasure) = 0

end SpontaneousStochasticity.Interfaces.Occupation
