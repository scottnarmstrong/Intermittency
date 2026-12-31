module

public import SpontaneousStochasticity.LocalBlock.GoodBasisFine
public import SpontaneousStochasticity.LocalBlock.GoodCorrectionFine

/-! # One common event for all good-child pairing components -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Common Pairing
open scoped ENNReal

/-- On one common event for all fine indices, every good child admits
the continuous fine representatives needed for the signed expansion.
The bounds are uniform over the chosen Dirichlet potentials and the
harmonic and forced remainders. -/
theorem localBlock_goodChildComponents (d : ℕ) (hd : 2 ≤ d) (cstar Creg : ℝ)
    (hcs : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ A C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < A ∧ 0 < C ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ),
      let s := (effectiveDiffusivity P hP m ν).1
      let β := Creg * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
        (k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (δ E B : ℝ),
        0 ≤ δ → 0 ≤ E → 0 ≤ B → β ≤ 1 / 4 →
        ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
        let j := m + k + 2
        let W := openCube z ((3 : ℝ) ^ j)
        let a : CoeffField d := fun x => ν.1 • (1 : Mat d) +
          (if b then -1 else (1 : ℝ)) • cutoff m
            (Gauge.cutoffSampleOfOmegaReg (by obtain ⟨h, _, _, _, _, _⟩ := hP; exact h.gamma_pos) ⟨ω, hω⟩) x
        ∀ (v : Fin d → H1Function W) (η : H1Function W) (w : H10Function W) (F : Vec d → Vec d),
          (∀ i, isDirichletCellPotential W a (basisVec i) (v i)) →
          IsDivFormWeakSolutionOn a W η 0 → IsDivFormWeakSolutionOn a W w.toH1Function F →
          ContinuousOn F (closure W) →
          (3 : ℝ) ^ (-(m + k)) * normalizedL2On W η.toFun ≤ E →
          ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn W (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
          ∀ l ∈ localBlock_fineNeighbors m k z,
            let y : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
            let V := openCube y ((3 : ℝ) ^ (m + 1))
            (∀ i, ∃ v' : H1Function V, v'.grad = (v i).grad ∧ ContinuousOn v'.toFun (closure V) ∧
              IsDivFormWeakSolutionOn a V v' 0 ∧
              holderPairNorm m β s V v'.toFun 0 ≤ ENNReal.ofReal (A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)))) ∧
            ContinuousOn F (closure V) ∧
            ∃ η' w' : H1Function V, η'.grad = η.grad ∧ w'.grad = w.grad ∧
              ContinuousOn η'.toFun (closure V) ∧ ContinuousOn w'.toFun (closure V) ∧
              IsDivFormWeakSolutionOn a V η' 0 ∧ IsDivFormWeakSolutionOn a V w' F ∧
              holderPairNorm m β s V η'.toFun 0 + holderPairNorm m β s V w'.toFun F ≤
                ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * (E + B)) := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨gA, A, hgA, hgA₁, hA, HA⟩ := localBlock_goodBasisFine d hd cstar Creg hcs hreg
  obtain ⟨gC, C, hgC, _, hC, HC⟩ := localBlock_goodCorrectionFine d cstar Creg hcs hreg
  refine ⟨min gA gC, A, C, lt_min hgA hgC, (min_le_left _ _).trans hgA₁, hA, hC, ?_⟩
  intro γ hγ hsmall P hP ν m s β
  filter_upwards [ae_all_iff.2 (HA hγ (hsmall.trans (min_le_left _ _)) hP ν m),
    ae_all_iff.2 (HC hγ (hsmall.trans (min_le_right _ _)) hP ν m)] with ω hA' hC'
  intro hω k hk z b δ E B hδ hE hB hβ hgood j W a v η w F hv hη hw hF hηVal hFSize l hl y V
  have hn (i : Fin d) : ‖HilbertVec.ofVec (basisVec i)‖ = 1 := by
    have hh : ‖HilbertVec.ofVec (basisVec i)‖ ^ 2 = 1 := by
      rw [HilbertVec.norm_sq_eq_vecDot]
      exact vecNormSq_basisVec i
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow _).symm)
  have hU := localBlock_fineNeighbor_window_subset m k hk z y ((localBlock_mem_fineNeighbors _ _ _ _).1 hl)
  have hVU : V ⊆ openCube y ((3 : ℝ) ^ (m + 2)) := by
    dsimp only [V]
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  exact ⟨fun i => hA' l hω k hk z b δ hδ hl hgood (basisVec i) (v i) (hn i) (hv i),
    hF.mono (closure_mono (hVU.trans hU)),
    hC' l hω k hk z b δ E B hE hB hβ hl hgood η w F hη hw hF hηVal hFSize⟩

end SpontaneousStochasticity.LocalBlock
