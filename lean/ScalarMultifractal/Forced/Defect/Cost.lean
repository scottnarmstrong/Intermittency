module

public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
import SpontaneousStochasticity.Cellprob.CostFactorMoment
import SpontaneousStochasticity.Cellprob.FactorMeasurable

/-!
# The cost factor of the cells: a bound for every cell, and tightness

`sections/14-forced.tex:51` (proof of Lemma 13.1(b)). The printed random constant `R_ν` is SS's
`cellCostFactor hγ j Q ν η`, the least constant `≥ 1` with `|𝐬_*^{-1}(R)| ≤ R_ν 3^{-(γ+η)n}` on all
the cells `R` of `Q`, for both signs of the stream. Its moments are bounded uniformly in `ν > 0`, so
the family is tight.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open SpontaneousStochasticity SpontaneousStochasticity.Cellprob
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ}

/-- A finite bound of the cost factor is a bound of the coarse-grained matrix on every cell. -/
theorem exists_cell_bound_of_cellCostFactor_le {K : ℝ≥0∞} (hK : K < ⊤) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
      (Q : Homogenization.TriadicCube d)
      (ν : {v : ℝ // 0 < v}) (η : ℝ), cellCostFactor hγ j Q ν η ≤ K →
      ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (Cellpair.anchoredCellCoeff hγ j (cubeDomain R) ν false)) ≤
            B * cubeScaleFactor R ^ (-(γ + η)) := by
  refine ⟨max 1 K.toReal, le_max_left _ _, fun hγ j Q ν η h n R hR ↦ ?_⟩
  have hr : 0 < cubeScaleFactor R ^ (γ + η) :=
    Real.rpow_pos_of_pos (by unfold cubeScaleFactor; positivity) _
  have h1 := (le_iSup₂_of_le (f := fun (D : CellIndex Q) (s : Bool) ↦
    ENNReal.ofReal (cubeScaleFactor D.2.1 ^ (γ + η) *
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain D.2.1)
      (Cellpair.anchoredCellCoeff hγ j (cubeDomain D.2.1) ν s)))) ⟨n, R, hR⟩ false le_rfl).trans
    (le_sup_right.trans h)
  rw [Real.rpow_neg (by unfold cubeScaleFactor; positivity), ← div_eq_mul_inv, le_div_iff₀' hr]
  exact ((ENNReal.ofReal_le_iff_le_toReal hK.ne).1 h1).trans (le_max_right _ _)

/-- **The cost factors are tight in `ν > 0`**: for every cube and every exponent increment `η > 0`,
the probability of `cellCostFactor > A` is at most `ε` for one finite `A` and all `ν > 0`. -/
theorem cellCostFactor_tight (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
      ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
      ∀ (Q : Homogenization.TriadicCube d) (η : ℝ), 0 < η → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ ν : {v : ℝ // 0 < v},
          Measure.comap Subtype.val P.toMeasure {j : OmegaReg d γ | A < cellCostFactor hγ j Q ν η} ≤
            ε := by
  obtain ⟨γ0, h0, hs, hm⟩ := cellCostFactor_moment d hd cstar hcstar
  refine ⟨γ0, h0, hs, fun γ hγ hγ0 P hP Q η hη ε hε ↦ ?_⟩
  -- an exponent `p ≥ 1` with `d < η p`
  obtain ⟨p, hp1, hp⟩ : ∃ p : ℝ, 1 ≤ p ∧ (d : ℝ) < η * p :=
    ⟨max 1 (d / η + 1), le_max_left _ _, by
      rw [← div_lt_iff₀' hη]; exact (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hp0 : 0 < p := one_pos.trans_le hp1
  obtain ⟨C, hC, hmom⟩ := hm γ hγ.1 hγ0 p hp1
  set D : ℝ≥0∞ := 1 + C * ∑' n : ℕ, ENNReal.ofReal
    ((3 : ℝ) ^ (d * n : ℕ) * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (η * p)) with hD
  have hDtop : D < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hC (cellCost_weightedDepth_tsum_lt_top Q hp)⟩
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, ENNReal.zero_lt_top, fun ν ↦ le_top⟩
  have hquot : D / ε < ⊤ := ENNReal.div_lt_top hDtop.ne hε.ne'
  refine ⟨(D / ε) ^ p⁻¹, ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hp0.le) hquot.ne, fun ν ↦ ?_⟩
  have hD0 : D / ε ≠ 0 := (ENNReal.div_pos (one_pos.trans_le le_self_add).ne' hεt).ne'
  have hmeas := (measurable_cellCostFactor hγ Q ν η).pow_const p
  calc _ ≤ Measure.comap Subtype.val P.toMeasure {j : OmegaReg d γ | D / ε ≤
         cellCostFactor hγ j Q ν η ^ p} :=
        measure_mono fun j hj ↦ ((ENNReal.rpow_inv_le_iff hp0).1 (le_of_lt hj))
    _ ≤ (∫⁻ j, cellCostFactor hγ j Q ν η ^ p ∂Measure.comap Subtype.val P.toMeasure) / (D / ε) :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hD0 hquot.ne
    _ ≤ D / (D / ε) := by gcongr; exact hmom P hP Q ν η hp
    _ ≤ ε := by
        rw [ENNReal.div_le_iff hD0 hquot.ne, ENNReal.mul_div_cancel hε.ne' hεt]

end ScalarMultifractal.Forced
