module

public import MatrixChaos.Common.Ito.Exist.StratU
import MatrixChaos.Common.Ito.Exist.Finite
import MatrixChaos.Common.Euler.Defs.Driver
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The orthogonal part of the Stratonovich error

`sections/06-pf-brownian.tex:21`. The sum `∑_j U_j Π_j` of the centred parts against the past
products is an orthogonal sum (`itoEx_energy_sum_le`), of energy at most `c₁ t/N`, uniformly in the
refinement `K`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

theorem measurable_itoU {m : MeasurableSpace Ω} (hh : ℝ) (t : ℝ≥0) (N K j : ℕ)
    (hD : Measurable[m] (itoInc B t N j)) (hQ : Measurable[m] (itoBlock B t N K j)) :
    Measurable[m] (itoU B hh t N K j) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have : MeasurableSMul ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSMul ℝ (Fin d → Fin d → ℝ))
  unfold itoU
  exact ((hD.const_smul ((1 / 2 : ℝ) * (itoA hh t N j - itoA hh t N (j + 1)))).add
    (((hD.mul hD).sub measurable_const).const_smul ((1 / 2 : ℝ) * itoA hh t N (j + 1)))).sub
    (((hQ.sub measurable_const).sub hD).const_smul (itoA hh t N (j + 1)))

/-- **Orthogonality bound.** `E|∑_j U_j Π_j|² ≤ c₁ t / N`, uniformly in the refinement. -/
theorem itoStrat_orth [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) {hh : ℝ}
    (hΔ : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ i k,
      ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
        ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k))
    {t : ℝ≥0} (ht : 0 < t) (htΛ : t ≤ Λ) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ {N K : ℕ}, 0 < N → 0 < K →
      |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1 →
      (∀ a b, MemLp (fun ω => (∑ j ∈ range N, itoU B hh t N K j ω * itoProd B t N K j ω) a b) 2 P) ∧
        energy P (fun ω => ∑ j ∈ range N, itoU B hh t N K j ω * itoProd B t N K j ω) ≤
          c₁ * ((t / N : ℝ≥0) : ℝ) := by
  obtain ⟨cU, hcU, hU⟩ := itoU_estimates h hΔ ht htΛ
  refine ⟨cU * (d * Real.exp (varianceRate d C₀ * Λ)) * t, by positivity, ?_⟩
  intro N K hN hK hx
  have hsΛ (j : ℕ) (hj : j ≤ N) : itoTime t N j ≤ Λ := (itoTime_le hN hj).trans htΛ
  have hpr (j : ℕ) (hj : j < N) := itoProd_estimates h ht htΛ hN hK hj.le
  have hG := itoEx_energy_sum_le (P := P) (N := N)
    (Pa := fun j => itoPast B (itoTime t N j)) (Fu := fun j => itoFuture B Λ (itoTime t N j))
    (U := itoU B hh t N K) (W := fun j => itoProd B t N K j)
    (fun j hj => ((IndepFun_iff_Indep _ _ _).1 (h.indepFun_past_future (hsΛ j hj.le))).symm)
    (fun j hj => measurable_itoU hh t N K j (measurable_itoInc_future t N j htΛ hj)
      (measurable_itoBlock_future t N K j htΛ hj))
    (fun j _ => measurable_itoProd_past t N K j le_rfl)
    (fun i j hij hj => by
      have h1 : itoTime t N (i + 1) ≤ itoTime t N j := itoTime_mono hij
      exact measurable_itoU hh t N K i (measurable_itoInc_past t N i h1)
        (measurable_itoBlock_past t N K i h1))
    (fun i j hij _ => measurable_itoProd_past t N K i (itoTime_mono hij.le))
    (fun j hj => (hU hN hK hx j hj).1)
    (fun j hj => (hpr j hj).1)
    (fun j hj => (hU hN hK hx j hj).2.1)
  refine ⟨hG.1, hG.2.trans ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNδ : (N : ℝ) * ((t / N : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  calc ∑ j ∈ range N, energy P (itoU B hh t N K j) * energy P (itoProd B t N K j)
      ≤ ∑ _j ∈ range N, (cU * ((t / N : ℝ≥0) : ℝ) ^ 2) *
          (d * Real.exp (varianceRate d C₀ * Λ)) := by
        refine sum_le_sum fun j hj => ?_
        exact mul_le_mul ((hU hN hK hx j (mem_range.1 hj)).2.2) ((hpr j (mem_range.1 hj)).2)
          (energy_nonneg _) (by positivity)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        linear_combination (cU * (d * Real.exp (varianceRate d C₀ * Λ)) * ((t / N : ℝ≥0) : ℝ)) * hNδ

end MatrixChaos
