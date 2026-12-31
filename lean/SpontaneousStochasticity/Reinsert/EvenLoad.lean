module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ForcingHolder
import SpontaneousStochasticity.Reinsert.CenteredLoadMoments
import SpontaneousStochasticity.Reinsert.LoadAssembly

/-! # The assembled even load with the radial defect multiplier -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_load_gauge_scale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ≥0∞} (hH : MemLp H 24 μ) (C : ℝ) :
    MemLp (fun ω => ENNReal.ofReal C * H ω) 24 μ ∧
      eLpNorm (fun ω => ENNReal.ofReal C * H ω) 24 μ ≤ ENNReal.ofReal C * eLpNorm H 24 μ := by
  have hm : AEStronglyMeasurable (fun ω => ENNReal.ofReal C * H ω) μ :=
    (aemeasurable_const.mul hH.aemeasurable).aestronglyMeasurable
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 24 (g := H) (c := ENNReal.ofReal C) hm
    (Filter.Eventually.of_forall fun ω => by simp only [enorm_eq_self, le_refl])
  exact ⟨memLp_iff.mpr (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.eLpNorm_lt_top)), h⟩

/-- Apply the centered load estimate to both terms of the even equation.
The odd and even potentials contribute their order-six Hölder seminorms,
and the two derivative gauges contribute their order-24 moments.
Sections/05-contraction.tex:311,346. -/
theorem exists_reinsertion_centered_even_load_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (m j : ℤ), m ≤ j → j ≤ m + 3 →
      ∀ (z : Vec d) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
      let U := openCube z ((3 : ℝ) ^ j)
      let H := fun k ω => forcingHolderGauge m σ U (k ω)
      let N := fun w ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (w ω)
      let g := fun k w ω x => (w ω x - volumeAverage U (w ω)) • blockColumnDivergence (k ω) x
      let S := fun F ω => ENNReal.ofReal σ⁻¹ *
        (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F ω) +
        ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j (F ω))
      ∀ (k B : Ω → CoeffField d) (v w : Ω → Vec d → ℝ) (E : Ω → ℝ≥0∞),
      let A := fun k w => ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (k ω) U ∧
        (∀ x ∈ U, (k ω x).transpose = -k ω x) ∧
        Pairing.pairingHolderSeminormOn U (1 - β) (w ω) < ⊤
      let F := S (g k v + g B w)
      let W := fun ω => 1 + E ω ^ 2
      let D := ENNReal.ofReal C * (eLpNorm (H k) 24 μ * eLpNorm (N v) 6 μ +
        eLpNorm (H B) 24 μ * eLpNorm (N w) 6 μ)
      A k v → A B w → MemLp (H k) 24 μ → MemLp (H B) 24 μ →
      MemLp (N v) 6 μ → MemLp (N w) 6 μ → MemLp E 48 μ →
      AEMeasurable (S (g k v)) μ → AEMeasurable (S (g B w)) μ → AEMeasurable F μ →
      (MemLp F (ENNReal.ofReal (24 / 5)) μ ∧ eLpNorm F (ENNReal.ofReal (24 / 5)) μ ≤ D) ∧
      (MemLp W 24 μ ∧ eLpNorm W 24 μ ≤ 1 + eLpNorm E 48 μ ^ 2) ∧
      (MemLp (fun ω => W ω * F ω) 4 μ ∧
        eLpNorm (fun ω => W ω * F ω) 4 μ ≤ (1 + eLpNorm E 48 μ ^ 2) * D) := by
  obtain ⟨C, hC, h⟩ := reinsertion_centered_load_moment_cond
    SpontaneousStochasticity.Blocksetup.forcingHolderStmt_cond d
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ m j hm hj z σ β hσ hβ hβ' U H N g S k B v w E A F W D
    hkv hBw hk hB hv hw hE hsk hsB hF
  obtain ⟨hkC, hkCnorm⟩ := reinsertion_load_gauge_scale hk C
  obtain ⟨hBC, hBCnorm⟩ := reinsertion_load_gauge_scale hB C
  obtain ⟨hF₁, hb₁⟩ := h m j hm hj z σ β hσ hβ hβ' k v hkv hsk hkC hv
  obtain ⟨hF₂, hb₂⟩ := h m j hm hj z σ β hσ hβ hβ' B w hBw hsB hBC hw
  obtain ⟨hsum, hW, hweighted⟩ :=
    reinsertion_even_load_sum_moments m j z σ β k B v w E hF hF₁ hF₂ hE
  have hb : eLpNorm (S (g k v)) (ENNReal.ofReal (24 / 5)) μ +
      eLpNorm (S (g B w)) (ENNReal.ofReal (24 / 5)) μ ≤ D := by
    dsimp only [D]
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (hb₁.trans (mul_le_mul_left hkCnorm _))
      (hb₂.trans (mul_le_mul_left hBCnorm _))
  exact ⟨⟨hsum.1, hsum.2.trans hb⟩, hW,
    hweighted.1, hweighted.2.trans (mul_le_mul_right hb _)⟩

end SpontaneousStochasticity.Reinsert
