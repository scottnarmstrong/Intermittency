module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.LoadMoments

/-! # The fractional and Hölder moments of an individual centered load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- Apply the centered load estimate to random fields on a fixed cube.
An order-24 shell gauge and an order-six correction Hölder seminorm give
both load seminorms in order 24/5, as required by the even part of
sections/05-contraction.tex:346. The input is conditional on `e.forcing.holder`. -/
theorem reinsertion_centered_load_moment_cond (h_forcing : forcingHolderStmt)
    (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        (m j : ℤ), m ≤ j → j ≤ m + 3 →
      ∀ (z : Vec d) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
      let U := openCube z ((3 : ℝ) ^ j)
      ∀ (H : Ω → CoeffField d) (w : Ω → Vec d → ℝ),
        (∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (H ω) U ∧
          (∀ x ∈ U, (H ω x).transpose = -H ω x) ∧
          Pairing.pairingHolderSeminormOn U (1 - β) (w ω) < ⊤) →
        let G := fun ω x => (w ω x - volumeAverage U (w ω)) • blockColumnDivergence (H ω) x
        let F := fun ω => ENNReal.ofReal σ⁻¹ *
          (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
            Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ G ω) +
            ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j (G ω))
        let J := fun ω => ENNReal.ofReal C * forcingHolderGauge m σ U (H ω)
        let N := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (w ω)
        AEMeasurable F μ → MemLp J 24 μ → MemLp N 6 μ →
          MemLp F (ENNReal.ofReal (24 / 5)) μ ∧
            eLpNorm F (ENNReal.ofReal (24 / 5)) μ ≤ eLpNorm J 24 μ * eLpNorm N 6 μ := by
  obtain ⟨C, hC, hbound⟩ := h_forcing d
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ m j hm hj z σ β hσ hβ hβ' U H w hW G F J N hF hJ hN
  apply reinsertion_even_load_moment hF hJ hN
  filter_upwards [hW] with ω ⟨hc, hs, hw⟩
  simpa only [F, G, J, N, mul_assoc] using hbound m j hm hj z σ β hσ hβ hβ' (H ω) hc hs (w ω) hw

end SpontaneousStochasticity.Reinsert
