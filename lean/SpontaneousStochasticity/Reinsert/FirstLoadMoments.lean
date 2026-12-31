module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-! # The subcritical moments of the first centered load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

/-- An order-24 potential seminorm and sufficiently many moments of the shell
gauge give any load moment strictly below order 24. -/
theorem reinsertion_first_load_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F H N : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hp₂₄ : p < 24)
    (hF : AEMeasurable F μ) (hH : MemLp H (ENNReal.ofReal (24 * p / (24 - p))) μ)
    (hN : MemLp N 24 μ) (hle : ∀ᵐ ω ∂μ, F ω ≤ H ω * N ω) :
    MemLp F (ENNReal.ofReal p) μ ∧
      eLpNorm F (ENNReal.ofReal p) μ ≤
        eLpNorm H (ENNReal.ofReal (24 * p / (24 - p))) μ * eLpNorm N 24 μ := by
  let q := 24 * p / (24 - p)
  have hden : 0 < 24 - p := sub_pos.mpr hp₂₄
  have hpq : p < q := by
    apply (lt_div_iff₀ hden).2
    nlinarith only [sq_pos_of_pos hp]
  have hq := hp.trans hpq
  have hrecip : 1 / p = 1 / q + 1 / (24 : ℝ) := by
    dsimp only [q]
    field_simp [hden.ne', hp.ne']
    ring
  have hmeas : AEStronglyMeasurable (fun ω => H ω * N ω) μ :=
    (hH.aemeasurable.mul hN.aemeasurable).aestronglyMeasurable
  have hN' : MemLp N (ENNReal.ofReal 24) μ := by simpa only [ENNReal.ofReal_ofNat] using hN
  have hprod :
      eLpNorm (fun ω => H ω * N ω) (ENNReal.ofReal p) μ ≤
        eLpNorm H (ENNReal.ofReal q) μ * eLpNorm N (ENNReal.ofReal 24) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
        ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        hN'.aestronglyMeasurable]
    simpa only [enorm_eq_self, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 24), Pi.mul_apply] using
      ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hpq hrecip μ hH.aemeasurable hN.aemeasurable
  have hbound := (eLpNorm_mono_enorm_ae (p := ENNReal.ofReal p)
    (g := fun ω => H ω * N ω) hF.aestronglyMeasurable
    (by simpa only [enorm_eq_self] using hle)).trans hprod
  have hn : eLpNorm F (ENNReal.ofReal p) μ ≤
      eLpNorm H (ENNReal.ofReal q) μ * eLpNorm N 24 μ := by
    simpa only [ENNReal.ofReal_ofNat] using hbound
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top hH.eLpNorm_lt_top hN.eLpNorm_lt_top)), hn⟩

/-- Apply the first-load Hölder bound to the centered skew-divergence load.
Both normalized seminorms from sections/05-contraction.tex:321 are controlled.
Conditional on `e.forcing.holder`. -/
theorem reinsertion_first_centered_load_moment_cond (h_forcing : forcingHolderStmt) (d : ℕ) :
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
        ∀ (p : ℝ) (_hp : 1 ≤ p) (_hp₂₄ : p < 24),
          AEMeasurable F μ → MemLp J (ENNReal.ofReal (24 * p / (24 - p))) μ → MemLp N 24 μ →
            MemLp F (ENNReal.ofReal p) μ ∧
              eLpNorm F (ENNReal.ofReal p) μ ≤
                eLpNorm J (ENNReal.ofReal (24 * p / (24 - p))) μ * eLpNorm N 24 μ := by
  obtain ⟨C, hC, hbound⟩ := h_forcing d
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ m j hm hj z σ β hσ hβ hβ' U H w hW G F J N p hp hp₂₄ hF hJ hN
  apply reinsertion_first_load_moment (zero_lt_one.trans_le hp) hp₂₄ hF hJ hN
  filter_upwards [hW] with ω ⟨hc, hs, hw⟩
  simpa only [F, G, J, N, mul_assoc] using hbound m j hm hj z σ β hσ hβ hβ' (H ω) hc hs (w ω) hw

end SpontaneousStochasticity.Reinsert
