module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Points.Similarity.Main
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Thin.Envelope.EnergyRates
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Envelope.PartitionBounds
import ScalarMultifractal.Thin.Envelope.PositiveMass
import ScalarMultifractal.Thin.Envelope.Rates

/-! # The envelopes of the thin sets (Theorem 3.12)

Source: `sections/09-thin.tex:168-172`. The rates of the energies come from the fractional moments and the
trees, and those of the gradients and increments from the refined similarity (Proposition 8.1). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- The rates of `Y` when `Y_N` is comparable to `3^{rN} E_N` up to powers of the depth. -/
private theorem rates_of_similarity {E Y : ℕ → ℝ≥0∞} {r L e δ b : ℝ} (hb : r + e = b)
    (h : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (-L) * (3 : ℝ) ^ (r * ((N : ℝ) + 2))) * E N ≤ Y N ∧
        Y N ≤ ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ L * (3 : ℝ) ^ (r * ((N : ℝ) + 2))) * E N)
    (hlo : ((e - δ : ℝ) : EReal) ≤ lowerLogRate E) (hup : upperLogRate E ≤ ((e + δ : ℝ) : EReal)) :
    ((b - δ : ℝ) : EReal) ≤ lowerLogRate Y ∧ upperLogRate Y ≤ ((b + δ : ℝ) : EReal) := by
  subst hb
  have h1 (u : ℝ) (hu : 0 < u) := Thin.Envelope.eventually_const_mul_poly_le 1 L hu
  refine ⟨?_, ?_⟩
  · rw [add_sub_assoc]
    refine Thin.Envelope.le_lowerLogRate_add (fun u hu ↦ ?_) (h.mono fun N hN ↦ hN.1) hlo
    filter_upwards [h1 u hu] with N hN
    rw [one_mul] at hN
    rw [sub_mul, sub_eq_neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by positivity)]
    gcongr
  · rw [add_assoc]
    refine Thin.Envelope.upperLogRate_le_add (fun u hu ↦ ?_) (h.mono fun N hN ↦ hN.2) hup
    filter_upwards [h1 u hu] with N hN
    rw [one_mul] at hN
    rw [add_mul, Real.rpow_add (by norm_num), mul_comm]
    gcongr

/-- Theorem 3.12: the envelopes on `(0, 1/2]`. -/
theorem thin_envelope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let T0 : ℝ → ℝ := fun q ↦ d * (q - 1) - a * q * (q - 1)
      let band : ℝ → EReal → EReal → Prop := fun x lo hi ↦
        ((x - ε * γ : ℝ) : EReal) ≤ lo ∧ hi ≤ ((x + ε * γ : ℝ) : EReal)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
          ∀ q : ℝ, ∀ hq : q ∈ Set.Ioc 0 (1 / 2),
            let PE : ℕ → EReal := fun k ↦ partitionExponent (energyMeasureOf s (μ ω) hA) q
              (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2) (by omega) hq.1.ne'
              (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)
            ((T0 q - ε * γ : ℝ) : EReal) ≤ liminf PE atTop ∧
            liminf PE atTop ≤ limsup PE atTop ∧
            limsup PE atTop ≤ ((T0 q + ε * γ : ℝ) : EReal)) ∧
        (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let X : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            ∑ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega),
              energyCellMass s (μ ω) Q ^ q
          (∀ k, AEMeasurable (X k) M.P.toMeasure ∧ (∫⁻ ω, X k ω ∂M.P.toMeasure) < ⊤) ∧
          band (T0 q) (-upperLogRate fun k ↦ ∫⁻ ω, X k ω ∂M.P.toMeasure)
            (-lowerLogRate fun k ↦ ∫⁻ ω, X k ω ∂M.P.toMeasure)) ∧
        ∀ p : ℝ, ∀ hp : 0 < p, p ≤ 1 →
          let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            cellGradientAvg s p hp ((k : ℤ) + 2) (by omega) ω
          let J : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
            cellIncrementAvg s p hp ((k : ℤ) + 2) (by omega) ω
          (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            band (γ * growthExponent d p) (lowerLogRate fun k ↦ G k ω)
              (upperLogRate fun k ↦ G k ω) ∧
            band (γ * growthExponent d p) (lowerLogRate fun k ↦ J k ω)
              (upperLogRate fun k ↦ J k ω)) ∧
          (∀ k, AEMeasurable (G k) M.P.toMeasure ∧ AEMeasurable (J k) M.P.toMeasure ∧
            (∫⁻ ω, G k ω ∂M.P.toMeasure) < ⊤ ∧ (∫⁻ ω, J k ω ∂M.P.toMeasure) < ⊤) ∧
          band (γ * growthExponent d p) (lowerLogRate fun k ↦ ∫⁻ ω, G k ω ∂M.P.toMeasure)
            (upperLogRate fun k ↦ ∫⁻ ω, G k ω ∂M.P.toMeasure) ∧
          band (γ * growthExponent d p) (lowerLogRate fun k ↦ ∫⁻ ω, J k ω ∂M.P.toMeasure)
            (upperLogRate fun k ↦ ∫⁻ ω, J k ω ∂M.P.toMeasure) := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε
  obtain ⟨γ1, h1, H1⟩ := Thin.Envelope.exists_energy_upper_rates d hd cstar hcstar κ hκ hε
  obtain ⟨γ2, h2, H2⟩ := Thin.Envelope.exists_le_liminf_partitionExponent d hd cstar hcstar κ hκ hε
  obtain ⟨γ3, h3, H3⟩ := Thin.Envelope.exists_limsup_partitionExponent_le d hd cstar hcstar κ hκ hε
  obtain ⟨γ4, h4, H4⟩ := positive_mass_prob d hd cstar hcstar κ hκ
  obtain ⟨γ5, h5, H5⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ6, h6, H6⟩ := Pressure.Energy.exists_lintegral_cellDensityAvg_le d hd cstar hcstar
  obtain ⟨γ7, h7, H7⟩ := refined_similarity d hd cstar hcstar κ hκ
  refine ⟨min (min γ1 (min γ2 γ3)) (min (min γ4 γ5) (min γ6 γ7)), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2, hle3⟩, ⟨hle4, hle5⟩, hle6, hle7⟩ := hle
  intro a T0 band M hM hrot μ hμ s
  obtain ⟨Hup, Hup'⟩ := H1 γ hγ hle1 M hM hrot μ hμ s
  have Hlo := H2 γ hγ hle2 M hM hrot μ hμ s
  have Htree := H3 γ hγ hle3 M hM hrot μ hμ s
  obtain ⟨hev, hprob⟩ := H4 γ hγ hle4 M hM hrot μ hμ s
  have HA := H5 γ hγ hle5 M hM hrot μ hμ
  let X (q : ℝ) (k : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ∑ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega), energyCellMass s (μ ω) Q ^ q
  let E (q : ℝ) (hq : 0 < q) (k : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) (-((k : ℤ) + 2)) (by omega)
  have hXE (q : ℝ) (hq : 0 < q) (k : ℕ) (ω : ℤ → ShellField d) : X q k ω =
      ENNReal.ofReal ((3 : ℝ) ^ (d * (1 - q) * ((k : ℝ) + 2) - 2 * d)) * E q hq k ω :=
    Thin.Envelope.partitionSum_eq (energyCellMass s (μ ω)) hq k
  have hE (q : ℝ) (hq : 0 < q) (k : ℕ) : Measurable (E q hq k) ∧ ∫⁻ ω, E q hq k ω ∂M.P.toMeasure < ⊤ := by
    obtain ⟨B, hB, H⟩ := H6 γ hγ hle6 q hq
    obtain ⟨hm, hi⟩ := H M hM hrot μ hμ s (-((k : ℤ) + 2)) (by omega)
    exact ⟨hm, hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)⟩
  have hXi (q : ℝ) (hq : 0 < q) (k : ℕ) : ∫⁻ ω, X q k ω ∂M.P.toMeasure =
      ENNReal.ofReal ((3 : ℝ) ^ (d * (1 - q) * ((k : ℝ) + 2) - 2 * d)) * ∫⁻ ω, E q hq k ω ∂M.P.toMeasure := by
    simp only [hXE q hq]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hXm (q : ℝ) (hq : 0 < q) (k : ℕ) : Measurable (X q k) := by
    rw [show X q k = _ from funext (hXE q hq k)]
    exact (hE q hq k).1.const_mul _
  -- the lower rate of the partition sums of one realization
  have HX : ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) (cube 0 (-2)) → ∀ q : ℝ, 0 < q → q ≤ 1 / 2 →
      ((-(T0 q + ε * γ) : ℝ) : EReal) ≤ lowerLogRate fun k ↦ X q k ω := by
    filter_upwards [HA, Htree] with ω ⟨hA, _⟩ hω hpos q hq hq2
    rw [← energyMeasureOf_apply s hA (measurableSet_cube _ _)] at hpos
    have h := hω hA hpos q hq hq2
    rw [(Thin.Envelope.partitionExponent_rates _ hq.ne').2] at h
    simp only [Thin.Envelope.sum_energyMeasureOf] at h
    rw [EReal.coe_neg]
    exact EReal.neg_le_of_neg_le h
  have HXi (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) :
      ((-(T0 q + ε * γ) : ℝ) : EReal) ≤ lowerLogRate fun k ↦ ∫⁻ ω, X q k ω ∂M.P.toMeasure :=
    Thin.Envelope.le_lowerLogRate_lintegral (fun k ↦ (hXm q hq k).aemeasurable) hev hprob
      (HX.mono fun ω hω hpos ↦ hω hpos q hq hq2)
  have e1 (q : ℝ) : d * (q - 1) + -(T0 q + ε * γ) = a * q * (q - 1) - ε * γ := by simp only [T0]; ring
  refine ⟨?_, fun q hq ↦ ⟨fun k ↦ ⟨(hXm q hq.1 k).aemeasurable, ?_⟩, ?_, ?_⟩, fun p hp hp1 ↦ ?_⟩
  · filter_upwards [HA, Hlo, Htree] with ω ⟨hA, _⟩ hl hu
    exact ⟨hA, fun hpos q hq ↦ ⟨hl hA q hq.1 hq.2, liminf_le_limsup, hu hA hpos q hq.1 hq.2⟩⟩
  · exact (hXi q hq.1 k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE q hq.1 k).2)
  · refine le_trans (le_of_eq ?_) (EReal.neg_le_neg_iff.2
      (Thin.Envelope.upperLogRate_partition_le (d := d) (q := q) (hXi q hq.1) (Hup q hq.1 hq.2)))
    rw [← EReal.coe_neg]
    congr 1
    simp only [T0, a]
    ring
  · refine EReal.neg_le_of_neg_le ?_
    rw [← EReal.coe_neg]
    exact HXi q hq.1 hq.2
  · -- the averages of the gradients and of the increments
    have hq : 0 < p / 2 := by positivity
    have hq2 : p / 2 ≤ 1 / 2 := by linarith
    obtain ⟨L, HL⟩ := H7 γ hγ hle7 p hp hp1
    obtain ⟨Hm, Hω, Hi⟩ := HL M hM hrot μ hμ s
    have hb : γ * (p / 2) + a * (p / 2) * (p / 2 - 1) = γ * growthExponent d p := by
      simp only [a]
      unfold growthExponent
      field_simp
      ring
    refine ⟨?_, fun k ↦ ⟨(Hm k).2.1, (Hm k).2.2.1, (Hm k).2.2.2.2.1, (Hm k).2.2.2.2.2⟩, ?_⟩
    · filter_upwards [HA, HX, Hω, Hup'] with ω ⟨hA, _⟩ hx hs hu
      refine ⟨hA, fun hpos ↦ ?_⟩
      rw [energyMeasureOf_apply s hA (measurableSet_cube _ _)] at hpos
      have hl := Thin.Envelope.le_lowerLogRate_average (d := d) (q := p / 2)
        (fun k ↦ hXE (p / 2) hq k ω) (hx hpos (p / 2) hq hq2)
      rw [e1] at hl
      exact ⟨rates_of_similarity hb ((hs hpos).mono fun N h ↦ ⟨h.1, h.2.1⟩) hl (hu _ hq hq2),
        rates_of_similarity hb ((hs hpos).mono fun N h ↦ h.2.2) hl (hu _ hq hq2)⟩
    · have hl := Thin.Envelope.le_lowerLogRate_average (d := d) (q := p / 2)
        (hXi (p / 2) hq) (HXi (p / 2) hq hq2)
      rw [e1] at hl
      exact ⟨rates_of_similarity hb (Hi.mono fun N h ↦ ⟨h.1, h.2.1⟩) hl (Hup _ hq hq2),
        rates_of_similarity hb (Hi.mono fun N h ↦ h.2.2) hl (Hup _ hq hq2)⟩

end

end ScalarMultifractal.Provider
