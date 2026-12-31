module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerPartitionRate
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.openCube_isOpen
public import MatrixChaos.Frozen.Defs.spectraK
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Spectra.DirectionSpectrum.Levels
import MatrixChaos.Spectra.ExactDimension.Restriction
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Saturation

/-! # Theorem 4.13 from the inputs (`01-statements.tex:492–500`, `12-spectra.tex:194–202`)

The spectrum of one direction of the energy limit, from Lemma 12.6 (`hMom`), Lemma 12.9 (`hAll`)
and Lemma 12.10 (`hEnd`). The hypotheses are the statements of these lemmas (unused binders are
renamed); the covering Lemma 12.3 is used through its theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- The first-coordinate gap on the energy tilt line, for Lemma 12.10 (`12-spectra.tex:195`). -/
private theorem tiltPoint_thetaE_sub_le_one [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {t : ℝ}
    (ht : spectraK d hd v * (-1 - 2 * t) ≤ 1) (i : Fin d) :
    tiltPoint d hd v (t • thetaE d) (Spectra.smul_thetaE_mem_sumZero t) i -
      tiltPoint d hd v (t • thetaE d) (Spectra.smul_thetaE_mem_sumZero t) 0 ≤ 1 := by
  refine (sub_le_sub_right (le_ciSup (finite_range _).bddAbove i) _).trans
    ((Spectra.tiltPoint_thetaE_gap hd hv t).trans_le ?_)
  rw [mul_max_of_nonneg _ _ (Spectra.spectraK_pos hd hv).le, mul_zero]
  exact max_le zero_le_one ht

/-- Theorem 4.13 (`01-statements.tex:492–500`) from the statements of Lemmas 12.6, 12.9 and 12.10. -/
theorem directionSpectrum_energyLimit_of_approvedInputs
    (hMom : ∀ (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
      (hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
      (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (_hv : energyExponent d σS2 β < 2 * d),
      haveI : NeZero d := ⟨by omega⟩
      let v := energyExponent d σS2 β
      have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
      (∀ p : ℝ, 0 < p → ∀ lam : ℝ, 1 ≤ lam → ∃ C : ℝ, 0 < C ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
          ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀),
        ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
          IsJointVersion hX β E' → (∀ t ω, Continuous (E' t ω)) →
          ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
            let M := fun ω => ⨆ y ∈ Metric.ball x (lam * Real.exp (-(n : ℝ))),
              ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω y) ^ p)
            AEMeasurable M P ∧
              ∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal (C * Real.exp (momentRate d hd v p * n))) ∧
      (∀ q : ℝ, q < 2 * d / v → q ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
          ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀),
        ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
          (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hν : IsEnergyLimit hX β ν dens),
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
        let Q := closedCube a r hr
        let Mt := fun ω => (ν ω Q / volume Q) ^ q
        AEMeasurable Mt P ∧ (∫⁻ ω, Mt ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-traceK d hd v hv0 q - ε)) ∧
        ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
          let Me := fun ω => (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ Q / volume Q) ^ q
          AEMeasurable Me P ∧ (∫⁻ ω, Me ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-energyK v q - ε))) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀)
          (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
          (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hν : IsEnergyLimit hX β ν dens),
          ∀ 𝒰 : Set (EuclideanSpace ℝ (Fin d) × ℝ), 𝒰.Countable →
            ∀ (h𝒰pos : ∀ U ∈ 𝒰, 0 < U.2),
            (⋃ U : 𝒰, openCube U.1.1 U.1.2 (h𝒰pos U.1 U.2)) = univ →
            (∀ᵐ ω ∂P,
              (∀ U (hU : U ∈ 𝒰), ∀ q : ℝ, q < 2 * d / v → ∀ (hq : q ≠ 0),
                ((d * (q - 1) - traceK d hd v hv0 q : ℝ) : EReal) ≤
                  lowerPartitionRate (ν ω) q (cubeCells U.1 U.2 (h𝒰pos U hU)) hq
                    1 (by decide) (fun N _ => cubeCells_nonempty U.1 U.2 (h𝒰pos U hU) N)
                      (fun N _ => cubeCells_measurableSet U.1 U.2 (h𝒰pos U hU) N)) ∧
              (∀ x, ν ω {x} = 0) ∧
              ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < ν ω V) ∧
            ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
              ∀ᵐ ω ∂P,
                let μ := energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ
                (∀ U (hU : U ∈ 𝒰), ∀ q : ℝ, q < 2 * d / v → ∀ (hq : q ≠ 0),
                  ((d * (q - 1) - energyK v q : ℝ) : EReal) ≤
                    lowerPartitionRate μ q (cubeCells U.1 U.2 (h𝒰pos U hU)) hq
                      1 (by decide) (fun N _ => cubeCells_nonempty U.1 U.2 (h𝒰pos U hU) N)
                        (fun N _ => cubeCells_measurableSet U.1 U.2 (h𝒰pos U hU) N)) ∧
                (∀ x, μ {x} = 0) ∧
                ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < μ V)
    (hAll : ∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
        {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hd : 2 ≤ d) (hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
      {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
      (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
      (_hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
      {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (hν : IsEnergyLimit hX β ν dens),
      haveI : NeZero d := ⟨by omega⟩
      let v := energyExponent d σS2 β
      have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
      (∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ traceTiltDomain d hd v hv0),
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
        (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.choose) : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet (ν ω) (qrLevel d v (tiltPoint d hd v θ hθmem.choose))
            (openCube a r hr) (openCube_isOpen a r hr))) ∧
      ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
        ∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ dirTiltDomain d hd v hv0),
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
          (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.1) : ℝ) : EReal) ≤
            hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ)
              (qrLevel d v (tiltPoint d hd v θ hθmem.1))
                (openCube a r hr) (openCube_isOpen a r hr)))
    (hEnd : ∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
        {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hd : 2 ≤ d) (hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
      {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
      (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
      (_hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
      {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (hν : IsEnergyLimit hX β ν dens) {zs : Fin d → ℝ} (_hzs : zs ∈ sumZero d),
      haveI : NeZero d := ⟨by omega⟩
      let v := energyExponent d σS2 β
      have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
      qrRate d hd v hv0 zs ≤ d →
      (zs ∈ qrCone d → ∀ᵐ ω ∂P, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
        (((d : ℝ) - qrRate d hd v hv0 zs : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet (ν ω) (qrLevel d v zs)
            (openCube a r hr) (openCube_isOpen a r hr))) ∧
      ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1), (∀ i, zs i - zs 0 ≤ 1) →
        ∀ᵐ ω ∂P, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
          (((d : ℝ) - qrRate d hd v hv0 zs : ℝ) : EReal) ≤
            hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ) (qrLevel d v zs)
              (openCube a r hr) (openCube_isOpen a r hr)))
    (hd : 2 ≤ d) :
    (∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
       {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
       {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}, SatisfiesK2 k₀ 1 φ →
       ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0),
       energyExponent d σS2 β < 2 * d →
       ∀ {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
         {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
       ∀ (hν : IsEnergyLimit hX β ν dens) {ξ : Fin d → ℝ}, ∀ (hξ : ξ ⬝ᵥ ξ = 1),
      ∀ (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r),
        let v := energyExponent d σS2 β
        have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
        let qc := Real.sqrt (2 * d / v)
        have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hqc : 0 < qc := Real.sqrt_pos.2 (div_pos (by positivity) hv0)
        let μ := fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ
        let t₀ := max (-qc) (-(1 + 1 / spectraK d hd v) / 2)
        let Ae : ℝ → ℝ := fun t => d + v / 2 - v * t
        let Fe : ℝ → ℝ := fun t => d - v / 2 * t ^ 2
        ∀ᵐ ω ∂P,
          (∀ q ∈ Icc t₀ qc, ∀ (hq : q ≠ 0),
            Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) hq
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
              atTop (𝓝 ((d * (q - 1) - v / 2 * q * (q - 1) : ℝ) : EReal))) ∧
          (∀ q (hqGe : qc ≤ q),
            Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) (ne_of_gt (hqc.trans_le hqGe))
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
              atTop (𝓝 ((q * Ae qc : ℝ) : EReal))) ∧
          (∀ t ∈ Icc t₀ qc,
            hausdorffDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) =
                ((Fe t : ℝ) : EReal) ∧
            packingDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) =
                ((Fe t : ℝ) : EReal)) ∧
          (spectraK d hd v * (2 * qc - 1) ≤ 1 →
            t₀ = -qc ∧
            (∀ q (hqLe : q ≤ -qc),
              Tendsto (fun N => partitionExponent (μ ω) q (cubeCells a r hr (N + 1)) (N + 1)
              (Nat.succ_pos N) (ne_of_lt (hqLe.trans_lt (neg_neg_of_pos hqc)))
              (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1)))
                atTop (𝓝 ((q * Ae (-qc) : ℝ) : EReal))) ∧
            ∀ α ∉ Ae '' Icc (-qc) qc,
              exactLevelSet (μ ω) α (openCube a r hr) (openCube_isOpen a r hr) = ∅)) ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < d * (d + 2) / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ β : ℝ, β ^ 2 = γ →
        spectraK d hd (energyExponent d (1 / 2) β) *
          (2 * Real.sqrt (2 * d / energyExponent d (1 / 2) β) - 1) ≤ 1 := by
  refine ⟨?_, Spectra.exists_small_intensity_direction_switch hd⟩
  have : NeZero d := ⟨by omega⟩
  intro Ω _ P _ X σS2 σΩ2 hS hΩ k₀ φ hk₀ hX β hβ hv ν dens hν ξ hξ a r hr v hv0 qc hd0 hqc μ t₀ Ae Fe
  obtain ⟨-, hsq⟩ : 0 < qc ∧ v / 2 * qc ^ 2 = d := Spectra.criticalOrder_pos_and_sq hd hv0
  have hcrit : qc < 2 * d / v := Spectra.criticalOrder_lt_momentThreshold hv0 hv
  have hk := Spectra.spectraK_pos hd hv0
  have hsw : t₀ = -qc ↔ spectraK d hd v * (2 * qc - 1) ≤ 1 :=
    Spectra.directionThreshold_eq_neg_criticalOrder_iff hd hv0
  have hsq' : v / 2 * (-qc) ^ 2 = d := by rw [neg_sq, hsq]
  have hend (t : ℝ) (ht : v / 2 * t ^ 2 = d) (hgap : spectraK d hd v * (-1 - 2 * t) ≤ 1) :
      ∀ᵐ ω ∂P, ((Fe t : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) := by
    have hrate := Spectra.tiltPoint_thetaE_rate (d := d) hd hv0 t
    have hz : tiltPoint d hd v (t • thetaE d) (Spectra.smul_thetaE_mem_sumZero t) ∈ sumZero d := by
      have h₁ : ∑ i, qrDrift d hd v i = 0 := (Spectra.qrDrift_mem_qrCone hd hv0).2
      have h₂ : ∑ i, (t • thetaE d) i = 0 := Spectra.smul_thetaE_mem_sumZero t
      change ∑ i, (qrDrift d hd v i + spectraK d hd v * (t • thetaE d) i) = 0
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, mul_zero, add_zero]
    filter_upwards [(hEnd hd hS hΩ hk₀ hX hβ hv hν hz (hrate.trans ht).le).2 ξ hξ
      (tiltPoint_thetaE_sub_le_one hd hv0 hgap)] with ω hω
    have h := hω a r hr
    rwa [hrate, Spectra.tiltPoint_thetaE_level hd v t] at h
  obtain ⟨𝒰, hc, hmem, hpos, hcov⟩ := Spectra.exists_countable_openCube_cover a hr
  have hM := ((hMom hd hS hΩ hβ k₀ hv).2.2 φ hk₀ P X hX ν dens hν 𝒰 hc hpos hcov).2 ξ hξ
  have hneg : ∀ᵐ ω ∂P, t₀ = -qc → ((Fe (-qc) : ℝ) : EReal) ≤ hausdorffDim
      (exactLevelSet (μ ω) (Ae (-qc)) (openCube a r hr) (openCube_isOpen a r hr)) :=
    eventually_imp_distrib_left.2 fun h => hend (-qc) hsq' (by
      convert hsw.1 h using 2; ring)
  filter_upwards [hM, (hAll hd hS hΩ hk₀ hX hβ hv hν).2 ξ hξ, hneg,
    hend qc hsq ((mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith only [hqc])).trans
      zero_le_one)] with ω hMω hAω hnω hpω
  have : IsLocallyFiniteMeasure (μ ω) := Direction.isLocallyFiniteMeasure_energyDir (hν.1 ω) ξ hξ
  have hT (q : ℝ) (hlt : q < 2 * d / v) (hq : q ≠ 0) := hMω.1 (a, r) hmem q hlt hq
  have hlev (t : ℝ) (ht : t ∈ Icc t₀ qc) : ((Fe t : ℝ) : EReal) ≤
      hausdorffDim (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr)) := by
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hpω
    rcases ((le_max_left _ _).trans ht.1 : -qc ≤ t).eq_or_lt with rfl | hgt
    · exact hnω (le_antisymm ht.1 (le_max_left _ _))
    have hθ : t • thetaE d ∈ dirTiltDomain d hd v hv0 :=
      ⟨Spectra.smul_thetaE_mem_sumZero t, t, (le_max_right _ _).trans ht.1, by
        rw [← hsq]
        exact mul_lt_mul_of_pos_left (sq_lt_sq' hgt hlt) (half_pos hv0), rfl⟩
    have h := hAω _ hθ a r hr
    rwa [Spectra.tiltPoint_thetaE_rate hd hv0 t, Spectra.tiltPoint_thetaE_level hd v t] at h
  refine ⟨fun q hq hq0 => Spectra.tendsto_partitionExponent_direction hd hq0
      (hT q (hq.2.trans_lt hcrit) hq0) (hlev q hq),
    fun q hq => Spectra.tendsto_partitionExponent_direction_saturated hd hqc.ne' hsq
      ((one_le_div hqc).2 hq) _ (hT qc hcrit hqc.ne') hpω,
    fun t ht => ?_, fun hs => ?_⟩
  · have hup := Spectra.packingDim_directionLevel_le (μ := μ ω) (hr := hr) hd (t := t)
      ((eventually_lt_nhds (ht.2.trans_lt hcrit)).mono hT)
    have hHP := hausdorffDim_le_packingDim
      (exactLevelSet (μ ω) (Ae t) (openCube a r hr) (openCube_isOpen a r hr))
    exact ⟨le_antisymm (hHP.trans hup) (hlev t ht), le_antisymm hup ((hlev t ht).trans hHP)⟩
  · have ht₀ := hsw.2 hs
    have hn : -qc < 0 := neg_neg_of_pos hqc
    have hTn := hT (-qc) (hn.trans (hqc.trans hcrit)) hn.ne
    refine ⟨ht₀, fun q hq => Spectra.tendsto_partitionExponent_direction_saturated hd hn.ne hsq'
      ((one_le_div_of_neg hn).2 hq) _ hTn (hnω ht₀), fun α hα => ?_⟩
    by_cases h₁ : α < Ae qc
    · exact Spectra.directionLevel_eq_empty hd hqc.ne' hsq
        (mul_neg_of_pos_of_neg hqc (sub_neg.2 h₁)) (hT qc hcrit hqc.ne')
    by_cases h₂ : Ae (-qc) < α
    · exact Spectra.directionLevel_eq_empty hd hn.ne hsq'
        (mul_neg_of_neg_of_pos hn (sub_pos.2 h₂)) hTn
    simp only [Ae, not_lt] at h₁ h₂
    refine absurd ⟨(d + v / 2 - α) / v, ⟨?_, ?_⟩, ?_⟩ hα
    · rw [le_div_iff₀ hv0]; linarith only [h₂]
    · rw [div_le_iff₀ hv0]; linarith only [h₁]
    · simp only [Ae, mul_div_cancel₀ _ hv0.ne', sub_sub_cancel]

end MatrixChaos
