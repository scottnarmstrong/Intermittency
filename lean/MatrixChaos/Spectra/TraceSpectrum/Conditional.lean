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
public import MatrixChaos.Frozen.Defs.traceSpectrum
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Spectra.TraceSpectrum.Levels
import MatrixChaos.Spectra.Variational.Value

/-! # Theorem 4.12 from the inputs (`01-statements.tex:478–490`, `12-spectra.tex:184–192`)

The trace spectrum of the energy limit, from Lemma 12.6 (`hMom`), Lemma 12.9 (`hAll`) and Lemma
12.10 (`hEnd`). The hypotheses are the statements of these lemmas (unused binders are renamed); the
covering Lemma 12.3 is used through its theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- Every point of the cone of rate below `d` is the point of an admissible trace tilt. -/
private theorem exists_traceTilt (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {z : Fin d → ℝ}
    (hz : z ∈ qrCone d) (hzd : qrRate d hd v hv z < d) :
    ∃ θ, ∃ hθ : θ ∈ sumZero d, tiltPoint d hd v θ hθ = z ∧ θ ∈ traceTiltDomain d hd v hv := by
  have hk := Spectra.spectraK_pos hd hv
  have hℓ : ∑ i, qrDrift d hd v i = 0 := (Spectra.qrDrift_mem_qrCone hd hv).2
  have hz0 : ∑ i, z i = 0 := hz.2
  have hθ : (spectraK d hd v)⁻¹ • (z - qrDrift d hd v) ∈ sumZero d := by
    change ∑ i, (spectraK d hd v)⁻¹ * (z i - qrDrift d hd v i) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz0, hℓ, sub_zero, mul_zero]
  have heq : tiltPoint d hd v _ hθ = z := by
    rw [tiltPoint, smul_inv_smul₀ hk.ne', add_sub_cancel]
  exact ⟨_, hθ, heq, hθ, heq.symm ▸ hz, heq.symm ▸ hzd⟩

variable {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.12 (`01-statements.tex:478–490`) from the statements of Lemmas 12.6, 12.9 and 12.10. -/
theorem traceSpectrum_energyLimit_of_approvedInputs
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
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∃ αm αp : ℝ, αm ≤ αp ∧
      qrLevel d v '' {z | z ∈ qrCone d ∧ qrRate d hd v hv0 z ≤ d} = Icc αm αp ∧
      (∀ α ∈ Icc αm αp,
        (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
            (qrRate d hd v hv0 z : EReal) =
          ⨅ q : ℝ, ((q * α : ℝ) : EReal) - traceSpectrum d hd v hv0 q) ∧
      ∀ᵐ ω ∂P,
        (∀ (q : ℝ) (hq : q ≠ 0),
          Tendsto (fun N => partitionExponent (ν ω) q (cubeCells a r hr (N + 1)) (N + 1)
            (Nat.succ_pos N) hq
            (cubeCells_nonempty a r hr (N + 1)) (cubeCells_measurableSet a r hr (N + 1))) atTop
            (𝓝 (traceSpectrum d hd v hv0 q))) ∧
        (∀ α ∈ Icc αm αp,
          hausdorffDim (exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr)) =
              (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
                (qrRate d hd v hv0 z : EReal) ∧
          packingDim (exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr)) =
              (d : EReal) - ⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
                (qrRate d hd v hv0 z : EReal)) ∧
        (∀ α ∉ Icc αm αp, exactLevelSet (ν ω) α (openCube a r hr) (openCube_isOpen a r hr) = ∅) ∧
        ∀ α ∈ ({αm, αp} : Set ℝ), ∀ (a' : EuclideanSpace ℝ (Fin d)) (r' : ℝ), ∀ (hr' : 0 < r'),
          (exactLevelSet (ν ω) α (openCube a' r' hr') (openCube_isOpen a' r' hr')).Nonempty := by
  have : NeZero d := ⟨by omega⟩
  intro v hv0
  obtain ⟨αm, αp, hle, hI⟩ := Spectra.exists_traceLevel_interval hd hv0
  refine ⟨αm, αp, hle, hI, fun α hα => Spectra.traceSpectrum_duality hd hv0 hI hα, ?_⟩
  obtain ⟨𝒰, hc, hmem, hpos, hcov⟩ := Spectra.exists_countable_openCube_cover a hr
  have hM := ((hMom hd hS hΩ hβ k₀ hv).2.2 φ hk₀ P X hX ν dens hν 𝒰 hc hpos hcov).1
  have hA := (hAll hd hS hΩ hk₀ hX hβ hv hν).1
  have hE (α : ℝ) (hα : α ∈ Icc αm αp) : ∀ᵐ ω ∂P, ∀ (a' : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
      ∀ (hr' : 0 < r'),
        (exactLevelSet (ν ω) α (openCube a' r' hr') (openCube_isOpen a' r' hr')).Nonempty ∧
        (d : EReal) - (⨅ (z : Fin d → ℝ) (_ : z ∈ qrCone d ∧ qrLevel d v z = α),
          (qrRate d hd v hv0 z : EReal)) ≤
          hausdorffDim (exactLevelSet (ν ω) α (openCube a' r' hr')
            (openCube_isOpen a' r' hr')) := by
    obtain ⟨z, hz, hzα, hzd, hmin⟩ :=
      Spectra.exists_traceLevel_rate_minimizer hd hv0 (hI.symm ▸ hα)
    filter_upwards [(hEnd hd hS hΩ hk₀ hX hβ hv hν hz.2 hzd).1 hz] with ω hω a' r' hr'
    have h := hω a' r' hr'
    rw [hzα] at h
    refine ⟨Spectra.nonempty_of_coe_le_hausdorffDim h, ?_⟩
    rw [Spectra.iInf_qrRate_eq_of_minimizer hz hzα hmin]
    rwa [EReal.coe_sub] at h
  filter_upwards [hM, hA, hE αm ⟨le_rfl, hle⟩, hE αp ⟨hle, le_rfl⟩] with ω hMω hAω hm hp
  have : IsLocallyFiniteMeasure (ν ω) := (hν.1 ω).locallyFinite
  have hlev : ∀ z ∈ qrCone d, qrRate d hd v hv0 z < d →
      ((d - qrRate d hd v hv0 z : ℝ) : EReal) ≤ hausdorffDim
        (exactLevelSet (ν ω) (qrLevel d v z) (openCube a r hr) (openCube_isOpen a r hr)) := by
    intro z hz hzd
    obtain ⟨θ, hθ, rfl, hθD⟩ := exists_traceTilt hd hv0 hz hzd
    exact hAω θ hθD a r hr
  have hl (q : ℝ) (hq : q ≠ 0) := Spectra.traceSpectrum_le_lowerPartitionRate (hr := hr) hd hv0 hv
    (fun q hlt hq => hMω.1 (a, r) hmem q hlt hq) hq
  refine ⟨fun q hq => Spectra.tendsto_partitionExponent_of_rates hq (hl q hq)
      (Spectra.upperPartitionRate_le_traceSpectrum hd hv0 hlev hq),
    fun α hα => Spectra.dimensions_traceLevel hd hv0 hI hl hlev ?_ hα,
    fun α hα => (Spectra.packingDim_traceLevel hd hv0 hI hl α).2 hα, ?_⟩
  · rintro (rfl | rfl)
    · exact (hm a r hr).2
    · exact (hp a r hr).2
  · rintro α (rfl | rfl) a' r' hr'
    · exact (hm a' r' hr').1
    · exact (hp a' r' hr').1

end MatrixChaos
