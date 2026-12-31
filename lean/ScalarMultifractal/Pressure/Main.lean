module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import IntermittentField.Exponents.Existence.UnitVec
import ScalarMultifractal.Pressure.Almost.Limits
import ScalarMultifractal.Pressure.EnergyLimit.Clauses
import ScalarMultifractal.Pressure.EnergyLimit.Limit
import ScalarMultifractal.Pressure.Join.Exponent

/-!
# Theorem 3.6, conditional on Lemma 6.6(b)

The whole statement of `pressure_fixed_intensity` (`sections/02-results.tex:78-88`), with one premise: the lower bound
of Lemma 6.6(b) = (e.pr.window) (`sections/06-pressure.tex:146-155`) at the orders `1 < p < 2`. Part (a) does not use
the premise.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Pressure

noncomputable section

/-- **Theorem 3.6 (the pressure at a fixed intensity), CONDITIONAL on `hW`.** The statement is that of
`pressure_fixed_intensity`. The extra premise `hW` is Lemma 6.6(b), the lower bound (e.pr.window) in the interior at
the orders `1 < p < 2`, in the form of the conclusion of
`QuenchedIntermittency.qgood_lower_bound_interior_of_subquadratic_window_tests` without its window hypotheses. It is
used only in the last clause (part (b)). -/
theorem pressure_fixed_intensity_of_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hW : haveI : NeZero d := ⟨by omega⟩
      ∃ (C₆ c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      ∀ Cmol ≥ (0 : ℝ), ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) γstar,
        let h := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 1 < p → p < 2 →
        let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
        ∀ (m : ℤ) (hmn : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
        let U := cube (latticePt m' y) m'
        U ⊆ cube (0 : Vec d) (m - 2) →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
          ∀ η > (0 : ℝ),
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
            ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
            ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
              (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
              ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, ∀ hp0 : 1 < p0, p0 < 2 → 2 < P → ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξe p))) ∧
        ConvexOn ℝ (Set.Icc p0 P) ξe ∧
        (∀ p ∈ Set.Icc p0 P, |ξe p - γ * growthExponent d p| ≤ C * γ / h) ∧
        (∀ q ∈ Set.Icc (p0 / 2) (P / 2), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ p (hp : p ∈ Set.Icc p0 P),
          let hq : 0 < p / 2 := by linarith [hp.1]
          let Ftr : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) (p / 2) hq 0 (-2)
              (-((N : ℤ) + 2)) (by omega)
          let Fdir : Vec d → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun ξ N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (vecDot ξ (matVecMul (μ ω Q) ξ))) (p / 2) hq 0
              (-2) (-((N : ℤ) + 2)) (by omega)
          let Fsph : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℤ → ShellField d) →
              ℝ≥0∞ := fun N x ↦ Fdir (WithLp.ofLp (x.1 : EuclideanSpace ℝ (Fin d))) N x.2
          (∀ N : ℕ, AEMeasurable (Ftr N) M.P.toMeasure ∧ ∫⁻ ω, Ftr N ω ∂M.P.toMeasure < ⊤) ∧
          (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ N : ℕ,
            AEMeasurable (Fdir ξ N) M.P.toMeasure ∧ ∫⁻ ω, Fdir ξ N ω ∂M.P.toMeasure < ⊤) ∧
          (∀ N : ℕ, AEMeasurable (Fsph N) ((sphereProb d).prod M.P.toMeasure) ∧
            ∫⁻ x, Fsph N x ∂(sphereProb d).prod M.P.toMeasure < ⊤ ∧
            (∀ᵐ ω ∂M.P.toMeasure,
              ∀ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
                Integrable (fun e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
                  let ξ := WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))
                  vecDot ξ (matVecMul ((volume Q).toReal⁻¹ • μ ω Q) ξ) ^ (p / 2))
                  (sphereProb d)) ∧
            ∫⁻ e, ∫⁻ ω, Fsph N (e, ω) ∂M.P.toMeasure ∂sphereProb d =
              dissipationMoment M μ (p / 2) ((N : ℤ) + 2) (by omega) ∧
            ∫⁻ ω, ∫⁻ e, Fsph N (e, ω) ∂sphereProb d ∂M.P.toMeasure =
              dissipationMoment M μ (p / 2) ((N : ℤ) + 2) (by omega)) ∧
          Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Ftr N ω ∂M.P.toMeasure) *
              ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 ((ξe p - γ * (p / 2) : ℝ) : EReal)) ∧
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Fdir ξ N ω ∂M.P.toMeasure) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 ((ξe p - γ * (p / 2) : ℝ) : EReal))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
            Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                (inviscidSpatialAvg p 0 (-((N : ℤ) + 2)) (by omega) ξ ω)) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
          (∀ p (hp : p ∈ Set.Icc p0 P), 0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal))) ∧
          ∀ (j : ℕ) (z : Fin d → ℤ) (_hj : 2 ≤ j),
            cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
            (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
              0 < slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
              Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                  (cellAvg (cellIndex d (-((j : ℤ) + N)) (-(j : ℤ))) fun y ↦
                    Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0
                      (latticePt (-(j : ℤ)) z + latticePt (-((j : ℤ) + N)) y)
                      (-((j : ℤ) + N)) ω) ξ) ^ p)) *
                  ((((j : ℝ) + N) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
            ∀ p (hp : p ∈ Set.Icc p0 P),
              0 < traceMeasure (μ ω) hA (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP
  obtain ⟨γ₁, C, h₁, hC, H₁⟩ := Join.exists_pressure_exponent d hd cstar hcstar κ hκ ((1 + p0) / 2) (P + 1) (by linarith)
  obtain ⟨γ₂, h₂, H₂⟩ := EnergyLimit.isDissipationExponent_of_exponent d hd cstar hcstar P
  obtain ⟨γ₃, h₃, H₃⟩ := EnergyLimit.exists_energy_measurable_finite d hd cstar hcstar
  obtain ⟨γ₄, h₄, H₄⟩ := EnergyLimit.energy_tendsto_of_exponent d hd cstar hcstar P
  obtain ⟨γ₅, h₅, H₅⟩ := Almost.exists_ae_limits_of_window d hd cstar hcstar κ hκ hW p0 P hp0
  obtain ⟨e', he⟩ := exexist_unit_vec d hd
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), C, by positivity, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  intro h M hM hrot
  obtain ⟨ξe, hexp, hval, hlim, hconv, hbound⟩ := H₁ γ hγ hle₁ M hM hrot
  have hI : Set.Icc p0 P ⊆ Set.Icc ((1 + p0) / 2) (P + 1) := Set.Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨ξe, fun p hp ↦ hexp p (hI hp), fun p hp ↦ hval p (hI hp), fun p hp ↦ hlim p (hI hp),
    hconv.subset hI (convex_Icc _ _), fun p hp ↦ hbound p (hI hp), fun q hq ↦ ?_, fun μ hμ ↦ ⟨fun p hp ↦ ?_, ?_⟩⟩
  · exact H₂ γ hγ hle₂ M hM hrot q ⟨by linarith [hq.1], hq.2⟩ e' he _
      (hlim (2 * q) (hI ⟨by linarith [hq.1], by linarith [hq.2]⟩) e' he)
  · intro hq Ftr Fdir Fsph
    obtain ⟨m1, m2, m3⟩ := H₃ γ hγ hle₃ M hM hrot μ hμ p0 P hp0 p hp
    obtain ⟨t1, t2⟩ := H₄ γ hγ hle₄ M hM hrot μ hμ p0 hp0 p hp e' he _ (hlim p (hI hp) e' he)
    exact ⟨m1, m2, m3, t1, t2⟩
  · exact H₅ γ hγ hle₅ M hM hrot ξe hconv hlim μ hμ

end

end ScalarMultifractal.Pressure
