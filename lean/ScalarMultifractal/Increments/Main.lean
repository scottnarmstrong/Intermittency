module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Projections.Face
import QuenchedIntermittency.Ext.Good.Subquadratic
import ScalarMultifractal.Increments.Ball
import ScalarMultifractal.Increments.Lower
import ScalarMultifractal.Increments.OscillationRate
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Increments.Upper
import ScalarMultifractal.Oscillation.Recursion.Iterate
import ScalarMultifractal.Pressure.Main

/-!
# Oscillations and increments (Proposition 6.5)

Source: `sections/06-pressure.tex:93-108`, proof of part (b) in `:171-179`. Part (a) is
`Oscillation.Recursion.exists_sum_osc_le`. For part (b), Theorem 3.6 is used on the interval `[(1 + p₀)/2, P + 1]`: its
part (b) on a cell charged by `μ_ξ` bounds the `L²` deviations from below (`Lower`), the annealed bound gives the upper
bound of the oscillations (`Upper`), and these two give the rates of the oscillations and of the increments (`Rates`,
`OscillationRate`, `Ball`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Increments

noncomputable section

/-- **Proposition 6.5 (oscillations and increments).** The statement and its conventions are those of
`ScalarMultifractal.oscillations_increments`. -/
theorem oscillations_increments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, ∀ hp0 : 1 < p0, p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      (∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∃ CK : ℝ, 0 < CK ∧ ∃ N0 : ℕ, ∃ _hN0 : 2 ≤ N0,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p ∈ Set.Icc p0 P,
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ N : ℕ, ∀ hN : N0 ≤ N,
          let cells : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧
            (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩ K).Nonempty}
          let oscI : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
            (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam
              (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p
          (∀ y ∈ cells, AEMeasurable (oscI y) M.P.toMeasure) ∧
          inviscidStructureFn M e' p N (by omega) < ⊤ ∧
          ∑ᶠ y ∈ cells, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
              ∫⁻ ω, oscI y ω ∂M.P.toMeasure ≤
            ENNReal.ofReal (CK * ((N : ℝ) + 3) ^ CK) *
              inviscidStructureFn M e' p N (by omega)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ _hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
        ContinuousOn (inviscidSolution 0 ξ ω) (closure (cube 0 0)) ∧
        ∀ p (hp : p ∈ Set.Icc p0 P),
        Tendsto (fun N : ℕ ↦ ENNReal.log
            ((∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega),
                (ENNReal.ofReal ((3 : ℝ) ^ (N + 2)) * Metric.ediam (inviscidSolution 0 ξ ω '' Q)) ^ p) /
              ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) *
            ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal)) ∧
        let R := Set.Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ))
        let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
        let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          ⟨WithLp.toLp 2 ξ, by
            rw [Metric.mem_sphere, dist_zero_right]
            exact hξ⟩
        let J : R → ℝ≥0∞ := fun r ↦
          let Br := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r.1
          (volume Br)⁻¹ *
            ∫⁻ z : Br, ENNReal.ofReal
              (inviscidIncrement hd p ((zero_lt_one.trans hp0).trans_le hp.1)
                e ⟨z.1, Metric.mem_closedBall.mpr
                  ((Metric.mem_ball.mp z.2).le.trans r.2.2)⟩ ω)
              ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
        Tendsto (fun r : R ↦ ENNReal.log (J r) * (((Real.log r.1)⁻¹ : ℝ) : EReal))
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP2
  obtain ⟨γ₁, _, hγ₁, -, H₁⟩ := Pressure.pressure_fixed_intensity_of_window d hd cstar hcstar κ hκ
    (by
      obtain ⟨C₆, c₀, Cα, C₁, C, k₀, Δ, -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, H⟩ :=
        qgood_lower_bound_interior_lt_two d hd cstar hcstar κ hκ
      exact ⟨C₆, c₀, Cα, C₁, C, k₀, Δ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun Cmol h ↦ (H Cmol h).imp fun _ h ↦ h.imp fun _ h ↦
        ⟨h.1, h.2.1, fun γ hγ M hM hrot e' he p hp ↦ h.2.2 γ hγ.1 hγ.2 M hM hrot e' he p hp.le⟩⟩)
    ((1 + p0) / 2) (P + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₂, hγ₂, H₂⟩ := Oscillation.Recursion.exists_sum_osc_le d hd cstar hcstar P (by linarith)
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_ae_oscSum_le d hd cstar hcstar (P + 1) (by linarith)
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_ae_deviation_ge d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  refine ⟨fun K hK hKD ↦ ?_, fun M hM hrot ↦ ?_⟩
  · obtain ⟨CK, hCK, N0, hN0, H⟩ := H₂ γ hγ hle.1.2 K hK hKD
    exact ⟨CK, hCK, N0, hN0, fun M hM hrot ξ hξ p hp ↦ H M hM hrot ξ hξ p ⟨hp0.le.trans hp.1, hp.2⟩⟩
  obtain ⟨ξe, hval, hS, hlim, hconv, -, -, H₁⟩ := H₁ γ hγ hle.1.1 M hM hrot
  have hsub : Set.Icc p0 P ⊆ Set.Icc ((1 + p0) / 2) (P + 1) := Set.Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨ξe, fun p hp ↦ hval p (hsub hp), fun μ hμ ↦ ?_⟩
  have he : Book.Ch02.vecNorm (Pi.single 0 1 : Vec d) = 1 := bkrem_vecNorm_single 0
  have hup := H₃ γ hγ hle.2.1 M hM hrot ((1 + p0) / 2) (P + 1) (by linarith) (by linarith) le_rfl ξe hconv (Pi.single 0 1) he
    (fun p hp N hN ↦ (hS p hp _ he N hN).2) fun p hp ↦ hlim p hp _ he
  filter_upwards [(H₁ μ hμ).2, hup, H₄ γ hγ hle.2.2 M hM hrot μ hμ] with ω ⟨hA, _, _, hU⟩ hup hlow
  refine ⟨hA, fun ξ hξ hpos ↦ ?_⟩
  have hu := continuous_inviscidSolution 0 ξ ω
  refine ⟨hu.continuousOn, fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := hp0.le.trans hp.1
  have hrates := eventually_rates hu hp1 (hup ξ hξ p (hsub hp)) (hlow ξ hξ hpos p (by linarith) (ξe p)
    fun j z hj hUA hUpos ↦ ((hU j z hj hUA).1 p (hsub hp) ξ hξ hUpos).2)
  refine ⟨?_, ?_⟩
  · have h := tendsto_oscillation_rate (zero_le_one.trans hp1) fun ε hε ↦ (hrates ε hε).mono fun _ h ↦ h.1
    rwa [sub_add_cancel] at h
  · intro R rZero e J
    have hJ : J = fun r ↦ ballMean (inviscidSolution 0 ξ ω) p r.1 :=
      funext fun r ↦ lintegral_inviscidIncrement_eq hd _ e r.2.2 ω
    obtain ⟨K, j, hK0, hK, h⟩ := exists_ballMean_shell d
    rw [hJ, ← neg_sub]
    exact tendsto_log_slope_of_shells hK0 hK j (fun N r ↦ h _ p N r.1) fun ε hε ↦ (hrates ε hε).mono fun _ h ↦ h.2

end

end ScalarMultifractal.Increments
