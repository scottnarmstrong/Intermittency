module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Stationary.Laws.Empirical
public import ScalarMultifractal.Stationary.Laws.Exact
public import ScalarMultifractal.Stationary.Laws.ShellDigits
public import ScalarMultifractal.Stationary.Laws.TriadicLaw
public import ScalarMultifractal.Stationary.State.Tight
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.typical_points

/-! # Stationary laws at a typical point (Proposition `p.typical.stationary`)

Source: `sections/10b-heights.tex:11-18`. The chain of the states at the visited cubes starts at `A_*`, the
central cube of scale `-2`, with the law of the triadic address under the normalized energy measure and with
the shells seen from `A_*`. The proposition collects Steps 1-7 on one event of probability one. -/

public section

open MeasureTheory Filter Topology Set PiNat InformationTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Exports IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.One.Pair (Digit digitVal centre point cellLaw continuous_point triadicLaw)
open scoped ENNReal

namespace ScalarMultifractal.Stationary

variable {d : ℕ}

/-- The laws of the triadic addresses have the Borel σ-algebra (a shortcut for the instance search). -/
instance borelSpace_triadicLaws : BorelSpace (ProbabilityMeasure (ℕ → Digit d)) :=
  One.Pair.borelSpace_probabilityMeasure

/-- The laws of the triadic addresses form a Polish space (a shortcut for the instance search). -/
instance polishSpace_triadicLaws : PolishSpace (ProbabilityMeasure (ℕ → Digit d)) := polishSpace_laws

/-- The digits `{-1, 0, 1}^d` as vectors. -/
@[expose] noncomputable def digitVec (i : Digit d) : Vec d := fun j ↦ (digitVal (i j) : ℝ)

/-- The kernel of the chain of the states at the visited cubes. -/
noncomputable abbrev triadicKernel (d : ℕ) :
    ProbabilityTheory.Kernel (State (Digit d) (ℤ → ShellField d)) (State (Digit d) (ℤ → ShellField d)) :=
  chainKernel (fun i ↦ childShells (digitVec i)) fun i ↦ continuous_childShells (digitVec i)

/-- The state at `A_*`: the law of the triadic address under `ρ|_{A_*} / ρ(A_*)`, and the shells. -/
@[expose] noncomputable def startState (γ : ℝ) (ω : ℤ → ShellField d) (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
    (h0 : ρ (cube 0 (-2)) ≠ 0) : State (Digit d) (ℤ → ShellField d) :=
  (triadicLaw ρ h0, cubeShells γ ω (-2) 0)

private theorem logb_card_digit (d : ℕ) : Real.logb 3 (Fintype.card (Digit d)) = d := by
  have h : Fintype.card (Digit d) = 3 ^ d := by simp [Digit]
  rw [h, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Proposition `p.typical.stationary`.** For `γ ≤ γ₀`, let `μ_q` be the dissipation exponents, with the
one-sided derivatives `m_±` at `q = 1`, so that `T'_±(1) = d - m_±`. Almost surely, on one event for the trace
measure and all directional measures `ρ` with `ρ(A_*) > 0`:
the averaged laws of the states are tight;
every attainable law `Q` is stationary, the normalized measure of `Q`-almost every state is exact dimensional
of a dimension `ψ` which is constant along the chain and has the mean `∫ H₃ dQ`, and the law of `k`
consecutive pairs (shell `s = 0`, digit) has the relative entropy at most `k (d - ∫ H₃ dQ) log 3` with
respect to `(ρ₀ ⊗ u)^k`;
the mean entropies of the attainable laws form the interval `[T'_+(1), T'_-(1)]`;
for almost every address every limit of its empirical laws is attainable, and its mean entropy is the limit of
`-n⁻¹ log₃ P([α|n])` along the subsequence;
and the normalized measure of a state is the normalized measure `p_Q` of the visited cell. The shells of the
state are those seen from this cell, by `states_snd_cubeShells`. -/
theorem exists_typical_stationary (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (μe : ℝ → ℝ) (mplus mminus : ℝ), (∀ q ∈ Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (μe q)) →
        HasDerivWithinAt μe mplus (Ioi 1) 1 → HasDerivWithinAt μe mminus (Iio 1) 1 →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
          (h0 : energyMeasureOf s (μ ω) hA (cube 0 (-2)) ≠ 0),
          let θ : Digit d → (ℤ → ShellField d) → (ℤ → ShellField d) := fun i ↦ childShells (digitVec i)
          let P : AddressLaw (Digit d) := triadicLaw (energyMeasureOf s (μ ω) hA) h0
          let x : State (Digit d) (ℤ → ShellField d) := startState M.gamma ω (energyMeasureOf s (μ ω) hA) h0
          IsTightMeasureSet {Q : Measure (State (Digit d) (ℤ → ShellField d)) |
            ∃ (R : AddressLaw (Digit d)) (n : ℕ), n ≠ 0 ∧ Q = avgLaw θ x R n} ∧
          (∀ Q : ProbabilityMeasure (State (Digit d) (ℤ → ShellField d)), IsAttainable θ x Q →
            (triadicKernel d).Invariant (Q : Measure (State (Digit d) (ℤ → ShellField d))) ∧
            (∃ ψ : State (Digit d) (ℤ → ShellField d) → ℝ, Measurable ψ ∧ Integrable ψ Q ∧
              (∀ᵐ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))),
                ∀ᵐ α ∂(y.1 : Measure (ℕ → Digit d)), ∀ n, ψ (states θ y α n) = ψ y) ∧
              (∀ᵐ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))),
                IsExactDimensional ((y.1 : Measure (ℕ → Digit d)).map point) (ψ y)) ∧
              ∫ y, ψ y ∂(Q : Measure (State (Digit d) (ℤ → ShellField d))) =
                ∫ y, digitEntropy y.1 ∂(Q : Measure (State (Digit d) (ℤ → ShellField d)))) ∧
            ∀ k : ℕ, klDiv (shellDigitLaw digitVec (Q : Measure (State (Digit d) (ℤ → ShellField d))) k)
              (Measure.pi fun _ ↦ (ShellField.zeroShellLaw M.P).toMeasure.prod (uniformDigit (Digit d))) ≤
              ENNReal.ofReal (k * (d - ∫ y, digitEntropy y.1
                ∂(Q : Measure (State (Digit d) (ℤ → ShellField d)))) * Real.log 3)) ∧
          {t | ∃ Q, IsAttainable θ x Q ∧ t = ∫ y, digitEntropy y.1
              ∂(Q : Measure (State (Digit d) (ℤ → ShellField d)))} = Icc (d - mplus) (d - mminus) ∧
          (∀ᵐ α ∂(P : Measure (ℕ → Digit d)), ∀ (φ : ℕ → ℕ)
            (Q : ProbabilityMeasure (State (Digit d) (ℤ → ShellField d))), StrictMono φ →
              Tendsto (fun k ↦ empiricalLaw θ x α (φ k)) atTop (𝓝 Q) → IsAttainable θ x Q ∧
              Tendsto (fun k ↦ (φ k : ℝ)⁻¹ * -Real.logb 3 ((P : Measure (ℕ → Digit d)).real (cylinder α (φ k))))
                atTop (𝓝 (∫ y, digitEntropy y.1 ∂(Q : Measure (State (Digit d) (ℤ → ShellField d)))))) ∧
          ∀ (α : ℕ → Digit d) (n : ℕ), (P : Measure (ℕ → Digit d)) (cylinder α n) ≠ 0 →
            ((states θ x α n).1 : Measure (ℕ → Digit d)).map point =
              cellLaw (energyMeasureOf s (μ ω) hA) (-2 - (n : ℤ)) (centre α n) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, _, hγ₁, -, H₁⟩ := typical_points d hd cstar hcstar (3 / 4) (by norm_num)
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μe mplus mminus hμe hp hm μ hμ ↦ ?_⟩
  obtain ⟨hle1, hle2⟩ := le_min_iff.1 hle
  obtain ⟨ξe, -, hξ, -, -, _, _, -, -, -, -, -, -, H⟩ := H₁ γ hγ hle1 M hM hrot
  filter_upwards [H μ hμ, H₂ γ hγ hle2 M hM hrot μ hμ, ae_isTightMeasureSet_avgLaw (A := Digit d) M digitVec (-2) 0,
    ae_exists_subseq_tendsto_avgLaw (A := Digit d) M digitVec (-2) 0,
    ae_klDiv_shellDigitLaw_le (A := Digit d) M digitVec (-2) 0] with ω h1 h2 h3 h4 h5
  obtain ⟨hA, h1, -⟩ := h1
  obtain ⟨_, h2⟩ := h2
  refine ⟨hA, fun s h0 ↦ ?_⟩
  intro θ P x
  have hθ (i : Digit d) : Continuous (θ i) := continuous_childShells _
  have hfaces := (h2 s).2.1
  have htight : IsTightMeasureSet {Q : Measure (State (Digit d) (ℤ → ShellField d)) |
      ∃ (R : AddressLaw (Digit d)) (n : ℕ), n ≠ 0 ∧ Q = avgLaw θ x R n} := h3.subset <| by
    rintro _ ⟨R, n, hn, rfl⟩
    exact ⟨P, R, n, hn, rfl⟩
  refine ⟨htight, fun Q hQ ↦ ⟨hQ.invariant hθ, exists_dimension hθ (hQ.invariant hθ), fun k ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine (h5 P Q hQ k).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [logb_card_digit]
    ring
  · refine setOf_entropy_attainable_eq_Icc (T := fun q ↦ (d : ℝ) * (q - 1) - μe q) ?_ ?_ ?_ (h4 P)
    · filter_upwards [Icc_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 5 / 4 by norm_num)] with q hq
      have h6 := (h1 s).1.1 q hq (pos_iff_ne_zero.2 h0)
      rw [← (hξ q hq).2 _ (hμe q hq)] at h6
      exact tendsto_wordPressure_triadicLaw hfaces h0 (by linarith [hq.1]) h6
    all_goals
      have h7 : HasDerivAt (fun q : ℝ ↦ (d : ℝ) * (q - 1)) d 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (d : ℝ)
    · exact h7.hasDerivWithinAt.sub hp
    · exact h7.hasDerivWithinAt.sub hm
  · let S : Set (ProbabilityMeasure (State (Digit d) (ℤ → ShellField d))) := {Q | ∃ R n, n ≠ 0 ∧ Q = avgLaw θ x R n}
    have hS : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet <| htight.subset <| by
      rintro _ ⟨_, ⟨R, n, hn, rfl⟩, rfl⟩
      exact ⟨R, n, hn, rfl⟩
    exact ae_isAttainable_of_tendsto_empiricalLaw hS fun R n hn ↦ subset_closure ⟨R, n, hn, rfl⟩
  · intro α n hα
    rw [states_fst]
    exact map_point_condLaw_triadicLaw hfaces h0 hα

end ScalarMultifractal.Stationary
