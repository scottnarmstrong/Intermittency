module

public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Energy of a sum of centred independent updates

`sections/06-pf-brownian.tex:19` (Step 2): the sum `∑ U_j W_j` of matrices `U_j`, centred and
independent of the past `Pa j`, against `W_j` known at `Pa j`, has squared Frobenius energy at most
`∑ energy U_j * energy W_j` (orthogonality of martingale differences). This is the discrete route
that replaces the stochastic integral.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Energy of a sum `∑_{j<N} U_j W_j`, `U_j` centred and independent of the past `Pa j` at which
`W_j` and all earlier terms are known. -/
theorem itoEx_energy_sum_le [IsProbabilityMeasure P] {Pa Fu : ℕ → MeasurableSpace Ω} {N : ℕ}
    {U W : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hind : ∀ j < N, Indep (Fu j) (Pa j) P) (hU : ∀ j < N, Measurable[Fu j] (U j))
    (hW : ∀ j < N, Measurable[Pa j] (W j))
    (hUp : ∀ i j, i < j → j < N → Measurable[Pa j] (U i))
    (hWp : ∀ i j, i < j → j < N → Measurable[Pa j] (W i))
    (hUL : ∀ j < N, ∀ a b, MemLp (fun ω => U j ω a b) 2 P)
    (hWL : ∀ j < N, ∀ a b, MemLp (fun ω => W j ω a b) 2 P)
    (hmean : ∀ j < N, ∀ a b, ∫ ω, U j ω a b ∂P = 0) :
    (∀ a b, MemLp (fun ω => (∑ j ∈ range N, U j ω * W j ω) a b) 2 P) ∧
      energy P (fun ω => ∑ j ∈ range N, U j ω * W j ω) ≤
        ∑ j ∈ range N, energy P (U j) * energy P (W j) := by
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  suffices H : ∀ n ≤ N, (∀ a b, MemLp (fun ω => (∑ j ∈ range n, U j ω * W j ω) a b) 2 P) ∧
      energy P (fun ω => ∑ j ∈ range n, U j ω * W j ω) ≤
        ∑ j ∈ range n, energy P (U j) * energy P (W j) from H N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun a b => by simp, ?_⟩
    simp [energy, frobNorm, frob]
  | succ n ih =>
    intro hn
    obtain ⟨hD, hE⟩ := ih (Nat.le_of_succ_le hn)
    have hnN : n < N := hn
    have hmD : Measurable[Pa n] (fun ω => ∑ j ∈ range n, U j ω * W j ω) :=
      Finset.measurable_sum _ fun j hj =>
        (hUp j n (mem_range.1 hj) hnN).mul (hWp j n (mem_range.1 hj) hnN)
    have hI : IndepFun (U n) (fun ω => (∑ j ∈ range n, U j ω * W j ω, W n ω)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hind n hnN)
        (hU n hnN).comap_le) (hmD.prodMk (hW n hnN)).comap_le
    have hUW : IndepFun (U n) (W n) P := hI.comp measurable_id measurable_snd
    have h1 := energy_add_indep_mul_le hI (hUL n hnN) hD (hWL n hnN) (hmean n hnN)
    simp only [sum_range_succ]
    refine ⟨fun a b => (hD a b).add (memLp_indep_mul hUW (hUL n hnN) (hWL n hnN) a b), ?_⟩
    exact h1.trans (by linarith only [hE])

end MatrixChaos
