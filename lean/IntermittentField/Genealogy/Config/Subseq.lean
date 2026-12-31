module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-! # Subsequences with convergent scale ratios (Step 2 of Lemma 9.2, 06:66)

A finite family of sequences in `[-∞, ∞]` has a common subsequence along which all converge. -/

public section

open Filter Topology

namespace IntermittentField

/-- A finite family of `EReal`-valued sequences has a common convergent subsequence. -/
theorem gnsplit_exists_subseq {ι : Type*} [Finite ι] (a : ι → ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ L : EReal, Tendsto (fun N ↦ a i (φ N)) atTop (𝓝 L) := by
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq (fun N i ↦ a i N)
  exact ⟨φ, hφ, fun i ↦ ⟨x i, tendsto_pi_nhds.1 hx i⟩⟩

end IntermittentField
