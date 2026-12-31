module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_Pairs

/-! # `Flat.qiholder_graph`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The graph of the difference-quotient map `u ↦ (u, (u x - u y) / dist x y ^ α)`. -/
@[expose] def qiholder_graph (K : Type*) [MetricSpace K] (α : ℝ) :
    Submodule ℝ (WithLp 1 ((K →ᵇ ℝ) × (qiholder_Pairs K →ᵇ ℝ))) where
  carrier := {w | ∀ p : qiholder_Pairs K,
    w.snd p = (w.fst p.1.1 - w.fst p.1.2) / dist p.1.1 p.1.2 ^ α}
  zero_mem' p := by simp
  add_mem' {a b} ha hb p := by
    simp only [WithLp.add_snd, WithLp.add_fst, BoundedContinuousFunction.add_apply, ha p, hb p]
    ring
  smul_mem' c a ha p := by
    simp only [WithLp.smul_snd, WithLp.smul_fst, BoundedContinuousFunction.coe_smul, smul_eq_mul,
      ha p]
    ring

end QuenchedIntermittency.Flat
