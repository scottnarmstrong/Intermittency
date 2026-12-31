module

public import QuenchedIntermittency.Flat.Analytic.Step1.Operator
public import IntermittentField.Inviscid.Limit.Linear
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.Topology.Sequences

/-! # Identifying the little Hölder limit with the inviscid solution

For Proposition 9.2, Step 6, the positive-viscosity solutions have representatives
in the little Hölder space. The inviscid-limit predicate identifies their
pointwise limits. A common stronger Hölder bound, as for the unperturbed
profiles of Step 4, also gives convergence in the little Hölder norm.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem qiflatC_continuous_eval (x : qiholder_Dbar d) :
    Continuous (fun w : qiLittleHolder d ↦ w x) :=
  ((continuous_eval_const x).comp
    (qiholder_toBCF (K := qiholder_Dbar d) (α := 1 / 2)).continuous).comp continuous_subtype_val

private theorem qiflatC_eval_tendsto
    {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ} (hu : IsInviscidLimit 0 ξ ω u)
    {ν : ℕ → {v : ℝ // 0 < v}} (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))))
    {w : ℕ → qiLittleHolder d}
    (hw : ∀ k, (fun x ↦ w k (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube 0 0)] ivlim_sol 0 ξ ω (ν k))
    (x : qiholder_Dbar d) : Tendsto (fun k ↦ w k x) atTop (𝓝 (u x)) := by
  obtain ⟨hc, _, ht⟩ := ivlim_isInviscidLimit_iff.1 hu
  have hx : (x : Vec d) ∈ closure (cube (0 : Vec d) 0) := by
    rw [qiflatS1_closure_cube]
    exact x.2
  have hclamp : qiflatS1_clamp (x : Vec d) = x := Subtype.ext (qiflatS1_clamp_of_mem x.2)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (ht.comp hν) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (half_pos hε))] with k hk
  have hwc : Continuous (fun y ↦ w k (qiflatS1_clamp y)) :=
    (qiholder_toBCF (w k).1).continuous.comp qiflatS1_continuous_clamp
  have he : eLpNorm (fun y ↦ w k (qiflatS1_clamp y) - u y) ⊤ (volume.restrict (cube 0 0)) ≤
      ENNReal.ofReal (ε / 2) := (le_of_eq (eLpNorm_congr_ae ((hw k).mono
        fun y hy ↦ congrArg (· - u y) hy))).trans hk
  have hb := ivlim_abs_le_of_linf (hwc.sub hc).continuousOn (half_pos hε).le he x hx
  change |w k (qiflatS1_clamp x) - u x| ≤ ε / 2 at hb
  rw [hclamp] at hb
  exact lt_of_le_of_lt (by rwa [Real.dist_eq]) (half_lt_self hε)

/-- Step 6(ii). If the representatives along a sequence of positive viscosities
converge in the little Hölder norm, their limit is the inviscid solution on the
closed cube, for any sample at which the inviscid limit exists. -/
theorem qiflatC_eq_inviscidLimit
    {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ} (hu : IsInviscidLimit 0 ξ ω u)
    {ν : ℕ → {v : ℝ // 0 < v}} (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))))
    {w : ℕ → qiLittleHolder d} {w₀ : qiLittleHolder d} (ht : Tendsto w atTop (𝓝 w₀))
    (hw : ∀ k, (fun x ↦ w k (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube 0 0)] ivlim_sol 0 ξ ω (ν k)) :
    ∀ x : qiholder_Dbar d, w₀ x = u x := fun x ↦
  tendsto_nhds_unique ((qiflatC_continuous_eval x).tendsto w₀ |>.comp ht)
    (qiflatC_eval_tendsto hu hν hw x)

/-- A family of unperturbed viscous solutions with uniformly bounded sup and
stronger Hölder norms converges to the inviscid solution in the little Hölder
norm along the full viscosity sequence. -/
theorem qiflatC_exists_tendsto_inviscidLimit
    {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ} (hu : IsInviscidLimit 0 ξ ω u)
    {ν : ℕ → {v : ℝ // 0 < v}} (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))))
    {w : ℕ → qiLittleHolder d}
    (hw : ∀ k, (fun x ↦ w k (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube 0 0)] ivlim_sol 0 ξ ω (ν k))
    {α M L : ℝ} (hα : 1 / 2 < α) (hM : ∀ k x, |w k x| ≤ M)
    (hL : ∀ k x y, |w k x - w k y| ≤ L * dist x y ^ α) :
    ∃ w₀ : qiLittleHolder d, Tendsto w atTop (𝓝 w₀) ∧ ∀ x : qiholder_Dbar d, w₀ x = u x := by
  have hK := qiholder_isCompact_little (d := d) hα M L
  have hmem k : w k ∈ {v : qiLittleHolder d |
      (∀ x, |v x| ≤ M) ∧ ∀ x y, |v x - v y| ≤ L * dist x y ^ α} := ⟨hM k, hL k⟩
  obtain ⟨w₀, _, φ, hφ, hφlim⟩ := hK.tendsto_subseq hmem
  have he := qiflatC_eq_inviscidLimit hu (hν.comp hφ.tendsto_atTop) hφlim (fun k ↦ hw (φ k))
  refine ⟨w₀, hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) ?_, he⟩
  intro v _ hv
  apply qiflatA_ext
  intro x
  obtain ⟨ψ, hψ, hψlim⟩ := hv.tendsto_subseq
  exact (tendsto_nhds_unique ((qiflatC_continuous_eval x).tendsto v |>.comp hψlim)
    ((qiflatC_eval_tendsto hu hν hw x).comp hψ.tendsto_atTop)).trans (he x).symm

end QuenchedIntermittency.Flat
