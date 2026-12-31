module

public import QuenchedIntermittency.Frozen.Defs.SkewC2
public import QuenchedIntermittency.Flat.AN.Gaussian.Shepard
import QuenchedIntermittency.Flat.Banach.Closed
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Dual functionals of `𝓑 = SkewC2 d` as limits of point evaluations of the triple

Every `ℓ ∈ 𝓑*` extends (Hahn–Banach) to the ambient `C2Triple d`, where by `qianG_shepard` it is, at
every point, a limit of finite combinations of point evaluations of the three components
`(b, ∂b, ∂²b)` of the triple (`07-flat.tex:98-100`). -/

public section

open Filter Topology Homogenization

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The point evaluations `b ↦ a (b_k x)` of the three components of a triple, `a` a continuous
linear functional on the finite-dimensional value space. -/
@[expose] def qianGEval (d : ℕ) : Set (C2Triple d → ℝ) :=
  {φ | (∃ (x : Metric.closedBall (0 : Vec d) (1 / 2)) (a : StrongDual ℝ (Fin d → Fin d → ℝ)),
        φ = fun b ↦ a (b.1 x)) ∨
    (∃ (x : Metric.closedBall (0 : Vec d) (1 / 2)) (a : StrongDual ℝ (Fin d → Fin d → Fin d → ℝ)),
        φ = fun b ↦ a (b.2.1 x)) ∨
    (∃ (x : Metric.closedBall (0 : Vec d) (1 / 2))
        (a : StrongDual ℝ (Fin d → Fin d → Fin d → Fin d → ℝ)), φ = fun b ↦ a (b.2.2 x))}

/-- Every `ℓ ∈ 𝓑*` is, at every `b ∈ 𝓑`, a limit of finite combinations of point evaluations of the
three components of the triple. -/
theorem qianG_dual (ℓ : StrongDual ℝ (SkewC2 d)) :
    ∃ s : ℕ → C2Triple d → ℝ, (∀ n, s n ∈ Submodule.span ℝ (qianGEval d)) ∧
      ∀ b : SkewC2 d, Tendsto (fun n ↦ s n b) atTop (𝓝 (ℓ b)) := by
  have : CompactSpace (Metric.closedBall (0 : Vec d) (1 / 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨ℓ', hℓ', -⟩ := exists_extension_norm_eq (skewC2Submodule d) ℓ
  obtain ⟨s0, hs0, hl0⟩ := qianG_shepard (ℓ'.comp (ContinuousLinearMap.inl ℝ _ (_ × _)))
  obtain ⟨s1, hs1, hl1⟩ := qianG_shepard
    (ℓ'.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)))
  obtain ⟨s2, hs2, hl2⟩ := qianG_shepard
    (ℓ'.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)))
  refine ⟨fun n b ↦ s0 n b.1 + s1 n b.2.1 + s2 n b.2.2, fun n ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨t0, a0, h0⟩ := hs0 n
    obtain ⟨t1, a1, h1⟩ := hs1 n
    obtain ⟨t2, a2, h2⟩ := hs2 n
    have e : (fun b : C2Triple d ↦ s0 n b.1 + s1 n b.2.1 + s2 n b.2.2) =
        (∑ p ∈ t0, fun b : C2Triple d ↦ a0 p (b.1 p)) + (∑ p ∈ t1, fun b : C2Triple d ↦ a1 p (b.2.1 p)) +
          ∑ p ∈ t2, fun b : C2Triple d ↦ a2 p (b.2.2 p) := by
      funext b; simp [h0, h1, h2]
    show (fun b : C2Triple d ↦ s0 n b.1 + s1 n b.2.1 + s2 n b.2.2) ∈ _
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun p _ ↦ ?_)
      (Submodule.sum_mem _ fun p _ ↦ ?_)) (Submodule.sum_mem _ fun p _ ↦ ?_)
    · exact Submodule.subset_span (Or.inl ⟨p, a0 p, rfl⟩)
    · exact Submodule.subset_span (Or.inr (Or.inl ⟨p, a1 p, rfl⟩))
    · exact Submodule.subset_span (Or.inr (Or.inr ⟨p, a2 p, rfl⟩))
  · have := ((hl0 (b : C2Triple d).1).add (hl1 (b : C2Triple d).2.1)).add (hl2 (b : C2Triple d).2.2)
    have e : ((ℓ'.comp (ContinuousLinearMap.inl ℝ _ (_ × _))) (b : C2Triple d).1 +
        (ℓ'.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)))
          (b : C2Triple d).2.1) +
        (ℓ'.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)))
          (b : C2Triple d).2.2 = ℓ b := by
      rw [← hℓ' b]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ← map_add]
      congr 1
      ext <;> simp
    rwa [e] at this

end QuenchedIntermittency
