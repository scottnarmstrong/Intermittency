module

public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-! # A closed subspace of a separable Banach space is a countable intersection of kernels

Hahn–Banach on the separable quotient `E ⧸ H` (*Quenched intermittency*, route of `07-flat.tex`,
Lemma 9.4; used for `μ (closure (span h)) = 1` in `Gauss/Field/Basis.lean`). -/

public section

open TopologicalSpace Set

namespace QuenchedIntermittency.Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]

/-- A closed subspace `H` of a separable real normed space `E` is the common kernel of a sequence of
continuous functionals vanishing on `H`. -/
theorem qigfield_exists_dual_seq_ker (H : Submodule ℝ E) (hH : IsClosed (H : Set E)) :
    ∃ a : ℕ → StrongDual ℝ E, (∀ n, ∀ x ∈ H, a n x = 0) ∧ ∀ x, (∀ n, a n x = 0) → x ∈ H := by
  have := hH
  let q : E →L[ℝ] E ⧸ H := (Submodule.mkQ H).mkContinuous 1 (fun x => by
    simpa using Submodule.Quotient.norm_mk_le (S := H) x)
  have hq : ∀ x, q x = Submodule.Quotient.mk x := fun _ => rfl
  have : SeparableSpace (E ⧸ H) :=
    (Submodule.Quotient.mk_surjective H).denseRange.separableSpace q.continuous
  choose g hg1 hg2 using fun n => exists_dual_vector'' ℝ (denseSeq (E ⧸ H) n)
  refine ⟨fun n => (g n).comp q, fun n x hx => ?_, fun x hx => ?_⟩
  · simp [hq, (Submodule.Quotient.mk_eq_zero H).2 hx]
  · by_contra hxH
    have hne : q x ≠ 0 := by
      rw [hq]; exact fun h => hxH ((Submodule.Quotient.mk_eq_zero H).1 h)
    have hpos : 0 < ‖q x‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := (denseRange_denseSeq (E ⧸ H)).exists_dist_lt (q x) (half_pos hpos)
    set y := denseSeq (E ⧸ H) n
    have h1 : |g n (q x - y)| ≤ ‖q x - y‖ := by
      rw [← Real.norm_eq_abs]
      exact ((g n).le_opNorm _).trans (by nlinarith [norm_nonneg (q x - y), hg1 n])
    have h2 : g n (q x) = 0 := hx n
    have h3 : g n (q x) = g n y + g n (q x - y) := by simp
    have h6 : ‖q x‖ - ‖y‖ ≤ ‖q x - y‖ := by simpa using norm_sub_norm_le (q x) y
    rw [hg2 n] at h3
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h3
    rw [dist_eq_norm] at hn
    linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]

end QuenchedIntermittency.Gauss
