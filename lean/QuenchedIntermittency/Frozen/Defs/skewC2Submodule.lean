module

public import QuenchedIntermittency.Frozen.Defs.IsSkewC2
public import QuenchedIntermittency.Frozen.extendCube_add
public import QuenchedIntermittency.Frozen.extendCube_smul
public import QuenchedIntermittency.Frozen.gradOfPartials_add
public import QuenchedIntermittency.Frozen.gradOfPartials_smul

/-! # `skewC2Submodule`

Source: *Quenched intermittency*, `sections/01-statements.tex:163-167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `IsSkewC2` is a linear condition. -/
@[expose] def skewC2Submodule (d : ℕ) : Submodule ℝ (C2Triple d) where
  carrier := {b | IsSkewC2 b}
  zero_mem' := by
    refine ⟨fun x i k ↦ by simp, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have h0 : extendCube (⇑(0 : C2Triple d).1) = fun _ ↦ 0 := by
        funext y; simp [extendCube]
      have h1 : gradOfPartials (fun l ↦ (0 : C2Triple d).2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l) = 0 := by
        ext1 v; simp [gradOfPartials]
      rw [h0, h1]; exact hasFDerivAt_const _ x
    · have h0 : extendCube (⇑(0 : C2Triple d).2.1) = fun _ ↦ 0 := by
        funext y; simp [extendCube]
      have h1 : gradOfPartials (fun m l ↦ (0 : C2Triple d).2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) = 0 := by
        ext1 v; ext l i k; simp [gradOfPartials, Finset.sum_apply]
      rw [h0, h1]; exact hasFDerivAt_const _ x
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun x i k ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, ContinuousMap.add_apply, Pi.add_apply]
      rw [ha x i k, hb x i k]; ring
    · have e1 : extendCube (⇑(a + b).1) = extendCube (⇑a.1) + extendCube (⇑b.1) := by
        rw [← extendCube_add]; rfl
      have e2 : (fun l ↦ (a + b).2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l) =
          (fun l ↦ a.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l) +
            fun l ↦ b.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l := by
        funext l; simp
      rw [e1, e2, gradOfPartials_add]; exact (ha' x hx).1.add (hb' x hx).1
    · have e1 : extendCube (⇑(a + b).2.1) = extendCube (⇑a.2.1) + extendCube (⇑b.2.1) := by
        rw [← extendCube_add]; rfl
      have e2 : (fun m l ↦ (a + b).2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) =
          (fun m l ↦ a.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) +
            fun m l ↦ b.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m := by
        funext m l; simp
      rw [e1, e2, gradOfPartials_add]; exact (ha' x hx).2.add (hb' x hx).2
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun x i k ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
    · simp only [Prod.smul_fst, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [ha x i k]; ring
    · have e1 : extendCube (⇑(c • a).1) = c • extendCube (⇑a.1) := by
        rw [← extendCube_smul]; rfl
      have e2 : (fun l ↦ (c • a).2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l) =
          c • fun l ↦ a.2.1 ⟨x, Metric.ball_subset_closedBall hx⟩ l := by
        funext l; simp
      rw [e1, e2, gradOfPartials_smul]; exact (ha' x hx).1.const_smul c
    · have e1 : extendCube (⇑(c • a).2.1) = c • extendCube (⇑a.2.1) := by
        rw [← extendCube_smul]; rfl
      have e2 : (fun m l ↦ (c • a).2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m) =
          c • fun m l ↦ a.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ l m := by
        funext m l; simp
      rw [e1, e2, gradOfPartials_smul]; exact (ha' x hx).2.const_smul c

end

end QuenchedIntermittency
