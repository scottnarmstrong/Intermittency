module

public import ScalarMultifractal.Frozen.Defs.traceMeasure
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # The trace of a Radon matrix measure is locally finite (Lemma 5.2)

A Radon matrix measure is given by consistent finite matrix measures `A n` on the balls
`R_n = B(0, n + 1)`. The supremum of their traces has on `R_n` at most the finite mass of `tr (A n)`. -/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace ScalarMultifractal.Dimension.Measures

variable {d : ℕ}

/-- The supremum of the traces of a consistent exhaustion is locally finite. -/
theorem isLocallyFiniteMeasure_iSup_traceMeasure {A : ℕ → VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ n E, MeasurableSet E → (A n E).PosSemidef)
    (hcons : ∀ n m : ℕ, n ≤ m → ∀ E, MeasurableSet E →
      A m (E ∩ Metric.ball (0 : Vec d) ((n : ℝ) + 1)) = A n E) :
    IsLocallyFiniteMeasure (⨆ n, traceMeasure (A n) (hA n)) := by
  let R (n : ℕ) : Set (Vec d) := Metric.ball 0 ((n : ℝ) + 1)
  have hR (n : ℕ) : MeasurableSet (R n) := measurableSet_ball
  have hτ {n m : ℕ} (h : n ≤ m) {E : Set (Vec d)} (hE : MeasurableSet E) :
      traceMeasure (A m) (hA m) (E ∩ R n) = traceMeasure (A n) (hA n) E := by
    rw [traceMeasure_apply _ (hE.inter (hR n)), traceMeasure_apply _ hE, hcons n m h E hE]
  have hres (n m : ℕ) : (traceMeasure (A m) (hA m)).restrict (R n) ≤ traceMeasure (A n) (hA n) := by
    refine Measure.le_iff.2 fun E hE ↦ ?_
    rw [Measure.restrict_apply hE]
    rcases le_total n m with h | h
    · exact (hτ h hE).le
    · rw [← hτ h (hE.inter (hR n))]
      exact measure_mono fun _ hx ↦ hx.1.1
  -- `tr (A n)` plus the infinite measure off `R n` dominates every trace.
  have hbd (n : ℕ) : (⨆ m, traceMeasure (A m) (hA m)) ≤
      traceMeasure (A n) (hA n) + (⊤ : Measure (Vec d)).restrict (R n)ᶜ := by
    refine iSup_le fun m ↦ ?_
    rw [← Measure.restrict_add_restrict_compl (μ := traceMeasure (A m) (hA m)) (hR n)]
    exact add_le_add (hres n m) (Measure.restrict_mono subset_rfl le_top)
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine ⟨R n, Metric.isOpen_ball.mem_nhds (by simpa using hn.trans (lt_add_one _)), ?_⟩
  refine (hbd n (R n)).trans_lt ?_
  rw [Measure.add_apply, Measure.restrict_apply (hR n), Set.inter_compl_self, measure_empty,
    add_zero]
  exact measure_lt_top _ _

end ScalarMultifractal.Dimension.Measures
