module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.NNRat.Encodable
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Indistinguishability of fields on `{s ≤ t} × ℝ^d`

Two fields indexed by `(s, t, x)` whose paths are continuous on `{s ≤ t} × ℝ^d` and which agree almost surely at each
rational point agree, almost surely, at every point of `{s ≤ t} × ℝ^d`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace MatrixChaos

/-- Indistinguishability of two fields continuous on `{s ≤ t} × ℝ^d` that agree a.s. at each rational point. -/
theorem ae_eq_of_continuousOn_of_forall_rat {d : ℕ} {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace G] [T2Space G] {X Y : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → G}
    (hX : ∀ ω, ContinuousOn (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => X q.1 q.2.1 ω q.2.2) {q | q.1 ≤ q.2.1})
    (hY : ∀ ω, ContinuousOn (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Y q.1 q.2.1 ω q.2.2) {q | q.1 ≤ q.2.1})
    (h : ∀ s t : ℚ≥0, s ≤ t → ∀ x : Fin d → ℚ,
      (fun ω => X s t ω (WithLp.toLp 2 fun i => (x i : ℝ))) =ᵐ[P]
        fun ω => Y s t ω (WithLp.toLp 2 fun i => (x i : ℝ))) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ∀ x, X s t ω x = Y s t ω x := by
  let c : ℚ≥0 × ℚ≥0 × (Fin d → ℚ) → ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    fun a => (a.1, a.2.1, WithLp.toLp 2 fun i => (a.2.2 i : ℝ))
  have hnn : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := by
    have hsurj : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
    refine (hsurj.denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) continuous_real_toNNReal).mono ?_
    rintro _ ⟨r, rfl⟩
    refine ⟨r.toNNRat, NNReal.eq ?_⟩
    rcases le_total 0 r with hr | hr
    · have hcast : (((r.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((r.toNNRat : ℚ≥0) : ℝ) := map_nnratCast NNReal.toRealHom _
      rw [hcast, Function.comp_apply, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr), ← Rat.cast_nnratCast,
        Rat.coe_toNNRat r hr]
    · simp [Rat.toNNRat_eq_zero.mpr hr, Real.toNNReal_of_nonpos (Rat.cast_nonpos.mpr hr)]
  have hvec : DenseRange fun x : Fin d → ℚ => (WithLp.toLp 2 fun i => (x i : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    have hsurj : Function.Surjective (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      fun y => ⟨y.ofLp, rfl⟩
    exact hsurj.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast) (PiLp.continuous_toLp 2 _)
  have hc : DenseRange c := hnn.prodMap (hnn.prodMap hvec)
  -- the retraction onto `{s ≤ t}` carries the rational points to rational points of `{s ≤ t}`
  let r : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    fun q => (q.1, max q.1 q.2.1, q.2.2)
  have hr : Continuous r := by fun_prop
  have hrc (a) : r (c a) = c (a.1, max a.1 a.2.1, a.2.2) := by simp [r, c]
  have hall : ∀ᵐ ω ∂P, ∀ a : ℚ≥0 × ℚ≥0 × (Fin d → ℚ), a.1 ≤ a.2.1 →
      X a.1 a.2.1 ω (c a).2.2 = Y a.1 a.2.1 ω (c a).2.2 := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : a.1 ≤ a.2.1
    · filter_upwards [h _ _ ha a.2.2] with ω hω _ using hω
    · exact ae_of_all _ fun _ h' => absurd h' ha
  filter_upwards [hall] with ω hω s t hst x
  let S : Set (ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {q | q.1 ≤ q.2.1}
  let D := r '' range c
  have hDS : D ⊆ S := by
    rintro _ ⟨q, -, rfl⟩
    exact le_max_left _ _
  have heq : EqOn (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => X q.1 q.2.1 ω q.2.2)
      (fun q => Y q.1 q.2.1 ω q.2.2) D := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hrc]
    exact hω (a.1, max a.1 a.2.1, a.2.2) (le_max_left _ _)
  have hSD : S ⊆ closure D := by
    intro q hq
    have hq' : r q = q := by simp [r, max_eq_right (show q.1 ≤ q.2.1 from hq)]
    exact hq' ▸ image_closure_subset_closure_image hr (mem_image_of_mem r (hc q))
  exact heq.of_subset_closure (hX ω) (hY ω) hDS hSD (x := (s, t, x)) hst

end MatrixChaos
