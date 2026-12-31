module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream
public import Homogenization.CoarseGraining.Definitions

/-! # Splitting the iterated resolvent difference at cell averages -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory Resolvent
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal BigOperators

private theorem strongrate_split_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (A B M : E →ₗ[ℝ] E)
    (u v : E) (c : ι → ℝ) (e : ι → E) :
    let w := ∑ i, c i • e i
    A (M u) - B (M v) = A (M (u - v)) +
      (∑ i, c i • (A (M (e i)) - B (M (e i)))) +
      (A (M (v - w)) - B (M (v - w))) := by
  intro w
  have hwA : A (M w) = ∑ i, c i • A (M (e i)) := by
    simp only [w, map_sum, map_smul]
  have hwB : B (M w) = ∑ i, c i • B (M (e i)) := by
    simp only [w, map_sum, map_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, ← hwA, ← hwB, map_sub]
  abel

/-- The three terms of the iterated split on any finite family of measurable
cells. The cell-average projection uses the same deterministic indicators
in the split and in the two resolvent tests. -/
theorem strongrate_iterated_split {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (mu nu lam discount : Set.Ioi (0 : ℝ))
    {ι : Type*} [Fintype ι] (cell : ι → Set (Vec d))
    (hcell : ∀ i, MeasurableSet (cell i))
    (f g : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let Q := openCube z r
    letI : IsFiniteMeasure (volume.restrict Q) :=
      (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
    let e := fun i => indicatorConstLp (μ := volume.restrict Q) 2 (hcell i)
      (measure_ne_top _ _) (1 : ℝ)
    let u := fun v => toL2 (killedIteratedResolvent hg j z r v discount g tail)
    let U := fun v => toL2 (killedIteratedResolvent hg j z r v lam f ((discount, g) :: tail))
    let c := fun i => volumeAverage (cell i) (u nu)
    let w := ∑ i, c i • e i
    let R := fun (v : Set.Ioi (0 : ℝ)) (h : ScalarL2 Q) =>
      toL2 (killedResolvent hg j z r v.property lam.property.le h)
    let M := killedLoadMultiplier f
    U mu - U nu =
      R mu (M (u mu - u nu)) + (∑ i, c i • (R mu (M (e i)) - R nu (M (e i)))) +
        (R mu (M (u nu - w)) - R nu (M (u nu - w))) := by
  classical
  intro Q e u U c w R M
  let hQ := killed_openCube_domain z r
  have hskew := killed_anchoredStream_skew hg j
  have hcont := (killed_anchoredStream_continuous hg j).continuousOn (s := closure Q)
  obtain ⟨_, hEllMu⟩ := killed_exists_viscous_ellipticity hQ mu.property hskew hcont
  obtain ⟨_, hEllNu⟩ := killed_exists_viscous_ellipticity hQ nu.property hskew hcont
  let A := killedResolventL2 hQ mu.property lam.property.le hEllMu
  let B := killedResolventL2 hQ nu.property lam.property.le hEllNu
  have heqMu (h : ScalarL2 Q) : R mu h = A h := by
    apply congrArg toL2
    exact (killedResolventLinear_weak_iff hQ mu.property lam.property.le hEllMu h _).1
      ((killedResolvent_weak_iff hg j z r mu.property lam.property.le h _).2 rfl)
  have heqNu (h : ScalarL2 Q) : R nu h = B h := by
    apply congrArg toL2
    exact (killedResolventLinear_weak_iff hQ nu.property lam.property.le hEllNu h _).1
      ((killedResolvent_weak_iff hg j z r nu.property lam.property.le h _).2 rfl)
  have houter (v : Set.Ioi (0 : ℝ)) : U v = R v (M (u v)) := rfl
  simp only [houter, heqMu, heqNu]
  exact strongrate_split_linear A.toLinearMap B.toLinearMap M.toLinearMap (u mu) (u nu) c e

end SpontaneousStochasticity.Strongrate
