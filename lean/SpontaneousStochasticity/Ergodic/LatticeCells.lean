module

public import SpontaneousStochasticity.Ergodic.LatticeCovering
public import SpontaneousStochasticity.Ergodic.StationaryMean
public import SpontaneousStochasticity.Ergodic.Triadic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Floor.Ring

/-! # Partition of physical space into lattice unit cells -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory
open scoped ENNReal Pointwise Topology

variable {d : ℕ}

/-- The half-open unit cell centered at the indicated lattice point. -/
@[expose] def latticeCell (z : Fin d → ℤ) : Set (Vec d) := cubeSet ⟨0, z⟩

theorem mem_latticeCell_iff {z : Fin d → ℤ} {x : Vec d} :
    x ∈ latticeCell z ↔ ∀ i, (z i : ℝ) - 1 / 2 ≤ x i ∧ x i < (z i : ℝ) + 1 / 2 := by
  simp [latticeCell, cubeSet, cubeScaleFactor]

theorem latticeCell_center_mem (z : Fin d → ℤ) : latticeCast z ∈ latticeCell z :=
  mem_latticeCell_iff.mpr fun i => by
    change (z i : ℝ) - 1 / 2 ≤ (z i : ℝ) ∧ (z i : ℝ) < (z i : ℝ) + 1 / 2
    constructor <;> linarith

theorem latticeCell_dist_center_le {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ latticeCell z) :
    dist x (latticeCast z) ≤ 1 / 2 := by
  rw [dist_pi_le_iff (by norm_num)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hi := mem_latticeCell_iff.mp hx i
  change -(1 / 2 : ℝ) ≤ x i - z i ∧ x i - z i ≤ 1 / 2
  exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

theorem latticeCell_partition (x : Vec d) : ∃! z : Fin d → ℤ, x ∈ latticeCell z := by
  let z : Fin d → ℤ := fun i => ⌊x i + 1 / 2⌋
  have hz : x ∈ latticeCell z := mem_latticeCell_iff.mpr fun i => by
    have hl := Int.floor_le (x i + 1 / 2)
    have hu := Int.lt_floor_add_one (x i + 1 / 2)
    exact ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
  refine ⟨z, hz, fun y hy => funext fun i => ?_⟩
  symm
  apply Int.floor_eq_iff.mpr
  have hi := mem_latticeCell_iff.mp hy i
  exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

theorem latticeCell_pairwiseDisjoint : Pairwise (Function.onFun Disjoint (latticeCell (d := d))) := by
  intro z y hzy
  refine Set.disjoint_left.2 fun x hzx hyx => hzy ?_
  obtain ⟨w, _, hw⟩ := latticeCell_partition x
  exact (hw z hzx).trans (hw y hyx).symm

theorem latticeCell_translate (z y : Fin d → ℤ) :
    translateSet (latticeCast y) (latticeCell z) = latticeCell (z + y) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_latticeCell_iff, mem_latticeCell_iff]
  apply forall_congr'
  intro i
  simp only [Pi.sub_apply, Pi.add_apply, latticeCast, Int.cast_add]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem latticeCell_measurable (z : Fin d → ℤ) : MeasurableSet (latticeCell z) :=
  measurableSet_cubeSet ⟨0, z⟩

theorem latticeCell_volume (z : Fin d → ℤ) : volume (latticeCell z) = 1 := by
  have h := volume_cubeSet_toReal (⟨0, z⟩ : TriadicCube d)
  simp only [cubeVolume, cubeScaleFactor, zpow_zero, one_pow] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

theorem volume_iUnion_latticeCells (s : Finset (Fin d → ℤ)) :
    volume (⋃ z ∈ s, latticeCell z) = (s.card : ℝ≥0∞) := by
  rw [measure_biUnion_finset (fun _ _ _ _ h => latticeCell_pairwiseDisjoint h)
    (fun z _ => latticeCell_measurable z)]
  simp only [latticeCell_volume, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem latticeCell_zero_restrict :
    volume.restrict (latticeCell (0 : Fin d → ℤ)) = volume.restrict (openCube (0 : Vec d) 1) := by
  change volume.restrict (cubeSet (originCube d 0)) = _
  rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet, triadic_openUnitCube_eq]

theorem latticeCell_average_translate {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {τ : (Fin d → ℤ) → Ω → Ω} {f : Ω → Vec d → E}
    (hstat : IsLatticeStationary τ f) (z : Fin d → ℤ) (ω : Ω) :
    (∫ x in latticeCell z, f ω x) = unitCellIntegral f (τ z ω) := by
  have hz : translateSet (latticeCast z) (latticeCell 0) = latticeCell z := by
    simpa only [zero_add] using latticeCell_translate 0 z
  rw [← hz, ← setIntegral_comp_addRight_translateSet]
  simp_rw [hstat ω _ z]
  simp only [latticeCell_zero_restrict, unitCellIntegral]

theorem latticeCell_integrable_translate {Ω E : Type*}
    [NormedAddCommGroup E]
    {τ : (Fin d → ℤ) → Ω → Ω} {f : Ω → Vec d → E}
    (hstat : IsLatticeStationary τ f) (z : Fin d → ℤ) (ω : Ω)
    (h : IntegrableOn (f (τ z ω)) (openCube 0 1)) :
    IntegrableOn (f ω) (latticeCell z) := by
  have hz : translateSet (latticeCast z) (latticeCell 0) = latticeCell z := by
    simpa only [zero_add] using latticeCell_translate 0 z
  rw [← hz]
  apply ((measurePreserving_addRight_restrict_translateSet (latticeCast z)
    (latticeCell 0)).integrable_comp_emb (by
      exact (MeasurableEquiv.addRight (latticeCast z)).measurableEmbedding)).mp
  change IntegrableOn (fun x => f ω (x + latticeCast z)) (latticeCell 0)
  simp_rw [hstat ω _ z]
  rwa [IntegrableOn, latticeCell_zero_restrict]

theorem latticeCell_mem_centered_cover {x : Vec d} {n : ℕ}
    (hx : ‖x‖ + 1 / 2 ≤ (n : ℝ)) :
    x ∈ ⋃ z ∈ latticeCube (0 : Fin d → ℤ) n, latticeCell z := by
  obtain ⟨z, hz, _⟩ := latticeCell_partition x
  have hd := latticeCell_dist_center_le hz
  have hnorm : ‖latticeCast z‖ ≤ (n : ℝ) := by
    have := dist_triangle (latticeCast z) x 0
    rw [dist_zero_right, dist_zero_right, dist_comm (latticeCast z) x] at this
    linarith only [this, hd, hx]
  have hzn : z ∈ latticeCube 0 n := mem_latticeCube_iff.mpr fun i => by
    have hi := (norm_le_pi_norm (latticeCast z) i).trans hnorm
    simp only [Pi.zero_apply, sub_zero]
    rw [Real.norm_eq_abs] at hi
    change |(z i : ℝ)| ≤ (n : ℝ) at hi
    exact_mod_cast hi
  exact Set.mem_iUnion₂.mpr ⟨z, hzn, hz⟩

/-- On one event, every bounded set has an integrable restriction of the
stationary field. -/
theorem ae_integrableOn_bounded_stationary {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [SFinite μ]
    {τ : (Fin d → ℤ) → Ω → Ω} {f : Ω → Vec d → E}
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ) (hstat : IsLatticeStationary τ f)
    (hf : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1)))) :
    ∀ᵐ ω ∂μ, ∀ U : Set (Vec d), Bornology.IsBounded U → IntegrableOn (f ω) U := by
  have hbase : ∀ᵐ ω ∂μ, IntegrableOn (f ω) (openCube (0 : Vec d) 1) := hf.prod_right_ae
  have hall : ∀ᵐ ω ∂μ, ∀ z, IntegrableOn (f (τ z ω)) (openCube (0 : Vec d) 1) :=
    ae_all_iff.2 fun z => (hτ z).quasiMeasurePreserving.ae hbase
  filter_upwards [hall] with ω hω U hU
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hU
  obtain ⟨n, hn⟩ := exists_nat_ge (M + 1 / 2)
  have hc : U ⊆ ⋃ z ∈ latticeCube (0 : Fin d → ℤ) n, latticeCell z := fun x hx =>
    latticeCell_mem_centered_cover ((add_le_add_left (hM x hx) _).trans hn)
  exact (integrableOn_finset_iUnion.2 fun z _ =>
    latticeCell_integrable_translate hstat z ω (hω z)).mono_set hc

end SpontaneousStochasticity.Ergodic
