module

public import AZCondensed.Slopes.BandRowA2.GridMeans
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AZCondensed.TwoLevel.StartupB.ObservationBound
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Model.Meas.Observation
import AZCondensed.Local.ShellB.ComparisonData
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Induction.Step.FiniteAverages
import AZCondensed.Slopes.BandRowA.SlopeIdentity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Taking expectations in the spatial identity for the comparison gradient. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- Integrability of a coordinate of the harmonic cell gradient with an
integrable random affine slope follows from the uniform cell readout bound. -/
private theorem integrable_harmonic_cell_gradient_of_inputs [NeZero d]
    (e_max_general_observation :
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (M : ABKModel d) (n m : ℤ) (z y : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (i : Fin d) (ξ : (ℤ → ShellField d) → Vec d)
    (hξ : ∀ j, Integrable (fun ω ↦ ξ ω j) M.P.toMeasure) :
    Integrable (fun ω ↦ volumeAverage (cube y n)
      (fun x ↦ harmonicCubeGrad M z m ω (ξ ω) x i)) M.P.toMeasure := by
  let e : Vec d := Pi.single i 1
  have he : Book.Ch02.vecNorm e = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin d ↦ ℝ) i 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  let Q := observationVector M n e none z m y
  have hQ : Measurable Q := TwoLevel.measurable_startup_observation_of_inner M n m z y e none hm hyz he
  obtain ⟨C, hC, hbound⟩ := TwoLevel.startup_observation_bounded_of_inputs
    e_max_general_observation M n m z y e hm hz hy hyz he none
  have hReadout (ω : ℤ → ShellField d) : volumeAverage (cube y n)
      (fun x ↦ harmonicCubeGrad M z m ω (ξ ω) x i) = ∑ j, Q ω j * ξ ω j := by
    have h := Model.observationVector_dot M n m hm z y e hz hy hyz none (by simp) ω (ξ ω)
    change (∑ j, Q ω j * ξ ω j) = Pi.single i (1 : ℝ) ⬝ᵥ
      volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω (ξ ω)) at h
    simpa only [single_dotProduct, one_mul, volumeAverageVec] using h.symm
  simp_rw [hReadout]
  refine integrable_finsetSum _ fun j _ ↦ Integrable.mono' ((hξ j).norm.const_mul C)
    (((measurable_pi_apply j).comp hQ).aestronglyMeasurable.mul (hξ j).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le
    (WithLp.toLp 2 (Q ω) : EuclideanSpace ℝ (Fin d)) j).trans (hbound ω)) (norm_nonneg _)

/-- The spatial decomposition holds after expectation whenever the comparison
gradients on the grid have integrable coordinates. -/
private theorem comparison_gradient_grid_integral (M : ABKModel d) (m L c : ℤ)
    (hcL : c ≤ L) (hLm : L ≤ m) (e : Vec d) (i : Fin d)
    (hu : Integrable (fun ω ↦ volumeAverage (cube 0 (m - 2))
      (fun x ↦ harmonicCubeGrad M 0 m ω e x i)) M.P.toMeasure)
    (hv : ∀ a ∈ cellIndex d (L - 2) (m - 2),
      let z := triadicLatticePoint (L - 2) a
      Integrable (fun ω ↦ volumeAverage (cube z (L - 2))
        (fun x ↦ harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i)) M.P.toMeasure)
    (huv : ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      Integrable (fun ω ↦ volumeAverage (cube z' (c - 2)) (fun x ↦
        harmonicCubeGrad M 0 m ω e x i -
        harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i)) M.P.toMeasure) :
    let U := fun ω ↦ volumeAverage (cube 0 (m - 2)) (fun x ↦ harmonicCubeGrad M 0 m ω e x i)
    let V := fun z ω ↦ volumeAverage (cube z (L - 2))
      (fun x ↦ harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i)
    (∫ ω, U ω ∂M.P.toMeasure) -
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ ∫ ω, V z ω ∂M.P.toMeasure) =
    latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
      ∫ ω, vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
        (matVecMul (twoLevelSigma M m L c z z' ω) e) +
      volumeAverage (cube z' (c - 2)) (fun x ↦ threeScaleRemainderGrad M m L c z z' ω e x i)
        ∂M.P.toMeasure)) := by
  intro U V
  let W z z' (ω : ℤ → ShellField d) :=
    vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
      (matVecMul (twoLevelSigma M m L c z z' ω) e) +
    volumeAverage (cube z' (c - 2)) (fun x ↦ threeScaleRemainderGrad M m L c z z' ω e x i)
  have hL : L - 2 ≤ m - 2 := by omega
  have hc : c - 2 ≤ L - 2 := by omega
  have hV := Induction.integral_latticeAverage_growth hL 0 V (fun a ha ↦ by
    simpa only [zero_add] using hv a ha)
  have hW (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2)) :
      let z := triadicLatticePoint (L - 2) a
      Integrable (fun ω ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦ W z z' ω)) M.P.toMeasure ∧
      (∫ ω, latticeAverage z (c - 2) (L - 2) (fun z' ↦ W z z' ω) ∂M.P.toMeasure) =
        latticeAverage z (c - 2) (L - 2) (fun z' ↦ ∫ ω, W z z' ω ∂M.P.toMeasure) := by
    intro z
    apply Induction.integral_latticeAverage_growth hc
    intro b hb
    let z' := z + triadicLatticePoint (c - 2) b
    have hsub (x : Vec d) (k : ℤ) : cube x (k - 2) ⊆ cube x k :=
      (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
        simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hmid : cube z (L - 2) ⊆ cube 0 (m - 2) := by
      refine (Prelim.cube_subset_cube_iff hL _ _).2 ?_
      simpa only [sub_zero] using Prelim.latticePoint_margin hL ha
    have hfine : cube z' (c - 2) ⊆ cube z (L - 2) :=
      (Prelim.cube_subset_cube_iff hc _ _).2 (by
        change 2 * ‖z + triadicLatticePoint (c - 2) b - z‖ ≤ _
        rw [add_sub_cancel_left]
        exact Prelim.latticePoint_margin hc hb)
    have hz' : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
      rw [← Prelim.range_latticePoint_add_eq hc a]
      exact ⟨b, rfl⟩
    refine (huv a ha b hb).congr (.of_forall fun ω ↦ ?_)
    have H := comparison_gradient_cell_identity_of_inputs
      (fun M n m z y e' ξ hnm hz hy hyz obs he ω ↦
        Model.observationVector_dot M n m hnm z y e' hz hy hyz obs
          (fun ho ↦ by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he ho, one_pow]) ω ξ)
      M m L c z z' (by obtain ⟨b, hb⟩ := hz'; exact ⟨b, hb.symm⟩)
      (Set.subset_inter (hfine.trans (hsub z L)) (hfine.trans (hmid.trans (hsub 0 m))))
      ω e (Pi.single i 1)
    change Pi.single i (1 : ℝ) ⬝ᵥ volumeAverageVec (cube z' (c - 2)) _ =
      _ + Pi.single i (1 : ℝ) ⬝ᵥ volumeAverageVec (cube z' (c - 2)) _ at H
    simpa only [W, single_dotProduct, one_mul, volumeAverageVec, Pi.sub_apply] using H
  have hOuter := Induction.integral_latticeAverage_growth hL 0
    (fun z ω ↦ latticeAverage z (c - 2) (L - 2) (fun y ↦ W z y ω))
    (fun a ha ↦ by simpa only [zero_add] using (hW a ha).1)
  change _ = latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2)
    (fun y ↦ ∫ ω, W z y ω ∂M.P.toMeasure))
  rw [← hV.2, ← integral_sub hu hV.1]
  have hpoint (ω : ℤ → ShellField d) :
      U ω - latticeAverage 0 (L - 2) (m - 2) (fun z ↦ V z ω) =
        latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2)
          (fun y ↦ W z y ω)) := comparison_gradient_grid_identity M m L c hcL hLm ω e i
  have hpointI := integral_congr_ae (μ := M.P.toMeasure) (Filter.Eventually.of_forall hpoint)
  rw [hpointI, hOuter.2]
  classical
  have hfinite : (cellIndex d (L - 2) (m - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hL]; positivity)
  conv_lhs => unfold latticeAverage
  conv_rhs => unfold latticeAverage
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfinite, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact (hW a (hfinite.mem_toFinset.1 ha)).2

/-- The expected comparison identity, with scalar means for the parent and
comparison gradients. Integrability of the fine terms follows from the
bounded harmonic readout and the integrable entries of the fresh matrix. -/
theorem comparison_bias_difference_grid_of_inputs [NeZero d]
    (e_max_general_observation :
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (M : ABKModel d) (m L c : ℤ) (hcL : c ≤ L) (hLm : L ≤ m) (e : Vec d) (i : Fin d)
    (α β : ℝ)
    (hU : let X := (fun ω ↦ volumeAverage (cube 0 (m - 2))
        (fun x ↦ harmonicCubeGrad M 0 m ω e x i))
      Integrable X M.P.toMeasure ∧ (∫ ω, X ω ∂M.P.toMeasure) = α * e i)
    (hV : ∀ a ∈ cellIndex d (L - 2) (m - 2),
      let z := triadicLatticePoint (L - 2) a
      let X := (fun ω ↦ volumeAverage (cube z (L - 2))
        (fun x ↦ harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i))
      Integrable X M.P.toMeasure ∧ (∫ ω, X ω ∂M.P.toMeasure) = β * e i)
    (hP : ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ i j : Fin d,
      Integrable (fun ω ↦ freshPairMatrix M 0 (triadicLatticePoint (L - 2) a) m L ω i j)
        M.P.toMeasure) :
    (α - β) * e i =
      latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
        ∫ ω, vecDot (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω)
          (matVecMul (twoLevelSigma M m L c z z' ω) e) +
        volumeAverage (cube z' (c - 2)) (fun x ↦ threeScaleRemainderGrad M m L c z z' ω e x i)
          ∂M.P.toMeasure)) := by
  have hc : c - 2 ≤ L - 2 := by omega
  have hL : L - 2 ≤ m - 2 := by omega
  have hsub (x : Vec d) (j : ℤ) : cube x (j - 2) ⊆ cube x j :=
    (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
      simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hu := comparison_gradient_grid_integral M m L c hcL hLm e i hU.1 (fun a ha ↦ (hV a ha).1)
  have hv : ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      Integrable (fun ω ↦ volumeAverage (cube z' (c - 2)) (fun x ↦
        harmonicCubeGrad M 0 m ω e x i -
        harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i)) M.P.toMeasure := by
    intro a ha b hb z z'
    have hmid : cube z (L - 2) ⊆ cube 0 (m - 2) := by
      refine (Prelim.cube_subset_cube_iff hL _ _).2 ?_
      simpa only [sub_zero] using Prelim.latticePoint_margin hL ha
    have hfine : cube z' (c - 2) ⊆ cube z (L - 2) :=
      (Prelim.cube_subset_cube_iff hc _ _).2 (by
        change 2 * ‖z + triadicLatticePoint (c - 2) b - z‖ ≤ _
        rw [add_sub_cancel_left]
        exact Prelim.latticePoint_margin hc hb)
    have hcenter : z' ∈ cube z' (c - 2) := by
      rw [Prelim.mem_cube_iff_coord]
      intro j
      rw [sub_self, abs_zero]
      positivity
    have hgrid : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
      rw [← Prelim.range_latticePoint_add_eq hc a]
      exact ⟨b, rfl⟩
    have hy : ∃ t : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun j ↦ (t j : ℝ) := by
      obtain ⟨t, ht⟩ := hgrid
      exact ⟨t, ht.symm⟩
    let ξ := fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) e
    have hξ (j : Fin d) : Integrable (fun ω ↦ ξ ω j) M.P.toMeasure :=
      integrable_finsetSum _ fun r _ ↦ (hP a ha j r).mul_const (e r)
    have hu' := integrable_harmonic_cell_gradient_of_inputs e_max_general_observation M
      (c - 2) m 0 z' (by omega) ⟨0, by
        simp only [Pi.zero_apply, Int.cast_zero]
        exact (smul_zero _).symm⟩ hy (hmid (hfine hcenter)) i (fun _ ↦ e)
      (fun _ ↦ integrable_const _)
    have hv' := integrable_harmonic_cell_gradient_of_inputs e_max_general_observation M
      (c - 2) L z z' (by omega) ⟨a, rfl⟩ hy (hfine hcenter) i ξ hξ
    refine (hu'.sub hv').congr (.of_forall fun ω ↦ ?_)
    let f := fun x ↦ harmonicCubeGrad M 0 m ω e x i
    let g := fun x ↦ harmonicCubeGrad M z L ω (ξ ω) x i
    let : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (cube z L)) :=
      isFiniteMeasure_restrict.2 (Model.cube_isDomain z L).2.1.measure_lt_top.ne
    have hfi : IntegrableOn f (cube z' (c - 2)) :=
      (show IntegrableOn f (cube 0 m) volume from
        ((Local.memVectorL2_harmonicCubeGrad M 0 m ω e).eval i).integrable one_le_two).mono_set
          (hfine.trans (hmid.trans (hsub 0 m)))
    have hgi : IntegrableOn g (cube z' (c - 2)) :=
      (show IntegrableOn g (cube z L) volume from
        ((Local.memVectorL2_harmonicCubeGrad M z L ω (ξ ω)).eval i).integrable one_le_two).mono_set
          (hfine.trans (hsub z L))
    change volumeAverage (cube z' (c - 2)) f - volumeAverage (cube z' (c - 2)) g =
      volumeAverage (cube z' (c - 2)) (fun x ↦ f x - g x)
    unfold volumeAverage
    rw [integral_sub hfi hgi, mul_sub]
  specialize hu hv
  dsimp only at hu
  rw [hU.2] at hu
  have he : latticeAverage 0 (L - 2) (m - 2) (fun z ↦ ∫ ω, volumeAverage (cube z (L - 2))
      (fun x ↦ harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e) x i)
        ∂M.P.toMeasure) = β * e i := by
    classical
    have hfinite : (cellIndex d (L - 2) (m - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hL]; positivity)
    rw [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hfinite]
    have hsum : ∑ a ∈ hfinite.toFinset, (∫ ω,
        volumeAverage (cube (triadicLatticePoint (L - 2) a) (L - 2))
          (fun x ↦ harmonicCubeGrad M (triadicLatticePoint (L - 2) a) L ω
            (matVecMul (freshPairMatrix M 0 (triadicLatticePoint (L - 2) a) m L ω) e) x i)
            ∂M.P.toMeasure) = ∑ _ ∈ hfinite.toFinset, β * e i :=
      Finset.sum_congr rfl fun a ha ↦ (hV a (hfinite.mem_toFinset.1 ha)).2
    simp only [zero_add]
    apply (congrArg (fun r : ℝ ↦ r / (cellIndex d (L - 2) (m - 2)).ncard) hsum).trans
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinite]
    exact mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (by rw [Prelim.ncard_cellIndex hL]; positivity))
  rw [he] at hu
  rw [sub_mul]
  exact hu

end AZCondensed.Slopes
