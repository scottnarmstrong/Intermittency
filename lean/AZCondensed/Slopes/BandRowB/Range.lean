module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Slopes.Matrix.Power
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Model.Law.Completion
import AZCondensed.Model.Measurability.ShellRange
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation

/-! Pairwise range of dependence for the cell matrices and a uniform bound
on the number of grid cells in range. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal BigOperators

namespace AZCondensed.Slopes

noncomputable section

private theorem cell_matrix_cube_norm_sub_le {d : ℕ} {x z : Vec d} {j : ℤ}
    (hx : x ∈ cube z j) : ‖x - z‖ ≤ (1 / 2) * (3 : ℝ) ^ j := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using (Prelim.mem_cube_iff_coord.1 hx i).le

private theorem cell_matrix_cube_separation {d : ℕ} {z z' : Vec d} {j : ℤ}
    (hsep : (1 + Real.sqrt d) * (3 : ℝ) ^ j ≤ ‖z - z'‖)
    {x y : Vec d} (hx : x ∈ cube z j) (hy : y ∈ cube z' j) :
    Real.sqrt d * (3 : ℝ) ^ j ≤ Book.Ch02.vecNorm (x - y) := by
  have h := calc
    ‖z - z'‖ = ‖(z - x) + ((x - y) + (y - z'))‖ := by abel_nf
    _ ≤ ‖z - x‖ + (‖x - y‖ + ‖y - z'‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  rw [norm_sub_rev z x] at h
  exact (by linarith only [h, hsep, cell_matrix_cube_norm_sub_le hx,
    cell_matrix_cube_norm_sub_le hy] : Real.sqrt d * (3 : ℝ) ^ j ≤ ‖x - y‖).trans
    (Algsuperdiff.Section3.Provider.Corrector.norm_le_vecNorm _)

private theorem cell_matrix_grid_neighbors (d : ℕ) :
    ∃ C : ℕ, ∀ (j L' : ℤ) (a : Fin d → ℤ),
      {b ∈ cellIndex d (j - 2) (L' - 2) |
        ‖triadicLatticePoint (j - 2) a - triadicLatticePoint (j - 2) b‖ <
          (1 + Real.sqrt d) * (3 : ℝ) ^ j}.ncard ≤ C := by
  let R : ℝ := 9 * (1 + Real.sqrt d)
  let N : ℤ := ⌈R⌉
  let : Finite (Set.Icc (-N) N) := (Set.finite_Icc _ _).to_subtype
  refine ⟨Nat.card (Fin d → Set.Icc (-N) N), ?_⟩
  intro j L' a
  let B := {b ∈ cellIndex d (j - 2) (L' - 2) |
    ‖triadicLatticePoint (j - 2) a - triadicLatticePoint (j - 2) b‖ <
      (1 + Real.sqrt d) * (3 : ℝ) ^ j}
  let f (b : B) (i : Fin d) : Set.Icc (-N) N := ⟨b.val i - a i, by
    have hc := (pi_norm_le_iff_of_nonneg (norm_nonneg
      (triadicLatticePoint (j - 2) a - triadicLatticePoint (j - 2) b.val))).1 le_rfl i
    change |(3 : ℝ) ^ (j - 2) * (a i : ℝ) - (3 : ℝ) ^ (j - 2) * (b.val i : ℝ)| ≤ _ at hc
    have ht := hc.trans_lt b.property.2
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (j - 2)),
      show (3 : ℝ) ^ j = (3 : ℝ) ^ (j - 2) * 9 by
        rw [show j = j - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num] at ht
    have hlt : |(b.val i : ℝ) - (a i : ℝ)| < R := by
      rw [abs_sub_comm, ← mul_left_comm, mul_comm (1 + Real.sqrt d) 9] at ht
      exact lt_of_mul_lt_mul_left ht (by positivity)
    have hle : |(b.val i : ℝ) - (a i : ℝ)| ≤ (N : ℝ) :=
      hlt.le.trans (Int.le_ceil _)
    have hInt : |b.val i - a i| ≤ N := by exact_mod_cast hle
    exact abs_le.mp hInt⟩
  exact Nat.card_le_card_of_injective f (fun b c h ↦ by
    apply Subtype.ext
    funext i
    have he := congrArg Subtype.val (congrFun h i)
    change b.val i - a i = c.val i - a i at he
    omega)

/-- Measurability of the cell matrix follows from measurability on its finite readout grid. -/
theorem measurable_band_cell_matrix {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (hp : 2 ≤ p) (z : Vec d)
    (η : Ω → Vec d → Vec d)
    (hη : ∀ b : cellIndex d n (j - 2),
      Measurable (fun ω ↦ η ω (z + triadicLatticePoint n b.val))) :
    Measurable (fun ω i l ↦
      latticeAverage z n (j - 2) (fun y ↦ powerRankOne p (η ω y) i l)) := by
  have hcard := Prelim.ncard_cellIndex (d := d) (by omega : n ≤ j - 2)
  have hf : (cellIndex d n (j - 2)).Finite := Set.finite_of_ncard_ne_zero (by rw [hcard]; positivity)
  let := hf.fintype
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  change Measurable (fun ω ↦ latticeAverage z n (j - 2) (fun y ↦ powerRankOne p (η ω y) i l))
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro b _
  let F (ω : Ω) := η ω (z + triadicLatticePoint n b.val)
  have hF : Measurable F := hη b
  have hn : Measurable (fun ω ↦ Book.Ch02.vecNorm (F ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp hF
  have hpow := (Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).measurable.comp hn
  exact hpow.mul (((measurable_pi_apply i).comp hF).mul ((measurable_pi_apply l).comp hF))

private theorem independent_cell_matrices (d : ℕ)
    (hobs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      ∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        ({x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}) ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f))
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (hp : 2 ≤ p)
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (a b : Fin d → ℤ) :
    let z := triadicLatticePoint (d := d) (j - 2)
    let H (a : Fin d → ℤ) (ω : ℤ → ShellField d) : Mat d := fun i l ↦
      latticeAverage (z a) n (j - 2) (fun y ↦
        powerRankOne p (observationVector M n e' obs (z a) j y ω) i l)
    (1 + Real.sqrt d) * (3 : ℝ) ^ j ≤ ‖z a - z b‖ →
    IndepFun (H a) (H b) M.P.toMeasure := by
  intro z H hab
  let Ω := ℤ → ShellField d
  let S (v : Vec d) : MeasurableSpace Ω :=
    ⨆ k ≤ j, ⨆ x ∈ cube v j, MeasurableSpace.comap (fun ω : Ω ↦ ω k x) inferInstance
  let A (v : Vec d) : MeasurableSpace Ω :=
    S v ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
  have hm (a : Fin d → ℤ) : @Measurable Ω (Mat d) (A (z a)) _ (H a) := by
    let : MeasurableSpace Ω := A (z a)
    apply measurable_band_cell_matrix n j hj p hp (z a)
      (fun ω y ↦ observationVector M n e' obs (z a) j y ω)
    intro b
    let y := z a + triadicLatticePoint n b.val
    have hz : ∃ k : Fin d → ℤ, z a = (3 : ℝ) ^ (j - 2) • fun i ↦ (k i : ℝ) := ⟨a, rfl⟩
    have hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ) := by
      have hh : y ∈ Set.range (fun b ↦ triadicLatticePoint (j - 2) a + triadicLatticePoint n b) :=
        ⟨b.val, rfl⟩
      rw [Prelim.range_latticePoint_add_eq (by omega : n ≤ j - 2)] at hh
      obtain ⟨k, hk⟩ := hh
      exact ⟨k, hk.symm⟩
    have hyz : y ∈ cube (z a) (j - 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      change -(z a) + (z a + triadicLatticePoint n b.val) ∈ openCubeSet (originCube d (j - 2))
      rw [neg_add_cancel_left]
      exact b.property
    have ho := hobs M γ cstar hM n j (z a) y e' (by omega) hz hy hyz
    cases obs with
    | none => exact ho.2.1
    | some rv =>
      let F := fun t : Ω × {v : Vec d // v ∈ cube 0 0} ↦
        observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.property.1, rv.property.2.1,
          t.2.2⟩) (z a) j y t.1
      have hF : @Measurable _ _ ((A (z a)).prod inferInstance) _ F :=
        ((ho.2.2 he').2 rv.val.1 ⟨rv.property.1, rv.property.2.1⟩).2
      let v : {v : Vec d // v ∈ cube 0 0} := ⟨rv.val.2, rv.property.2.2⟩
      have he : (fun ω : Ω ↦ F (ω, v)) = observationVector M n e' (some rv) (z a) j y := by
        rcases rv with ⟨⟨r, v⟩, hr⟩
        rfl
      rw [← he]
      exact hF.comp (measurable_id.prodMk measurable_const)

  have hi : Indep (A (z a)) (A (z b)) M.P.toMeasure :=
    indep_ambientCompletion (Model.indep_lowerShellPoints M hM.2.2 j
      (Model.cube_isDomain (z a) j).1.measurableSet (Model.cube_isDomain (z b) j).1.measurableSet
      (fun x hx y hy ↦ cell_matrix_cube_separation hab hx hy))
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi (hm a).comap_le)
    (hm b).comap_le

variable (d : ℕ)

/-- Proposition 8.4 (range count). Separated cell matrices are independent, and each cell has at
most a dimension-dependent number of neighbors within the separation threshold. -/
theorem cell_matrix_range_count_of_inputs
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)) :
    ∃ C : ℕ, ∀ (M : ABKModel d) (γ cstar : ℝ) (_hM : IsShellModel M γ cstar)
      (n j L' : ℤ), n + 2 < j → j ≤ L' →
      ∀ (p : ℝ), 2 ≤ p → ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
      ∀ (obs : Observation d n),
      let z := triadicLatticePoint (d := d) (j - 2)
      let H (a : Fin d → ℤ) (ω : ℤ → ShellField d) : Mat d := fun i l ↦
        latticeAverage (z a) n (j - 2) (fun y ↦
          powerRankOne p (observationVector M n e' obs (z a) j y ω) i l)
      ∀ a ∈ cellIndex d (j - 2) (L' - 2),
        (∀ b ∈ cellIndex d (j - 2) (L' - 2),
          (1 + Real.sqrt d) * (3 : ℝ) ^ j ≤ ‖z a - z b‖ →
          IndepFun (H a) (H b) M.P.toMeasure) ∧
        {b ∈ cellIndex d (j - 2) (L' - 2) |
          ‖z a - z b‖ < (1 + Real.sqrt d) * (3 : ℝ) ^ j}.ncard ≤ C := by
  obtain ⟨C, hC⟩ := cell_matrix_grid_neighbors d
  obtain ⟨_, _, hobs, _⟩ := l_obs
  refine ⟨C, ?_⟩
  intro M γ cstar hM n j L' hj _ p hp e' he' obs z H a _
  refine ⟨?_, hC j L' a⟩
  intro b _ hab
  exact independent_cell_matrices d hobs M γ cstar hM n j hj.le p hp e' he' obs a b hab

end

end AZCondensed.Slopes
