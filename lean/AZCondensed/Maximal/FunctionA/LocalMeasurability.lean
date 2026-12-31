module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Measurability of the two terms in the local child factor -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (continuous_vecNorm)
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem child_grid_measurable_mean {Ω : Type*} [MeasurableSpace Ω] (n i : ℤ) (hi : n + 2 ≤ i)
    (y : Vec d) (f : Vec d → Ω → ℝ)
    (hf : ∀ b : cellIndex d n (i - 2), Measurable (f (y + triadicLatticePoint n b.1))) :
    Measurable (fun ω ↦ latticeAverage y n (i - 2) (fun x ↦ f x ω)) := by
  classical
  have hfin : (cellIndex d n (i - 2)).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex (by omega : n ≤ i - 2)]
    positivity)
  let : Fintype (cellIndex d n (i - 2)) := hfin.fintype
  unfold latticeAverage
  simp only [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact (Finset.measurable_sum _ fun b _ ↦ hf b).div_const _

/-- The spatial mean of the power of the observation-vector norm is Borel
and is measurable with respect to the augmented local shell restriction. -/
theorem child_observation_mean_measurable_of_inputs
    (observations :
      let shellRestrictionSigma (L : ℤ) (U : Set (Vec d)) : MeasurableSpace (ℤ → ShellField d) :=
        ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∀ [NeZero d],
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
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (n i : ℤ) (hi : n + 2 ≤ i) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (z : Fin d → ℤ) :
    let m₀ : MeasurableSpace (ℤ → ShellField d) := inferInstance
    let y := triadicLatticePoint (i - 2) z
    let m : MeasurableSpace (ℤ → ShellField d) :=
      (⨆ k ≤ i, ⨆ x ∈ cube y i, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
    let J := fun ω ↦ ENNReal.ofReal (latticeAverage y n (i - 2)
      (fun x ↦ Book.Ch02.vecNorm (observationVector M n e' obs y i x ω) ^ p))
    @Measurable _ _ m₀ _ J ∧ @Measurable _ _ m _ J := by
  intro m₀ y m J
  obtain ⟨_, _, hobs, _⟩ := @observations (neZero_of_model M)
  have hvec (b : cellIndex d n (i - 2)) :
      let x := y + triadicLatticePoint n b.1
      @Measurable _ _ m₀ _ (observationVector M n e' obs y i x) ∧
        @Measurable _ _ m _ (observationVector M n e' obs y i x) := by
    intro x
    have hz : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ (i - 2) • fun l ↦ (k l : ℝ) := ⟨z, rfl⟩
    have hx : ∃ k : Fin d → ℤ, x = (3 : ℝ) ^ n • fun l ↦ (k l : ℝ) := by
      have hh : x ∈ Set.range (fun b ↦ triadicLatticePoint (i - 2) z + triadicLatticePoint n b) := ⟨b.1, rfl⟩
      rw [Prelim.range_latticePoint_add_eq (by omega : n ≤ i - 2) z] at hh
      obtain ⟨k, hk⟩ := hh
      exact ⟨k, hk.symm⟩
    have hxy : x ∈ cube y (i - 2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
      simp only [x, vadd_eq_add, neg_add_cancel_left]
      exact b.2
    obtain ⟨hcell, hcell', hinc⟩ := hobs M γ cstar hM n i y x e' hi hz hx hxy
    cases obs with
    | none => exact ⟨hcell, hcell'⟩
    | some rv =>
        rcases rv with ⟨⟨r, v⟩, hr, hr', hv⟩
        obtain ⟨hf, hf'⟩ := (hinc he').2 r ⟨hr, hr'⟩
        let υ : {v : Vec d // v ∈ cube 0 0} := ⟨v, hv⟩
        let emb (ω : ℤ → ShellField d) := (ω, υ)
        let f (t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0}) :=
          observationVector M n e' (some ⟨(r, t.2.1), hr, hr', t.2.2⟩) y i x t.1
        have hf₀ : @Measurable _ _ (m₀.prod inferInstance) _ f := hf
        have hf₁ : @Measurable _ _ (m.prod inferInstance) _ f := hf'
        have h₀ : @Measurable _ _ m₀ (m₀.prod inferInstance) emb :=
          (@measurable_id _ m₀).prodMk measurable_const
        have h₁ : @Measurable _ _ m (m.prod inferInstance) emb :=
          (@measurable_id _ m).prodMk measurable_const
        change @Measurable _ _ m₀ _ (f ∘ emb) ∧ @Measurable _ _ m _ (f ∘ emb)
        exact ⟨hf₀.comp h₀, hf₁.comp h₁⟩
  let F (x : Vec d) (ω : ℤ → ShellField d) := Book.Ch02.vecNorm (observationVector M n e' obs y i x ω) ^ p
  have meas_pow : Measurable (fun v : Vec d ↦ Book.Ch02.vecNorm v ^ p) :=
    continuous_vecNorm.measurable.pow_const _
  exact ⟨(@child_grid_measurable_mean _ _ m₀ n i hi y F (fun b ↦ meas_pow.comp (hvec b).1)).ennreal_ofReal,
    (@child_grid_measurable_mean _ _ m n i hi y F (fun b ↦ meas_pow.comp (hvec b).2)).ennreal_ofReal⟩

end AZCondensed.Maximal
