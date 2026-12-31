module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.Tilt2.ObservationTransport
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # The completed past and the mean of the observation weight. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

section

variable
    (l_obs :
      let shellRestrictionSigma {d : ℕ} (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
      let completedShellRestrictionSigma {d : ℕ} (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood {d : ℕ} (y : Vec d) (n : ℤ) : Set (Vec d) :=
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

include l_obs in
/-- An observation at scale `m` reads the completed lower shells through `m`. -/
theorem observationVector_measurable_sigmaLE_of_inputs
    (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : z ∈ Set.range (triadicLatticePoint (m - 2)))
    (hy : y ∈ Set.range (triadicLatticePoint n))
    (hyz : y ∈ cube z (m - 2))
    (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n) :
    Measurable[sigmaLE M m] (observationVector M n e' obs z m y) := by
  let _ := neZero_of_model M
  obtain ⟨_, _, hObs, _, _, _⟩ := l_obs
  have H := hObs M γ cstar hM n m z y e' hm
    (by obtain ⟨i, rfl⟩ := hz; exact ⟨i, rfl⟩)
    (by obtain ⟨i, rfl⟩ := hy; exact ⟨i, rfl⟩) hyz
  let s : MeasurableSpace (ℤ → ShellField d) :=
    (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
  have hs : s ≤ sigmaLE M m := by
    refine sup_le_sup (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) le_rfl
    exact ((ShellField.continuous_eval x).measurable.comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (I := Set.Iic m) hk)).comap_le
  cases obs with
  | none => exact H.2.1.mono hs le_rfl
  | some rv =>
    have H' := (H.2.2 he').2 rv.1.1 ⟨rv.2.1, rv.2.2.1⟩
    let υ : {v : Vec d // v ∈ cube 0 0} := ⟨rv.1.2, rv.2.2.2⟩
    have hprod : @Measurable _ _ s (s.prod inferInstance)
        (fun ω : ℤ → ShellField d ↦ (ω, υ)) := by
      let _ := s
      exact measurable_id.prodMk measurable_const
    exact (H'.2.comp hprod).mono hs le_rfl

include l_obs in
/-- The arithmetic observation weight is measurable in the same completed
past as its observations. -/
theorem observationTilt_measurable_sigmaLE_of_inputs
    (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (n c : ℤ) (hn : n + 2 ≤ c) (z e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (hz : z ∈ Set.range (triadicLatticePoint (c - 2)))
    (obs : Observation d n) (p : ℝ) :
    Measurable[sigmaLE M c] (observationTilt M n e' obs p z c) := by
  classical
  have hindex : (cellIndex d n (c - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]; positivity)
  have hcell (b : Fin d → ℤ) (hb : b ∈ cellIndex d n (c - 2)) :
      Measurable[sigmaLE M c] (observationVector M n e' obs z c (z + triadicLatticePoint n b)) := by
    apply observationVector_measurable_sigmaLE_of_inputs l_obs M hM n c z _ e' hn hz _ _ he' obs
    · obtain ⟨a, rfl⟩ := hz
      rw [← Prelim.range_latticePoint_add_eq (by omega : n ≤ c - 2) a]
      exact ⟨b, rfl⟩
    · exact Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  let _ := sigmaLE M c
  unfold observationTilt latticeAverage
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hindex]
  refine ((Finset.measurable_sum _ fun b hb ↦ ?_).div_const _).div_const _
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp
    (hcell b (hindex.mem_toFinset.1 hb))).pow_const p)

end

/-- The arithmetic observation moment is invariant under translation to the
origin. -/
theorem tilt_observationMoment_stationary (M : ABKModel d) (hR : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (a : Fin d → ℤ) :
    observationMoment M n e' obs p m a = observationMoment M n e' obs p m 0 := by
  let z := triadicLatticePoint (m - 2) a
  let μ := M.P.toMeasure
  let F (z : Vec d) (ω : ℤ → ShellField d) := latticeAverage z n (m - 2) fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs z m y ω) ^ p
  let τ := ShellField.translateSequence z
  have hτ : MeasurePreserving τ μ μ :=
    ⟨ShellField.measurable_translateSequence z, Cutoff.sequenceLaw_stationary M z⟩
  have hshift : F z = F 0 ∘ τ := by
    funext ω
    simp only [F, Function.comp_apply, latticeAverage, zero_add]
    congr 1
    apply finsum_mem_congr rfl
    intro b hb
    let y := triadicLatticePoint n b
    have hy : y ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨y, hb, zero_add _⟩
    have ht := observationVector_shift M hR n m hm z 0 y e' he' hy obs ω
    simp only [zero_add] at ht
    change Book.Ch02.vecNorm (observationVector M n e' obs z m (z + y) ω) ^ p = _
    rw [add_comm z y, ht]
    rfl
  have hF : AEMeasurable (F 0) μ := by
    apply tilt_latticeAverage_aemeasurable (by omega) 0
    intro i hi
    let y := (0 : Vec d) + triadicLatticePoint n i
    have hy : y ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨_, hi, rfl⟩
    have h := TwoLevel.measurable_startup_observation_of_inner M n m 0 y e' obs hm hy he'
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp h).pow_const p).aemeasurable
  have hz : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  change (∫⁻ ω, ENNReal.ofReal (F z ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (F _ ω) ∂μ
  rw [hz, hshift]
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (F 0 ω)) (Measure.map τ μ) :=
    hτ.map_eq.symm ▸ hF.ennreal_ofReal
  exact (lintegral_map' hf hτ.measurable.aemeasurable).symm.trans (by rw [hτ.map_eq])

/-- At a positive finite scale the translated observation weight has total
mass one. -/
theorem tilt_observationTilt_lintegral_one (M : ABKModel d) (hR : IsRotationInvariant M)
    (n c : ℤ) (hn : n + 2 ≤ c) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n) (p : ℝ) (a : Fin d → ℤ)
    (hpos : 0 < observationMoment M n e' obs p c 0)
    (hfin : observationMoment M n e' obs p c 0 < ⊤) :
    (∫⁻ ω, ENNReal.ofReal (observationTilt M n e' obs p (triadicLatticePoint (c - 2) a) c ω)
      ∂M.P.toMeasure) = 1 := by
  let z := triadicLatticePoint (c - 2) a
  let S := observationMoment M n e' obs p c 0
  let F (ω : ℤ → ShellField d) := latticeAverage z n (c - 2) fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs z c y ω) ^ p
  change (∫⁻ ω, ENNReal.ofReal (F ω / S.toReal) ∂M.P.toMeasure) = _
  have hs : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have he (ω : ℤ → ShellField d) :
      ENNReal.ofReal (F ω / S.toReal) = ENNReal.ofReal (F ω) * S⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_toReal hfin.ne, div_eq_mul_inv]
  simp only [he]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hpos.ne')]
  change observationMoment M n e' obs p c a * S⁻¹ = 1
  rw [tilt_observationMoment_stationary M hR n c hn e' he' obs p a,
    ENNReal.mul_inv_cancel hpos.ne' hfin.ne]

end AZCondensed.Slopes
