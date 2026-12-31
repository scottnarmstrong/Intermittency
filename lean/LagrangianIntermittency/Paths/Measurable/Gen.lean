module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A Borel representative of a measurable family of `L¹` functions (*Lagrangian intermittency*, Lemma 7.3, 07:73–76)

If `ω ↦ ∫_{B ∩ U} H_ω` is measurable for every closed ball `B` and `H_ω` is integrable on `U`, then
there is a jointly Borel `G` with `G ω = H_ω` a.e. on `U` and `G ω = 0` off `U`: the limit
of the averages over the dyadic cubes containing `x` (Lebesgue's differentiation theorem), where it
exists. The averages are measurable in `(ω, x)` because the dyadic cell of `x` takes countably many
values, so no continuity in `x` is needed.
-/

public section

open MeasureTheory Metric Filter Topology

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- The center of the dyadic cell of side `2^{-j}` with index `k`. -/
private noncomputable def dyadicCenter (j : ℕ) (k : Fin d → ℤ) : (Fin d → ℝ) :=
  fun i ↦ ((k i : ℝ) + 1 / 2) * (1 / 2) ^ j

/-- The index of the dyadic cell of side `2^{-j}` containing `x`. -/
private noncomputable def dyadicIndex (j : ℕ) (x : (Fin d → ℝ)) : Fin d → ℤ :=
  fun i ↦ ⌊x i * (2 : ℝ) ^ j⌋

private theorem measurable_dyadicIndex (j : ℕ) : Measurable (dyadicIndex (d := d) j) :=
  Measurable.of_eval fun i ↦ Int.measurable_floor.comp ((measurable_pi_apply i).mul_const _)

private theorem mem_closedBall_dyadicCenter (j : ℕ) (x : (Fin d → ℝ)) :
    x ∈ closedBall (dyadicCenter j (dyadicIndex j x)) ((1 / 2) * (1 / 2) ^ j) := by
  rw [mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  have h1 := Int.floor_le (x i * (2 : ℝ) ^ j)
  have h2 := Int.lt_floor_add_one (x i * (2 : ℝ) ^ j)
  have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hq : ((1 / 2 : ℝ) ^ j) * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have hx : x i = (x i * 2 ^ j) * (1 / 2) ^ j := by
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ j), hq, mul_one]
  have h3 := mul_le_mul_of_nonneg_right h1 hp.le
  have h4 := mul_le_mul_of_nonneg_right h2.le hp.le
  rw [Real.dist_eq, abs_le]
  simp only [dyadicCenter, dyadicIndex]
  constructor <;> nlinarith

/-- A jointly Borel representative of a measurable family of integrable functions on `U`
(Lebesgue's differentiation theorem along dyadic cubes). -/
theorem exists_borel_representative {Ω : Type*} [MeasurableSpace Ω] {U : Set (Fin d → ℝ)}
    (hU : MeasurableSet U) {H : Ω → (Fin d → ℝ) → (Fin d → ℝ)}
    (hint : ∀ ω, IntegrableOn (H ω) U)
    (hmeas : ∀ (c : Fin d → ℝ) (r : ℝ), Measurable fun ω ↦ ∫ y in closedBall c r ∩ U, H ω y) :
    ∃ G : Ω → (Fin d → ℝ) → (Fin d → ℝ), Measurable (fun q : Ω × (Fin d → ℝ) ↦ G q.1 q.2) ∧
      (∀ ω, ∀ x ∉ U, G ω x = 0) ∧ ∀ ω, G ω =ᵐ[volume.restrict U] H ω := by
  classical
  let F : Ω → (Fin d → ℝ) → (Fin d → ℝ) := fun ω ↦ U.indicator (H ω)
  let r : ℕ → ℝ := fun j ↦ (1 / 2) * (1 / 2) ^ j
  let A : ℕ → Ω × (Fin d → ℤ) → (Fin d → ℝ) := fun j p ↦
    ⨍ y in closedBall (dyadicCenter j p.2) (r j), F p.1 y
  have hA : ∀ j, Measurable fun q : Ω × (Fin d → ℝ) ↦ A j (q.1, dyadicIndex j q.2) := by
    intro j
    have : Measurable (A j) := by
      refine measurable_from_prod_countable_left fun k ↦ ?_
      simp only [A, setAverage_eq, F, setIntegral_indicator hU]
      exact (hmeas (dyadicCenter j k) (r j)).const_smul
        ((volume.real (closedBall (dyadicCenter j k) (r j)))⁻¹)
    exact this.comp (measurable_fst.prodMk ((measurable_dyadicIndex j).comp measurable_snd))
  let C : Set (Ω × (Fin d → ℝ)) :=
    {q | ∃ l, Tendsto (fun j ↦ A j (q.1, dyadicIndex j q.2)) atTop (𝓝 l)}
  have hC : MeasurableSet C :=
    StronglyMeasurable.measurableSet_exists_tendsto fun j ↦ (hA j).stronglyMeasurable
  refine ⟨fun ω x ↦ if (x ∈ U ∧ (ω, x) ∈ C) then limUnder atTop (fun j ↦ A j (ω, dyadicIndex j x))
      else 0, ?_, fun ω x hx ↦ by simp [hx], fun ω ↦ ?_⟩
  · refine Measurable.ite (measurable_snd hU |>.inter hC) ?_ measurable_const
    exact (StronglyMeasurable.limUnder fun j ↦ (hA j).stronglyMeasurable).measurable
  · have hF : LocallyIntegrable (F ω) volume :=
      ((integrable_indicator_iff hU).2 (hint ω)).locallyIntegrable
    have h := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hF 1
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hU] with x hx hxU
    have ht := hx (l := atTop) (fun j ↦ dyadicCenter j (dyadicIndex j x)) r ?_ ?_
    · have ht' : Tendsto (fun j ↦ A j (ω, dyadicIndex j x)) atTop (𝓝 (H ω x)) := by
        simpa [F, hxU] using ht
      have hxC : (ω, x) ∈ C := ⟨_, ht'⟩
      simp only [hxU, true_and, hxC, ↓reduceIte]
      exact ht'.limUnder_eq
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j ↦ ?_⟩
      · simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (1 / 2 : ℝ)
      · simp only [r, Set.mem_Ioi]; positivity
    · exact Eventually.of_forall fun j ↦ by simpa [r] using mem_closedBall_dyadicCenter j x

end LagrangianIntermittency.Paths
