module

public import MatrixChaos.Composition.Backward.Partition
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Jacobian.Limit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Any partition of a reversed interval gives the same limits as the dyadic schemes. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s r t T : ℝ≥0}

omit [IsProbabilityMeasure P] in
private theorem backFlow_tendsto_congr {F : Type*} [NormedAddCommGroup F] {q : ℝ≥0∞}
    {A B : ℕ → Ω → F} {L L' : Ω → F} (hq : q ≠ 0)
    (hA : Tendsto (fun n => eLpNorm (fun ω => A n ω - L ω) q P) atTop (𝓝 0))
    (hA' : Tendsto (fun n => eLpNorm (fun ω => A n ω - L' ω) q P) atTop (𝓝 0))
    (hB : Tendsto (fun n => eLpNorm (fun ω => B n ω - L' ω) q P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => B n ω - L ω) q P) atTop (𝓝 0) := by
  have he := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (f := A) (g := L') hq hA')
    (tendstoInMeasure_of_tendsto_eLpNorm (f := A) (g := L) hq hA)
  exact hB.congr fun _ => eLpNorm_congr_ae (he.mono fun ω hω => by rw [hω])

/-- The dyadic limits agree with those of arbitrary vanishing-mesh partitions,
including partitions obtained by joining grids at an intermediate time. -/
theorem backFlow_tendsto_partitions (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s ≤ t) (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) {q : ℕ} (hq : 2 ≤ q)
    {L : Ω → EuclideanSpace ℝ (Fin d)}
    {J : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hL : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - L ω) q P) atTop (𝓝 0))
    (hJ : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω) q P) atTop (𝓝 0))
    {π : ℕ → List ℝ≥0} (hπ : ∀ n, IsFlowPartition (T - t) (T - s) (π n))
    (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun ω => flowEuler (revNoise W T) (fun _ v => Real.sqrt (g (T - v))) (π n) ω x - L ω)
        q P) atTop (𝓝 0) ∧
    Tendsto (fun n =>
      eLpNorm (fun ω => fderiv ℝ
        (flowEuler (revNoise W T) (fun _ v => Real.sqrt (g (T - v))) (π n) ω) x - J ω)
        q P) atTop (𝓝 0) := by
  let κ (v : ℝ≥0) := Real.sqrt (g (T - v))
  have hκ : Continuous κ := Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hb (a v : ℝ≥0) (hav : a ≤ v) : ∃ τ ∈ Icc a v, κ v = κ τ := ⟨v, ⟨hav, le_rfl⟩, rfl⟩
  have h := hW.isFlowDriver_rev hd hQ T
  have hs' := tsub_le_tsub_left hst T
  obtain ⟨L', _, hLc⟩ := flowDriver_exists_limit h hκ (b := fun _ v => κ v) hb zero_le hs' tsub_le_self x
  obtain ⟨J', _, hJc⟩ := flowDriver_jacobian_limit h hκ (b := fun _ v => κ v) hb zero_le hs' tsub_le_self
  let ρ (n : ℕ) := gridOn (T - t) (T - s) (2 ^ n)
  have he (n : ℕ) : compEulerBack W g s t (2 ^ n) = flowEuler (revNoise W T) (fun _ v => κ v) (ρ n) :=
    compEulerBack_eq_flowEuler_horizon hst ht (pow_pos (by decide) _)
  have hN : Tendsto (fun n : ℕ => 2 ^ n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hρ : ∀ᶠ n in atTop, IsFlowPartition (T - t) (T - s) (ρ n) :=
    Eventually.of_forall fun _ => isFlowPartition_gridOn hs' (pow_pos (by decide) _)
  have hρmesh := tendsto_mesh_gridOn hN (T - t) (T - s)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp_rw [he] at hL hJ
  exact ⟨backFlow_tendsto_congr hq0 hL ((hLc q hq).2 atTop ρ hρ hρmesh)
      ((hLc q hq).2 atTop π (.of_forall hπ) hmesh),
    backFlow_tendsto_congr hq0 hJ ((hJc x q (ENNReal.natCast_ne_top q)).2 atTop ρ hρ hρmesh)
      ((hJc x q (ENNReal.natCast_ne_top q)).2 atTop π (.of_forall hπ) hmesh)⟩

omit [IsProbabilityMeasure P] in
/-- Limits on a pair of adjacent intervals can be compared using the concatenation
of their dyadic grids inside any fixed reversal horizon. -/
theorem backFlow_joined_grid (hsr : s ≤ r) (hrt : r ≤ t) :
    let π (n : ℕ) := gridOn (T - t) (T - r) (2 ^ n) ++ (gridOn (T - r) (T - s) (2 ^ n)).tail
    (∀ n, IsFlowPartition (T - t) (T - s) (π n)) ∧
      Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) := by
  let a := T - t
  let b := T - r
  let c := T - s
  have hab : a ≤ b := tsub_le_tsub_left hrt T
  have hbc : b ≤ c := tsub_le_tsub_left hsr T
  have h (n : ℕ) := backFlow_partition_append
    (isFlowPartition_gridOn hab (N := 2 ^ n) (pow_pos (by decide) _))
    (isFlowPartition_gridOn hbc (N := 2 ^ n) (pow_pos (by decide) _))
  have hN : Tendsto (fun n : ℕ => 2 ^ n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ⟨fun n => (h n).1, ?_⟩
  simpa only [max_self] using
    ((tendsto_mesh_gridOn hN a b).max (tendsto_mesh_gridOn hN b c)).congr (fun n => by
      rw [(h n).2, NNReal.coe_max])

end MatrixChaos
