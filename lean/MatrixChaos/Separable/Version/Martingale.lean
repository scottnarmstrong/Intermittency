module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.sepChaos_spec

/-! # The separable Euler limit in the filtration of the full noise -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem partition_limit (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (π : ℕ → List ℝ≥0) (hπ : ∀ n, IsPartition t (π n))
    (hm : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (nhds 0)) :
    TendstoInL2 P (fun n => eulerProd (fun s ω => β • X s ω x) (π n)) atTop
      (sepChaos hX β t x) := by
  obtain ⟨L, _, hL⟩ := ((hX.isSlBrownian_apply hk₀1 x).isEulerDriver β t).exists_limit
  let ρ (n : ℕ) := if t = 0 then [0] else uniformPartition t (2 ^ n)
  have hρ (n : ℕ) : IsPartition t (ρ n) := by
    by_cases ht : t = 0
    · simp only [ρ, ht, ite_true]
      exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
    · simp only [ρ, ite_eq_right ht]
      exact isPartition_uniformPartition (pos_iff_ne_zero.2 ht) (by positivity)
  have hρm : Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (nhds 0) := by
    by_cases ht : t = 0
    · simpa only [ρ, ht, ite_true, mesh_singleton, NNReal.coe_zero] using tendsto_const_nhds
    · simpa only [ρ, ite_eq_right ht] using EulerL2.tendsto_mesh_uniformPartition
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)) t
  have he (n : ℕ) : eulerProd (fun s ω => β • X s ω x) (ρ n) =
      eulerProduct (fun s ω => X s ω x) β t (2 ^ n) := by
    rw [eulerProduct_eq_eulerProd]
    by_cases ht : t = 0
    · funext ω
      simp [ρ, ht]
    · simp only [ρ, ite_eq_right ht]
  have hae : L =ᵐ[P] sepChaos hX β t x :=
    (hL atTop ρ (.of_forall hρ) hρm).ae_eq
      (by simpa only [he] using (sepChaos_spec hX β t x).1)
  have h := hL atTop π (.of_forall hπ) hm
  refine ⟨(sepChaos_spec hX β t x).1.1, fun i j => (h.2 i j).congr fun n => ?_⟩
  exact eLpNorm_congr_ae (hae.mono fun ω hω => by simp only [hω])

omit [IsProbabilityMeasure P] in
private theorem indep_sep_scaled_future (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (T s : ℝ≥0) :
      Indep (MeasurableSpace.comap
        (fun ω (v : Set.Icc s T) => β • X v ω x - β • X s ω x) inferInstance) (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s) P := by
    let future := ⨆ r : ℝ≥0, MeasurableSpace.comap
      (fun ω z => X (s + r) ω z - X s ω z) inferInstance
    have hm : Measurable[future] (fun ω (v : Set.Icc s T) => β • X v ω x - β • X s ω x) := by
      simp only [← smul_sub]
      refine Measurable.of_eval fun v => ?_
      have hv : Measurable[future] (fun ω z => X (s + (v.1 - s)) ω z - X s ω z) :=
        Measurable.of_comap_le (le_iSup (fun r : ℝ≥0 =>
          MeasurableSpace.comap (fun ω z => X (s + r) ω z - X s ω z) inferInstance) (v.1 - s))
      rw [add_tsub_cancel_of_le v.2.1] at hv
      exact ((measurable_pi_apply x).comp hv).const_smul β
    have hi := @IsSepNoise.indep_increments_past d Ω mΩ P X σS2 σΩ2 k₀ hX s
    exact @indep_of_indep_of_le Ω _ _ _ _ mΩ P hi
      (@Measurable.comap_le _ _ future _ _ hm) le_rfl

/-- Each entry of a measurable version of the separable chaos at a fixed point is a
martingale for the null-augmented filtration of the entire driving field. -/
theorem sepChaos_entry_martingale (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hY : ∀ t, Y t =ᵐ[P] sepChaos hX β t x)
    (i j : Fin d) :
    Martingale (fun s ω => Y s ω i j)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))) P := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hadp (u : ℝ≥0) : Measurable[ℱ u] fun ω => β • X u ω x := by
    have hu : Measurable[ℱ u] (X u) :=
      Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂ (f := fun s (_ : s ≤ u) =>
        MeasurableSpace.comap (X s) inferInstance) u le_rfl))
    let : MeasurableSpace Ω := ℱ u
    exact ((measurable_pi_apply x).comp hu).const_smul β
  have hL (t : ℝ≥0) (π : ℕ → List ℝ≥0) (hπ : ∀ n, IsPartition t (π n))
      (hm : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (nhds 0)) :
      TendstoInL2 P (fun n => eulerProd (fun s ω => β • X s ω x) (π n)) atTop (Y t) := by
    have h := partition_limit hX hk₀1 β x t π hπ hm
    refine ⟨fun i j => (h.1 i j).ae_eq ((hY t).mono fun ω hω => by simp only [hω]),
      fun i j => (h.2 i j).congr fun n => ?_⟩
    exact eLpNorm_congr_ae ((hY t).mono fun ω hω => by simp only [hω])
  have hm (T : ℝ≥0) :
      Martingale (fun s ω => Y (min s T) ω i j)
        ⟨fun s => ℱ (min s T), fun _ _ hst => ℱ.mono (min_le_min hst le_rfl),
          fun s => ℱ.le (min s T)⟩ P :=
    ((hX.isSlBrownian_apply hk₀1 x).isEulerDriver β T).martingale_limit ℱ
      (fun u _ => hadp u) (fun s _ => indep_sep_scaled_future hX β x T s) (fun _ => le_sup_right)
      (fun _ _ hst => min_le_min hst le_rfl) (fun _ => min_le_right _ _)
      (fun s => hYm (min s T)) (fun s => hL (min s T)) i j
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · have hh := (hm s).stronglyMeasurable s
    change StronglyMeasurable[ℱ (min s s)] (fun ω => Y (min s s) ω i j) at hh
    revert hh
    rw [min_self]
    exact id
  · simpa only [min_eq_left hst, min_self] using (hm t).condExp_ae_eq hst

end MatrixChaos.Separable
