module

public import MatrixChaos.Composition.L2.Limit
import MatrixChaos.Composition.Jacobian.Difference
import MatrixChaos.Composition.Moments.Jacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform Cauchy estimates for Euler Jacobians

We compare Jacobians by taking finite differences of the two position schemes in each
basis direction. The finite-difference error is uniform over the partitions and starting points.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ s t : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

private theorem flowJacobian_partition_mem {π : List ℝ≥0} (hπ : IsFlowPartition s t π)
    (hs : s₀ ≤ s) (ht : t ≤ Λ) {u : ℝ≥0} (hu : u ∈ π) : u ∈ Icc s₀ Λ := by
  have hn := List.ne_nil_of_mem hu
  have hh : π.head hn = s := by simpa only [List.head?_eq_some_head hn, Option.some.injEq] using hπ.1
  have hl : π.getLast hn = t := by simpa only [List.getLast?_eq_some_getLast hn, Option.some.injEq] using hπ.2.1
  exact ⟨hs.trans (hh ▸ hπ.2.2.rel_head hu), (hl ▸ hπ.2.2.rel_getLast hu).trans ht⟩

private theorem flowJacobian_bounded_multiplier (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ) :
    ∃ B : ℝ, ∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s₀) (b := Λ)).exists_bound_of_continuousOn
    hκ.continuousOn
  refine ⟨B, fun a a' ha haa' ha' => ?_⟩
  obtain ⟨τ, hτ, he⟩ := hb a a' haa'
  rw [he, ← Real.norm_eq_abs]
  exact hB τ ⟨ha.trans hτ.1, hτ.2.trans ha'⟩

/-- Each Jacobian of an Euler composition over a partition has finite `q`-th moment. -/
theorem IsFlowDriver.memLp_fderiv_flowEuler (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (ht : t ≤ Λ) {π : List ℝ≥0} (hπ : IsFlowPartition s t π)
    {q : ℕ} (hq : 2 ≤ q) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => fderiv ℝ (flowEuler V b π ω) x) q P := by
  obtain ⟨B, hB⟩ := flowJacobian_bounded_multiplier (s₀ := s₀) (Λ := Λ) hκ hb
  obtain ⟨C, hC⟩ := h.exists_moment_fderiv_flowEuler_le B hq
  have hM : Measurable (fun ω => fderiv ℝ (flowEuler V b π ω) x) := (h.measurable_fderiv_flowEuler (b := b) π).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  have hp : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  apply (integrable_norm_rpow_iff hM.aestronglyMeasurable hp (ENNReal.natCast_ne_top q)).1
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
    (hC b hB π hπ.2.2 (fun _ hu => flowJacobian_partition_mem hπ hs ht hu) x).1

private theorem flowJacobian_position_cauchy (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s t : ℝ≥0, s₀ ≤ s → s ≤ t → t ≤ Λ →
      ∀ π ρ : List ℝ≥0, IsFlowPartition s t π → IsFlowPartition s t ρ →
      (mesh π : ℝ) ≤ δ → (mesh ρ : ℝ) ≤ δ → ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => flowEuler V b π ω x - flowEuler V b ρ ω x) q P ≤ ENNReal.ofReal ε := by
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_limit_le h hκ hb hq
  let r := ε / (2 * (C + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hCu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := Λ)).uniformContinuousOn_of_continuous
    hκ.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1 hCu (r / 2) (by positivity)
  refine ⟨min δ (r ^ 2 / 2), lt_min hδ (by positivity), fun s t hs hst ht π ρ hπ hρ hπδ hρδ x => ?_⟩
  obtain ⟨L, hL, hlim⟩ := flowDriver_exists_limit h hκ hb hs hst ht x
  let ξ : ℕ → List ℝ≥0 := fun n => gridOn s t (n + 1)
  have hξ : ∀ᶠ n in atTop, IsFlowPartition s t (ξ n) :=
    Eventually.of_forall fun n => isFlowPartition_gridOn hst n.succ_pos
  have hξmesh := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  have hξlim := (hlim q hq).2 atTop ξ hξ hξmesh
  have hclose (ν : List ℝ≥0) (hν : IsFlowPartition s t ν)
      (hm : (mesh ν : ℝ) ≤ min δ (r ^ 2 / 2)) :
      eLpNorm (fun ω => flowEuler V b ν ω x - L ω) q P ≤ ENNReal.ofReal (C * r) := by
    refine (hC s t hs ht x L hL.aestronglyMeasurable atTop ξ hξ hξmesh hξlim ν hν (r / 2)
      (fun u hu v hv huv => ?_)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC0))
    · rw [← Real.dist_eq]
      exact hδ' u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ (huv.trans (hm.trans (min_le_left _ _)))
    · rw [Real.sqrt_le_left hr.le]
      linarith [hm.trans (min_le_right δ (r ^ 2 / 2)), sq_nonneg r]
  change eLpNorm ((fun ω => flowEuler V b π ω x) - (fun ω => flowEuler V b ρ ω x)) _ _ ≤ _
  rw [← sub_sub_sub_cancel_right _ _ L]
  refine (eLpNorm_sub_le h1q).trans ((add_le_add (hclose π hπ hπδ) (hclose ρ hρ hρδ)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 2 * (C + 1) * r = ε := by
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : 2 * (C + 1) ≠ 0)]
  linarith

omit [IsProbabilityMeasure P] in
private theorem flowJacobian_basis_bound :
    ∃ K > (0 : ℝ), ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {D : Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))},
      AEStronglyMeasurable D P → ∀ {A : ℝ}, 0 ≤ A →
      (∀ i : Fin d, eLpNorm (fun ω => D ω (EuclideanSpace.single i 1)) p P ≤ ENNReal.ofReal A) →
      eLpNorm D p P ≤ ENNReal.ofReal (K * A) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  obtain ⟨K, hK, hK'⟩ := e.exists_opNorm_le (F := EuclideanSpace ℝ (Fin d))
  refine ⟨max 1 (K * d), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro p hp D hD A hA hDA
  let Z (i : Fin d) (ω : Ω) := D ω (EuclideanSpace.single i 1)
  have hZ (i : Fin d) : AEStronglyMeasurable (Z i) P :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable hD
  have hpt (ω : Ω) : ‖D ω‖ ≤ K * ∑ i, ‖Z i ω‖ := by
    apply hK' (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro i
    change ‖D ω ((EuclideanSpace.basisFun (Fin d) ℝ) i)‖ ≤ _
    rw [EuclideanSpace.basisFun_apply]
    exact Finset.single_le_sum (f := fun j => ‖Z j ω‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ eLpNorm (K • ∑ i, fun ω => ‖Z i ω‖) p P := eLpNorm_mono hD fun ω => by
      simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hK.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))] using hpt ω
    _ = ‖K‖ₑ * eLpNorm (∑ i, fun ω => ‖Z i ω‖) p P := eLpNorm_const_smul _ _ _ _
    _ ≤ ‖K‖ₑ * ∑ i : Fin d, ENNReal.ofReal A := by
      gcongr
      exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ =>
        (eLpNorm_norm _ (hZ i)).trans_le (hDA i))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ofReal_norm, Real.norm_of_nonneg hK.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg d), ← ENNReal.ofReal_mul hK.le]
      rw [← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)

omit [IsProbabilityMeasure P] in
private theorem flowJacobian_scaled_direction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Ω → E → E} {J K : Ω → E →L[ℝ] E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x e : E) {r A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hpos : ∀ y, eLpNorm (fun ω => F ω y - G ω y) p P ≤ ENNReal.ofReal A)
    (hF : eLpNorm (fun ω => F ω (x + r • e) - F ω x - J ω (r • e)) p P ≤
      ENNReal.ofReal (C * r ^ 2))
    (hG : eLpNorm (fun ω => G ω (x + r • e) - G ω x - K ω (r • e)) p P ≤
      ENNReal.ofReal (C * r ^ 2)) :
    eLpNorm (fun ω => (r • (J ω - K ω)) e) p P ≤ ENNReal.ofReal (2 * A + 2 * C * r ^ 2) := by
  let v := r • e
  let D (y : E) (ω : Ω) := F ω y - G ω y
  let R (ω : Ω) := F ω (x + v) - F ω x - J ω v
  let S (ω : Ω) := G ω (x + v) - G ω x - K ω v
  have he : (fun ω => (r • (J ω - K ω)) e) = (D (x + v) - D x) - (R - S) := by
    funext ω
    simp only [D, R, S, v, Pi.sub_apply, smul_apply, sub_apply, map_smul, smul_sub]
    abel
  rw [he]
  refine ((eLpNorm_sub_le hp).trans (add_le_add
    ((eLpNorm_sub_le hp).trans (add_le_add (hpos (x + v)) (hpos x)))
    ((eLpNorm_sub_le hp).trans (add_le_add hF hG)))).trans_eq ?_
  rw [← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- For sufficiently fine partitions of the same interval, the Euler Jacobians are uniformly
close in `L^q`, uniformly over the starting point and over the intervals `[s, t] ⊆ [s₀, Λ]`. -/
theorem flowDriver_jacobian_cauchy_uniform (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s t : ℝ≥0, s₀ ≤ s → s ≤ t → t ≤ Λ →
      ∀ π ρ : List ℝ≥0, IsFlowPartition s t π → IsFlowPartition s t ρ →
      (mesh π : ℝ) ≤ δ → (mesh ρ : ℝ) ≤ δ → ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => fderiv ℝ (flowEuler V b π ω) x - fderiv ℝ (flowEuler V b ρ ω) x)
        q P ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB⟩ := flowJacobian_bounded_multiplier (s₀ := s₀) (Λ := Λ) hκ hb
  obtain ⟨C, hC, hrem⟩ := h.exists_eLpNorm_flowEuler_remainder_le B hq
  obtain ⟨K, hK, hbasis⟩ := flowJacobian_basis_bound (d := d) (P := P)
  let η := ε / (4 * K)
  let r := η / (C + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrC : C * r ≤ η := by
    have e : (C + 1) * r = η := by
      rw [mul_comm, div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)]
    linarith
  obtain ⟨δ, hδ, hpos⟩ := flowJacobian_position_cauchy h hκ hb hq (show 0 < r * η by positivity)
  refine ⟨δ, hδ, fun s t hs hst ht π ρ hπ hρ hπδ hρδ x => ?_⟩
  let J (ν : List ℝ≥0) (ω : Ω) := fderiv ℝ (flowEuler V b ν ω) x
  let D (ω : Ω) := J π ω - J ρ ω
  have hJ (ν : List ℝ≥0) : Measurable (J ν) :=
    (h.measurable_fderiv_flowEuler ν).comp (measurable_id.prodMk measurable_const)
  have hD : AEStronglyMeasurable (r • D) P := ((hJ π).sub (hJ ρ)).aestronglyMeasurable.const_smul r
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hscaled : eLpNorm (r • D) q P ≤ ENNReal.ofReal (K * (2 * (r * η) + 2 * C * r ^ 2)) := by
    apply hbasis h1q hD (by positivity)
    intro i
    let e := EuclideanSpace.single (𝕜 := ℝ) i 1
    have hnorm : ‖r • e‖ ^ 2 = r ^ 2 := by
      simp [e, norm_smul, Real.norm_of_nonneg hr.le]
    have hR (ν : List ℝ≥0) (hν : IsFlowPartition s t ν) :=
      hrem b hB ν hν.2.2 (fun _ hu => flowJacobian_partition_mem hν hs ht hu) x (r • e)
    exact flowJacobian_scaled_direction_le h1q x e (by positivity) hC
      (hpos s t hs hst ht π ρ hπ hρ hπδ hρδ)
      (by simpa only [hnorm] using hR π hπ) (by simpa only [hnorm] using hR ρ hρ)
  have hprod : K * (2 * (r * η) + 2 * C * r ^ 2) ≤ r * ε := by
    have hηK : K * (4 * η) = ε := by
      calc
        _ = η * (4 * K) := by ring
        _ = _ := div_mul_cancel₀ _ (by positivity)
    calc
      _ = (2 * K * r) * (η + C * r) := by ring
      _ ≤ (2 * K * r) * (η + η) := mul_le_mul_of_nonneg_left (add_le_add_right hrC _) (by positivity)
      _ = r * (K * (4 * η)) := by ring
      _ = _ := by rw [hηK]
  have hscale := hscaled.trans (ENNReal.ofReal_le_ofReal hprod)
  rw [eLpNorm_const_smul r D (q : ℝ≥0∞) P, ← ofReal_norm, Real.norm_of_nonneg hr.le,
    ENNReal.ofReal_mul hr.le] at hscale
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  exact (ENNReal.mul_le_mul_iff_left hr0 ENNReal.ofReal_ne_top).1 (by simpa only [mul_comm] using hscale)

/-- For sufficiently fine partitions of the same interval, the Euler Jacobians are uniformly
close in `L^q`, including uniformly over the starting point. -/
theorem flowDriver_jacobian_cauchy (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) {q : ℕ} (hq : 2 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ π ρ : List ℝ≥0, IsFlowPartition s t π → IsFlowPartition s t ρ →
      (mesh π : ℝ) ≤ δ → (mesh ρ : ℝ) ≤ δ → ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => fderiv ℝ (flowEuler V b π ω) x - fderiv ℝ (flowEuler V b ρ ω) x)
        q P ≤ ENNReal.ofReal ε :=
  let ⟨δ, hδ, H⟩ := flowDriver_jacobian_cauchy_uniform h hκ hb hq hε
  ⟨δ, hδ, H s t hs hst ht⟩

end MatrixChaos
