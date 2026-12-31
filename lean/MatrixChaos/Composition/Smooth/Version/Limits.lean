module

public import MatrixChaos.Composition.Smooth.Version.Steps
public import MatrixChaos.Composition.Smooth.Limits.Main
import MatrixChaos.Composition.Smooth.Limits.Taylor
import Mathlib.Algebra.Order.Ring.Basic

/-! # Kolmogorov bounds for the `L^q` limits of the derivatives of the Euler compositions

Let `L t` be the `L^q` limit of `D^iφ^π` along partitions of `[0, t]` with vanishing mesh. Then
`E ‖L t(x) - L t'(x')‖^q ≤ M (|t - t'|^{q/2} + ‖x - x'‖^q)` for `t, t' ≤ Λ`, with `M` independent of the
limit field: the bounds for the schemes (time increments between nested partitions,
`exists_lintegral_iteratedFDeriv_split_le`, and two-point bounds, `exists_lintegral_iteratedFDeriv_sub_le`)
pass to the limit by the triangle inequality in `L^q` (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

/-- A bound on the distance of two approximating families passes to their `L^q` limits. -/
theorem eLpNorm_sub_le_of_tendsto {G : Type*} [NormedAddCommGroup G] {ι : Type*} {l : Filter ι}
    [l.NeBot] {U V : ι → Ω → G} {u v : Ω → G} {q : ℕ} (hq : 1 ≤ q)
    (hU : Tendsto (fun n => eLpNorm (fun ω => U n ω - u ω) q P) l (𝓝 0))
    (hV : Tendsto (fun n => eLpNorm (fun ω => V n ω - v ω) q P) l (𝓝 0)) {c : ℝ≥0∞}
    (h : ∀ n, eLpNorm (fun ω => U n ω - V n ω) q P ≤ c) :
    eLpNorm (fun ω => u ω - v ω) q P ≤ c := by
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hT : Tendsto (fun n => eLpNorm (fun ω => U n ω - u ω) q P + c +
      eLpNorm (fun ω => V n ω - v ω) q P) l (𝓝 (0 + c + 0)) :=
    (hU.add tendsto_const_nhds).add hV
  rw [zero_add, add_zero] at hT
  refine ge_of_tendsto' hT fun n => ?_
  have e : (fun ω => u ω - v ω) = -(fun ω => U n ω - u ω) + (fun ω => U n ω - V n ω) +
      fun ω => V n ω - v ω := by
    funext ω; simp only [Pi.add_apply, Pi.neg_apply]; abel
  rw [e]
  refine (eLpNorm_add_le h1q).trans (add_le_add_left ((eLpNorm_add_le h1q).trans ?_) _)
  rw [eLpNorm_neg]
  exact add_le_add le_rfl (h n)

/-- `L t` is the `L^q` limit of the `m`-th jets of the Euler compositions of `[0, t]`, along every
sequence of partitions with vanishing mesh, and is a random variable at each point. -/
@[expose] def IsJetLimit (P : Measure Ω) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → ℝ≥0 → ℝ) (q m : ℕ)
    (L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t x, AEStronglyMeasurable (fun ω => L t ω x) P) ∧
    ∀ t x (π : ℕ → List ℝ≥0), (∀ n, IsFlowPartition 0 t (π n)) →
      Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun ω => iteratedFDeriv ℝ m (flowEuler V b (π n) ω) x -
        L t ω x) q P) atTop (𝓝 0)

/-- The triangle inequality in `L^q` for differences. -/
private theorem eLpNorm_sub_le_add {G : Type*} [NormedAddCommGroup G] {u v w : Ω → G} {q : ℕ}
    (hq : 1 ≤ q) : eLpNorm (fun ω => u ω - w ω) q P ≤
      eLpNorm (fun ω => u ω - v ω) q P + eLpNorm (fun ω => v ω - w ω) q P := by
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have e : (fun ω => u ω - w ω) = (fun ω => u ω - v ω) + fun ω => v ω - w ω := by
    funext ω; simp
  rw [e]
  exact eLpNorm_add_le h1q

/-- **Kolmogorov bound for the limits `L t` of `D^iφ^π`** (`1 ≤ i ≤ k`), uniformly in the limit field. -/
theorem IsFlowDriverK.exists_lintegral_limit_sub_le [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 0 Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ) {q : ℕ} (hq : 2 ≤ q) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∃ M : ℝ≥0, ∀ L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin i => EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)), IsJetLimit P V b q i L →
      ∀ t t' x x', t ≤ Λ → t' ≤ Λ → ∫⁻ ω, ‖L t ω x - L t' ω x'‖ₑ ^ (q : ℝ) ∂P ≤
        M * (edist t t' ^ ((q : ℝ) / 2) + edist x x' ^ (q : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_bound_flowMultiplier (s₀ := 0) (Λ := Λ) hκ hb
  obtain ⟨A, hA0, hA⟩ := h.exists_lintegral_iteratedFDeriv_sub_le B hq
  obtain ⟨CT, hCT0, hCT⟩ := h.exists_lintegral_iteratedFDeriv_split_le B hq hi1 (by omega)
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := hq0
  refine ⟨Real.toNNReal (2 ^ (q - 1) * (CT + A)), fun L ⟨hLm, hL⟩ t t' x x' ht ht' => ?_⟩
  have hgrid {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : IsFlowPartition s t (gridOn s t (n + 1)) :=
    isFlowPartition_gridOn hst n.succ_pos
  have hmesh (s t : ℝ≥0) := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  have hmeas (π : List ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ i (flowEuler V b π ω) z) P :=
    ((h.stronglyMeasurable_iteratedFDeriv_flowEuler (by omega) b π).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  -- the increments between the limits at nested times
  have htime : ∀ s s' : ℝ≥0, s ≤ s' → s' ≤ Λ → ∀ z : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => L s' ω z - L s ω z) q P ≤
        ENNReal.ofReal ((CT * (|(s : ℝ) - s'|) ^ ((q : ℝ) / 2)) ^ (q : ℝ)⁻¹) := by
    intro s s' hss' hs' z
    refine eLpNorm_sub_le_of_tendsto (l := atTop) (U := fun n ω => iteratedFDeriv ℝ i
      (flowEuler V b (gridOn 0 s (n + 1) ++ (gridOn s s' (n + 1)).tail) ω) z)
      (V := fun n ω => iteratedFDeriv ℝ i (flowEuler V b (gridOn 0 s (n + 1)) ω) z) hq1
      (hL s' z _ (fun n => (hgrid zero_le n).split_append (hgrid hss' n))
        (flowPartition_tendsto_mesh_split_append (fun n => hgrid zero_le n) (fun n => hgrid hss' n)
          (hmesh 0 s) (hmesh s s')))
      (hL s z _ (fun n => hgrid zero_le n) (hmesh 0 s)) fun n => ?_
    have e : |(s : ℝ) - s'| = ((s' - s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hss', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hss'))]
    rw [e]
    exact eLpNorm_le_of_lintegral_pow_le ((hmeas _ z).sub (hmeas _ z)) hq0 (by positivity)
      (hCT b hB s s' _ _ (hgrid zero_le n) (hgrid hss' n) hs' z)
  have htime' : ∀ s s' : ℝ≥0, s ≤ Λ → s' ≤ Λ → ∀ z : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => L s ω z - L s' ω z) q P ≤
        ENNReal.ofReal ((CT * (|(s : ℝ) - s'|) ^ ((q : ℝ) / 2)) ^ (q : ℝ)⁻¹) := by
    intro s s' hs hs' z
    rcases le_total s s' with hss' | hss'
    · have e : (fun ω => L s ω z - L s' ω z) = -fun ω => L s' ω z - L s ω z := by
        funext ω; simp
      rw [e, eLpNorm_neg]; exact htime s s' hss' hs' z
    · have := htime s' s hss' hs z
      rwa [abs_sub_comm] at this
  -- the increments in space
  have hspace : ∀ s : ℝ≥0, s ≤ Λ → ∀ z z' : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => L s ω z - L s ω z') q P ≤
        ENNReal.ofReal ((A * ‖z - z'‖ ^ q) ^ (q : ℝ)⁻¹) := by
    intro s hs z z'
    refine eLpNorm_sub_le_of_tendsto (l := atTop) (U := fun n ω => iteratedFDeriv ℝ i
      (flowEuler V b (gridOn 0 s (n + 1)) ω) z)
      (V := fun n ω => iteratedFDeriv ℝ i (flowEuler V b (gridOn 0 s (n + 1)) ω) z') hq1
      (hL s z _ (fun n => hgrid zero_le n) (hmesh 0 s))
      (hL s z' _ (fun n => hgrid zero_le n) (hmesh 0 s)) fun n => ?_
    refine eLpNorm_le_of_lintegral_pow_le ((hmeas _ z).sub (hmeas _ z')) hq0 (by positivity) ?_
    exact hA b hB _ (hgrid zero_le n).2.2 (fun u hu => ⟨zero_le, ((hgrid zero_le n).mem_Icc hu).2.trans hs⟩)
      i hi1 hik z z'
  set δ : ℝ := |(t : ℝ) - t'| with hδ
  set ε : ℝ := ‖x - x'‖ with hε
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hX : eLpNorm (fun ω => L t ω x - L t' ω x') q P ≤ ENNReal.ofReal
      ((CT * δ ^ ((q : ℝ) / 2)) ^ (q : ℝ)⁻¹ + (A * ε ^ q) ^ (q : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_sub_le_add (v := fun ω => L t' ω x) hq1).trans
      (add_le_add (htime' t t' ht ht' x) (hspace t' ht' x x'))
  have hint := lintegral_pow_le_of_eLpNorm_le ((hLm t x).sub (hLm t' x')) hq0 hX
  have en (z : ContinuousMultilinearMap ℝ (fun _ : Fin i => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) : ‖z‖ₑ ^ (q : ℝ) = ENNReal.ofReal (‖z‖ ^ q) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq'.le, Real.rpow_natCast]
  have hc1 : ((CT * δ ^ ((q : ℝ) / 2)) ^ (q : ℝ)⁻¹) ^ q = CT * δ ^ ((q : ℝ) / 2) :=
    Real.rpow_inv_natCast_pow (by positivity) hq0.ne'
  have hc2 : ((A * ε ^ q) ^ (q : ℝ)⁻¹) ^ q = A * ε ^ q :=
    Real.rpow_inv_natCast_pow (by positivity) hq0.ne'
  have hreal : (((CT * δ ^ ((q : ℝ) / 2)) ^ (q : ℝ)⁻¹ + (A * ε ^ q) ^ (q : ℝ)⁻¹) ^ q) ≤
      2 ^ (q - 1) * (CT + A) * (δ ^ ((q : ℝ) / 2) + ε ^ q) := by
    refine (add_pow_le (by positivity) (by positivity) q).trans ?_
    rw [hc1, hc2]
    have h1 : 0 ≤ δ ^ ((q : ℝ) / 2) := by positivity
    have h2 : 0 ≤ ε ^ q := by positivity
    have : 0 ≤ (2 : ℝ) ^ (q - 1) := by positivity
    nlinarith [mul_nonneg this (mul_nonneg hA0 h1), mul_nonneg this (mul_nonneg hCT0 h2)]
  have hed1 : edist t t' = ENNReal.ofReal δ := by
    rw [edist_dist, NNReal.dist_eq]
  have hed2 : edist x x' = ENNReal.ofReal ε := by
    rw [edist_dist, dist_eq_norm]
  simp only [en]
  refine hint.trans ((ENNReal.ofReal_le_ofReal hreal).trans ?_)
  rw [hed1, hed2, ENNReal.ofReal_rpow_of_nonneg hδ0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hε0 hq'.le, Real.rpow_natCast,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  rfl

end MatrixChaos
