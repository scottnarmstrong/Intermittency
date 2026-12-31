module

public import MatrixChaos.Common.Euler.L2.Refinement
public import MatrixChaos.Frozen.Defs.TendstoInL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-! # The common (L^2) limit of Euler products -/

public section

open MeasureTheory Filter Topology ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.EulerL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {d : ℕ} {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The real (L^2) norm is the square root of the second moment. -/
theorem lpNorm_two_eq_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    lpNorm f 2 P = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_natCast, sq_abs]

/-- The uniform meshes converge to zero whenever the number of steps tends to infinity. -/
theorem tendsto_mesh_uniformPartition {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (T : ℝ≥0) :
    Tendsto (fun n => (mesh (uniformPartition T (N n)) : ℝ)) l (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (T : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hN)).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  rw [mesh_uniformPartition T hn, NNReal.coe_div, NNReal.coe_natCast]
  rfl

private theorem norm_sub_toLp_eq {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖hf.toLp f - hg.toLp g‖ = lpNorm (fun ω => f ω - g ω) 2 P := by
  rw [← MemLp.toLp_sub hf hg, Lp.norm_toLp]
  rfl

private theorem memLp_partition_entry [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {π : List ℝ≥0} (hπ : IsPartition Λ π) (i j : Fin d) :
    MemLp (fun ω => eulerProd B π ω i j) 2 P := by
  simpa only [zero_add] using
    (block_estimates h (a := 0) (by simp) hπ).1 i j

private noncomputable def entryLp [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    (i j : Fin d) (π : {π : List ℝ≥0 // IsPartition Λ π}) : Lp ℝ 2 P :=
  (memLp_partition_entry h π.2 i j).toLp _

private theorem entryLp_dist_le [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {C : ℝ} (hC : ∀ π π' : List ℝ≥0, IsPartition Λ π → IsPartition Λ π' →
      (∀ t ∈ π, t ∈ π') → ∀ i j,
      ∫ ω, (eulerProd B π ω - eulerProd B π' ω) i j ^ 2 ∂P ≤ C * mesh π)
    (i j : Fin d) (π σ : {π : List ℝ≥0 // IsPartition Λ π}) :
    dist (entryLp h i j π) (entryLp h i j σ) ≤
      Real.sqrt (C * mesh π.val) + Real.sqrt (C * mesh σ.val) := by
  obtain ⟨ρ, hρ, hπ, hσ⟩ := π.2.exists_common_refinement σ.2
  have href (τ : {π : List ℝ≥0 // IsPartition Λ π}) (ht : ∀ t ∈ τ.val, t ∈ ρ) :
      dist (entryLp h i j τ) (entryLp h i j ⟨ρ, hρ⟩) ≤ Real.sqrt (C * mesh τ.val) := by
    rw [dist_eq_norm, entryLp, entryLp, norm_sub_toLp_eq]
    have hl : MemLp (fun ω => eulerProd B τ.val ω i j - eulerProd B ρ ω i j) 2 P :=
      (memLp_partition_entry h τ.2 i j).sub (memLp_partition_entry h hρ i j)
    change lpNorm (fun ω => eulerProd B τ.val ω i j - eulerProd B ρ ω i j) 2 P ≤ _
    rw [lpNorm_two_eq_sqrt_integral_sq hl]
    exact Real.sqrt_le_sqrt (hC _ _ τ.2 hρ ht i j)
  exact (dist_triangle_right _ _ (entryLp h i j ⟨ρ, hρ⟩)).trans
    (add_le_add (href π hπ) (href σ hσ))

private theorem exists_small_mesh_sequence (Λ : ℝ≥0) :
    ∃ π : ℕ → {π : List ℝ≥0 // IsPartition Λ π},
      Tendsto (fun n => (mesh (π n).val : ℝ)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ Λ) with h | h
  · subst Λ
    exact ⟨fun _ => ⟨[0], ⟨rfl, rfl, List.pairwise_singleton _ _⟩⟩, by simpa only [mesh_singleton, NNReal.coe_zero]
      using tendsto_const_nhds⟩
  · refine ⟨fun n => ⟨uniformPartition Λ (n + 1),
      isPartition_uniformPartition h (Nat.succ_pos n)⟩, ?_⟩
    exact tendsto_mesh_uniformPartition (tendsto_add_atTop_nat 1) Λ

private theorem exists_entry_limit [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    (i j : Fin d) :
    ∃ f : Ω → ℝ, Measurable f ∧ MemLp f 2 P ∧ ∃ C : ℝ, ∀ π : List ℝ≥0,
      IsPartition Λ π → lpNorm (fun ω => eulerProd B π ω i j - f ω) 2 P ≤
        Real.sqrt (C * mesh π) := by
  obtain ⟨C, _, hC⟩ := IsEulerDriver.exists_sq_sub_le d C₀ Λ
  have hbound := entryLp_dist_le h (hC h) i j
  obtain ⟨π, hπ⟩ := exists_small_mesh_sequence Λ
  have hsmall : Tendsto (fun n => Real.sqrt (C * mesh (π n).val)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hπ.const_mul C).sqrt
  have hCauchy : CauchySeq (fun n => entryLp h i j (π n)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have he := hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    exact ⟨N, fun n hn m hm => (hbound (π n) (π m)).trans_lt (by linarith [hN n hn, hN m hm])⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
  let f := (Lp.aestronglyMeasurable x).mk x
  have hfx : ⇑x =ᵐ[P] f := (Lp.aestronglyMeasurable x).ae_eq_mk
  have hf : MemLp f 2 P := (Lp.memLp x).ae_eq hfx
  refine ⟨f, (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable, hf, C, ?_⟩
  intro τ hτ
  have heq : hf.toLp f = x := Lp.ext (hf.coeFn_toLp.trans hfx.symm)
  have hdist : dist (entryLp h i j ⟨τ, hτ⟩) x ≤ Real.sqrt (C * mesh τ) := by
    have hrs := (tendsto_const_nhds (x := Real.sqrt (C * mesh τ))).add hsmall
    rw [add_zero] at hrs
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hx) hrs
      fun n => hbound ⟨τ, hτ⟩ (π n)
  rw [← heq, dist_eq_norm, entryLp, norm_sub_toLp_eq] at hdist
  exact hdist

/-- An eventually square-integrable family converges in the extended (L^2) norm when
its real (L^2) norm converges to zero. -/
theorem tendsto_eLpNorm_two_zero {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ}
    (hf : ∀ᶠ n in l, MemLp (f n) 2 P)
    (ht : Tendsto (fun n => lpNorm (f n) 2 P) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 P) l (𝓝 0) := by
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simp only [ENNReal.ofReal_zero] at hh
  exact hh.congr' (hf.mono fun _ hn => ofReal_lpNorm hn)

end MatrixChaos.EulerL2

namespace MatrixChaos.IsEulerDriver

open EulerL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {d : ℕ} {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- One measurable (L^2) limit works for all partitions whose mesh tends to zero. -/
theorem exists_limit [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable L ∧ ∀ {ι : Type*} (l : Filter ι) (π : ι → List ℝ≥0),
      (∀ᶠ n in l, IsPartition Λ (π n)) → Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0) →
        TendstoInL2 P (fun n => eulerProd B (π n)) l L := by
  choose f hfm hf C hC using exists_entry_limit h
  let L : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => Matrix.of fun i j => f i j ω
  refine ⟨L, Measurable.of_eval fun i => Measurable.of_eval fun j => hfm i j, ?_⟩
  intro ι l π hπ hmesh
  refine ⟨hf, fun i j => tendsto_eLpNorm_two_zero (hπ.mono fun n hn =>
    (memLp_partition_entry h hn i j).sub (hf i j)) ?_⟩
  have hu : Tendsto (fun n => Real.sqrt (C i j * mesh (π n))) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hmesh.const_mul (C i j)).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => lpNorm_nonneg) (hπ.mono fun n hn => hC i j (π n) hn)

/-- In particular, the dyadic Euler products admit a measurable squared-integrable limit. -/
theorem exists_limit_dyadic [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct B 1 Λ (2 ^ n)) atTop L := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ Λ) with hΛ | hΛ
  · subst Λ
    refine ⟨fun _ => 1, fun i j => memLp_const _, fun i j => ?_⟩
    simp [eulerProduct_eq_eulerProd]
  · obtain ⟨L, _, hL⟩ := h.exists_limit
    have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    refine ⟨L, ?_⟩
    simpa only [eulerProduct_eq_eulerProd, one_smul] using
      hL atTop (fun n : ℕ => uniformPartition Λ (2 ^ n))
        (Eventually.of_forall fun n => isPartition_uniformPartition hΛ (by positivity))
        (tendsto_mesh_uniformPartition hN Λ)

end MatrixChaos.IsEulerDriver
