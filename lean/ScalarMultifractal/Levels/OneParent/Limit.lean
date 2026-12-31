module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Levels.OneParent.Arrays
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Zero.Comparison.Limit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The zero-viscosity limit of the implication for one parent

Source: `sections/07-levels.tex:135` (proof of Proposition 7.5, Step 7). The matrices of finitely many cubes
converge almost surely along some viscosities. The relaxed implication is closed, so the bound of the
probability of its failure passes to the energy measure at zero viscosity.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

open Parent

variable {d : ℕ}

/-- The mass of a cube in `D` at positive viscosity, by its energy tensor. -/
theorem viscousMeasure_cube [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) {q : Vec d} {k : ℤ} (hQ : cube q k ⊆ cube 0 0) :
    viscousMeasure M ω e (cube q k) =
      quadMass e ((volume (cube q k)).toReal • energyTensor M 0 (cube q k) ω) := by
  cases e with
  | none =>
    simp only [viscousMeasure, quadMass, Measure.finsetSum_apply, slopeViscousMeasure_cube M ω _ hQ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      mul_nonneg ENNReal.toReal_nonneg (equi_energy_nonneg M 0 k q _ hQ ω)]
    congr 1
    rw [Matrix.trace_smul, Matrix.trace, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [vecDot, matVecMul, Pi.single_apply]
  | some ξ =>
    simp only [viscousMeasure, quadMass, slopeViscousMeasure_cube M ω _ hQ]
    congr 1
    simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The finitely many cubes whose masses decide the implication for one parent. -/
private theorem exists_cubes (c : Vec d) (m : ℕ) : ∃ S : Finset (Vec d × ℤ),
    ((c, -(m : ℤ)) ∈ S ∧ (c, 4 - (m : ℤ)) ∈ S) ∧ (∀ p ∈ S, cube p.1 p.2 ⊆ cube c (4 - (m : ℤ))) ∧
    ∀ r : ℝ, ∀ 𝒬 ∈ families c m r, ∀ z ∈ 𝒬, (latticePt (childScale m) z, childScale m) ∈ S ∧
      (latticePt (childScale m) z, childScale m + 4) ∈ S := by
  classical
  obtain ⟨𝒵, h𝒵⟩ := exists_finset_cells c m
  have hmono {j k : ℤ} (h : j ≤ k) : cube c j ⊆ cube c k := by
    rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball ?_
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h
    linarith
  refine ⟨((insert (c, -(m : ℤ)) (insert (c, 4 - (m : ℤ))
    ((𝒵.image fun z ↦ (latticePt (childScale m) z, childScale m)) ∪
      𝒵.image fun z ↦ (latticePt (childScale m) z, childScale m + 4)))).filter
        fun p ↦ cube p.1 p.2 ⊆ cube c (4 - (m : ℤ))), ⟨?_, ?_⟩, fun p hp ↦ (Finset.mem_filter.1 hp).2,
          fun r 𝒬 h𝒬 z hz ↦ ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hmono (by omega)⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), le_rfl⟩
  · obtain ⟨h1, h2⟩ := h𝒬.2.2 z hz
    have h3 := hmono (show 3 - (m : ℤ) ≤ 4 - (m : ℤ) by omega)
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h𝒵 z h1)))), h1.trans h3⟩,
      Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h𝒵 z h1)))),
        (subset_closure.trans h2).trans h3⟩⟩

open Classical in
/-- The matrix of the cube `x + □_k` in an array over the cubes of `S`. -/
private noncomputable def entry (S : Finset (Vec d × ℤ)) (a : S → Mat d) (x : Vec d) (k : ℤ) : Mat d :=
  if h : (x, k) ∈ S then a ⟨(x, k), h⟩ else 0

private theorem continuous_entry (S : Finset (Vec d × ℤ)) (x : Vec d) (k : ℤ) :
    Continuous fun a ↦ entry S a x k := by
  unfold entry
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private theorem entry_eq {S : Finset (Vec d × ℤ)} (f : Vec d × ℤ → Mat d) {x : Vec d} {k : ℤ}
    (h : (x, k) ∈ S) : entry S (fun p ↦ f p) x k = f (x, k) := dite_eq_left h

/-- Having many children is a condition on the array of the matrices of the masses. -/
private theorem hasChildren_iff_entry {S : Finset (Vec d × ℤ)} {f : Vec d × ℤ → Mat d}
    {e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}} {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ}
    (hc : (c, -(m : ℤ)) ∈ S) (hS : ∀ r : ℝ, ∀ 𝒬 ∈ families c m r, ∀ z ∈ 𝒬,
      (latticePt (childScale m) z, childScale m) ∈ S ∧ (latticePt (childScale m) z, childScale m + 4) ∈ S)
    (hμ : ∀ p ∈ S, μ (cube p.1 p.2) = quadMass e (f p)) (h0 : μ (cube c (-(m : ℤ))) ≠ 0) {r t δ κ : ℝ} :
    HasChildren μ c m r t δ κ ↔ ∃ 𝒬 ∈ families c m r,
      MassBounds c m t δ κ 𝒬 fun x k ↦ quadMass e (entry S (fun p ↦ f p) x k) := by
  rw [hasChildren_iff h0 (by rw [hμ _ hc]; exact quadMass_ne_top _ _)]
  refine exists_congr fun 𝒬 ↦ and_congr_right fun h𝒬 ↦ forall₂_congr fun z hz ↦ ?_
  obtain ⟨h1, h2⟩ := hS r 𝒬 h𝒬 z hz
  simp only [entry_eq f hc, entry_eq f h1, entry_eq f h2, ← hμ _ hc, ← hμ _ h1, ← hμ _ h2]

/-- **The failure of the implication for one parent is an event.** -/
theorem measurableSet_not_children {Ω : Type*} [MeasurableSpace Ω] {μ : Ω → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) (c : Vec d) (m : ℕ) (H r t δ κ : ℝ) :
    MeasurableSet {ω | ¬ ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      Eligible H (energyCellMass e (μ ω)) c m → HasChildren (energyCellMass e (μ ω)) c m r t δ κ} := by
  obtain ⟨S, ⟨hS1, hS2⟩, -, hS⟩ := exists_cubes c m
  have hX : Measurable fun ω ↦ fun p : S ↦ μ ω (cube p.1.1 p.1.2) :=
    measurable_pi_iff.2 fun p ↦ hμ _ (measurableSet_cube _ _)
  convert hX (measurableSet_failure (continuous_entry S) c m ((3 : ℝ) ^ (-(H * m))) (doublingConst d) r t δ κ) using 1
  ext ω
  simp only [Set.mem_ofPred_eq, not_forall, Set.mem_preimage]
  refine exists_congr fun e ↦ ?_
  have hf {x : Vec d} {k : ℤ} := entry_eq (S := S) (fun p ↦ μ ω (cube p.1 p.2)) (x := x) (k := k)
  rw [exists_prop, hf hS1, hf hS2, Eligible, energyCellMass_eq_quadMass, energyCellMass_eq_quadMass]
  refine and_congr_right fun h ↦ not_congr (hasChildren_iff_entry hS1 hS
    (fun p _ ↦ energyCellMass_eq_quadMass e _ _) ?_)
  rw [energyCellMass_eq_quadMass]
  exact ((ENNReal.ofReal_pos.2 (by positivity)).trans_le h.1).ne'

/-- Along some viscosities decreasing to zero, the matrices of finitely many cubes converge almost surely. -/
private theorem exists_seq_tendsto [NeZero d] {M : ABKModel d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) (S : Finset (Vec d × ℤ)) (hS : ∀ p ∈ S, cube p.1 p.2 ⊆ cube 0 0)
    (hlim : ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ closure (cube 0 0) → Tendsto
      (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm
        ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • (Matrix.of fun a b ↦
          ∫ x in Metric.ball c r, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
            μ ω (Metric.ball c r)) ^ (1 : ℝ)) ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ p ∈ S, Tendsto (fun k ↦ (volume (cube p.1 p.2)).toReal • energyTensor
        { M with nu := (ν k).1, nu_pos := (ν k).2 } 0 (cube p.1 p.2) ω) atTop (𝓝 (μ ω (cube p.1 p.2))) := by
  let Mk (ν : {v : ℝ // 0 < v}) : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  let D (ν : {v : ℝ // 0 < v}) (p : S) (ω : ℤ → ShellField d) : Mat d :=
    (volume (cube p.1.1 p.1.2)).toReal • energyTensor (Mk ν) 0 (cube p.1.1 p.1.2) ω - μ ω (cube p.1.1 p.1.2)
  have hE (ν : {v : ℝ // 0 < v}) (p : S) (ω : ℤ → ShellField d) :
      (ν.1 / sigmaBar (Mk ν) 0) • (Matrix.of fun a b ↦
        ∫ x in cube p.1.1 p.1.2, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
          μ ω (cube p.1.1 p.1.2) = D ν p ω := by
    have hV : (volume (cube p.1.1 p.1.2)).toReal ≠ 0 := by
      rw [TwoLevel.chain_volume_cube]
      positivity
    ext a b
    simp only [D, Mk, energyTensor, volumeAverageMat, volumeAverage, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    field_simp
  have hD (ν : {v : ℝ // 0 < v}) (p : S) : Measurable (D ν p) := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    have h₁ := gncells_measurable_energyTensor (Mk ν) 0 p.1.2 p.1.1 (hS _ p.2) a b
    have h₂ := measurable_pi_iff.1 (measurable_pi_iff.1 (hμ.2.1 _ (measurableSet_cube p.1.1 p.1.2)) a) b
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (h₁.const_mul _).sub h₂
  have hL (p : S) : Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (D ν p ω)) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h := hlim p.1.1 ((3 : ℝ) ^ p.1.2 / 2) (by positivity)
      (by rw [← zcomp_cube_eq_ball]; exact (hS _ p.2).trans subset_closure)
    rw [← zcomp_cube_eq_ball] at h
    exact h.congr fun ν ↦ lintegral_congr fun ω ↦ by rw [Real.rpow_one, ← hE ν p ω]
  let νs (k : ℕ) : {v : ℝ // 0 < v} := ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hseq : Tendsto νs atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (νs k).2⟩)
  obtain ⟨ns, hns, hae⟩ := quenched_seq_ae (P := M.P.toMeasure) (Finset.univ : Finset S)
    (e := fun k p ω ↦ matrixOperatorNorm (D (νs k) p ω)) (fun _ _ _ ↦ matrixOperatorNorm_nonneg _)
    (fun k p ↦ ShellField.continuous_matrixOperatorNorm.measurable.comp (hD (νs k) p))
    (fun p _ ↦ (hL p).comp hseq)
  exact ⟨fun k ↦ νs (ns k), hseq.comp hns.tendsto_atTop, hae.mono fun ω hω p hp ↦
    quenched_tendsto_of_opNorm (hω ⟨p, hp⟩ (Finset.mem_univ _))⟩

/-- **Step 7.** If at all small viscosities the relaxed statement fails with probability at most `q`, then the
implication for the energy measure at zero viscosity fails with probability at most `q`. -/
theorem measure_not_children_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (H s t η δ : ℝ) (c : Vec d) (m : ℕ) (q : ℝ≥0∞), cube c (4 - (m : ℤ)) ⊆ cube 0 0 →
      (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        M.P.toMeasure {ω | ¬ RelaxedStatement { M with nu := ν.1, nu_pos := ν.2 } H s t η δ c m ω} ≤ q) →
      M.P.toMeasure {ω | ¬ ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        Eligible H (energyCellMass e (μ ω)) c m →
          HasChildren (energyCellMass e (μ ω)) c m (s - η / 2) t δ (1 / 2 * doublingConst d)} ≤ q := by
  obtain ⟨_, γ₀, -, hγ₀, HP⟩ := isEnergyMeasure_properties d hd cstar hc
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot μ hμ H s t η δ c m q hcD hq ↦ ?_⟩
  have hK : 0 < doublingConst d := by unfold doublingConst; positivity
  obtain ⟨S, ⟨hS1, hS2⟩, hSc, hS⟩ := exists_cubes c m
  obtain ⟨ν, hν, hae⟩ := exists_seq_tendsto hμ S (fun p hp ↦ (hSc p hp).trans hcD)
    fun c r hr hcr ↦ ((HP γ hγ hle M hM hrot μ hμ).2.1 c r hr hcr).1 1 one_pos
  let Mk (k : ℕ) : ABKModel d := { M with nu := (ν k).1, nu_pos := (ν k).2 }
  let f (k : ℕ) (ω : ℤ → ShellField d) (p : Vec d × ℤ) : Mat d :=
    (volume (cube p.1 p.2)).toReal • energyTensor (Mk k) 0 (cube p.1 p.2) ω
  refine (measure_mono ?_).trans (quenched_closed_limit M.P.toMeasure
    (isClosed_relaxed (continuous_entry S) c m (1 / 2 * (3 : ℝ) ^ (-(H * m))) (2 * doublingConst d) (s - η / 2) t δ
      (1 / 2 * doublingConst d)) (X := fun k ω ↦ fun p : S ↦ f k ω p) (X' := fun ω ↦ fun p : S ↦ μ ω (cube p.1.1 p.1.2))
        ?_ ((hν.eventually hq).mono fun k hk ↦ (measure_mono ?_).trans hk))
  · refine fun ω hω hF ↦ hω fun e he ↦ ?_
    have h0 : (0 : ℝ) < 3 ^ (-(H * m)) := by positivity
    have hf {x : Vec d} {k : ℤ} := entry_eq (S := S) (fun p ↦ μ ω (cube p.1 p.2)) (x := x) (k := k)
    have hI := (ENNReal.ofReal_pos.2 h0).trans_le he.1
    refine (hasChildren_iff_entry hS1 hS (fun p _ ↦ energyCellMass_eq_quadMass e _ _) hI.ne').2 (hF e ?_ ?_)
    · rw [hf hS1, ← energyCellMass_eq_quadMass]
      exact ((ENNReal.ofReal_lt_ofReal_iff h0).2 (by linarith)).trans_le he.1
    · rw [hf hS1, hf hS2, ← energyCellMass_eq_quadMass, ← energyCellMass_eq_quadMass]
      refine he.2.trans_lt (ENNReal.mul_lt_mul_left hI.ne' ?_ ?_)
      · rw [energyCellMass_eq_quadMass]
        exact quadMass_ne_top _ _
      · exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  · filter_upwards [hae] with ω hω
    exact tendsto_pi_nhds.2 fun p ↦ hω p p.2
  · refine fun ω hω hR ↦ hω fun e h1 h2 ↦ ?_
    have hv (p : Vec d × ℤ) (hp : p ∈ S) := viscousMeasure_cube (Mk k) ω e ((hSc p hp).trans hcD)
    have hf {x : Vec d} {j : ℤ} := entry_eq (S := S) (f k ω) (x := x) (k := j)
    rw [hf hS1] at h1 h2
    rw [hf hS2] at h2
    refine (hasChildren_iff_entry hS1 hS hv ?_).1 (hR e ⟨?_, ?_⟩)
    · rw [hv _ hS1]
      exact ((ENNReal.ofReal_pos.2 (by positivity)).trans h1).ne'
    · rw [hv _ hS1]
      exact h1.le
    · rw [hv _ hS1, hv _ hS2]
      exact h2.le

end ScalarMultifractal.Levels.OneParent
