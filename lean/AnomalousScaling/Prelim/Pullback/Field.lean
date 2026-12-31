module

public import AnomalousScaling.Model.Core.Solution
public import AnomalousScaling.Prelim.Measurability.Cutoff
public import AnomalousScaling.Model.Core.Range
public import AnomalousScaling.Prelim.Defs.Rotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Quantities computed from the restriction of the field

AZ Lemma `l.pre.pullback`(c) (`sections/05-preliminaries.tex:47,57`) and the measurability
convention (`05:29`). The restriction of `a_l` to a set `S` is measurable for every `σ`-algebra
which makes the shells `j_k(x)`, `k ≤ l`, `x ∈ S`, and the exceptional set measurable, in
particular for `𝓕_{≤l}(S)`. A quantity which depends continuously, in the uniform topology on
`closure U`, on fields with symmetric part `ν I` is then measurable along every measurable family
of such fields.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology

namespace AnomalousScaling

variable {d : ℕ}

/-! ### The cutoff field -/

/-- The symmetric part of `a_m` is `ν I`. -/
theorem coeffField_add_swap (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) (i j : Fin d) :
    coeffField ν m ω x i j + coeffField ν m ω x j i = 2 * ν * (1 : Mat d) i j := by
  classical
  have h1 : (1 : Mat d) j i = (1 : Mat d) i j := by
    rw [← Matrix.transpose_apply (1 : Mat d), Matrix.transpose_one]
  unfold coeffField
  split_ifs with h
  · have hk : Cutoff.cutoff m ⟨ω, h⟩ x j i = -Cutoff.cutoff m ⟨ω, h⟩ x i j :=
      congrFun (congrFun (Cutoff.cutoff_skew m ⟨ω, h⟩ x) i) j
    simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      h1, hk]
    ring
  · simp only [RegCoeffField.constRegCoeffField_apply, Matrix.smul_apply, smul_eq_mul, h1]
    ring

/-- Off the exceptional set the series of shells converges at every point. -/
theorem summable_shell_entry {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω) (m : ℤ)
    (x : Vec d) (i j : Fin d) : Summable fun r : ℕ ↦ ω (m - r) x i j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (show (1 : ℝ) < 3 by norm_num)
  have hx : x ∈ openCubeSet (originCube d n) := mem_openCubeSet_originCube_iff.2 fun a ↦ by
    have h1 := norm_le_pi_norm x a
    rw [Real.norm_eq_abs] at h1
    have h2 : |x a| < (1 / 2 : ℝ) * (3 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]
      linarith only [h1, hn]
    rw [neg_mul]
    exact abs_lt.1 h2
  refine (Cutoff.lowerTailGood_summable h n m).of_norm_bounded fun r ↦ ?_
  rw [Real.norm_eq_abs]
  exact Cutoff.abs_entry_le_localCubeControl n _ hx i j

/-- `a_m(x)` is measurable for every `σ`-algebra which makes the exceptional set and the shells
`j_k(x)`, `k ≤ m`, measurable. -/
theorem measurable_coeffField_entry_of {mΩ : MeasurableSpace (ℤ → ShellField d)} (ν : ℝ) (m : ℤ)
    (x : Vec d) (hgood : MeasurableSet {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω})
    (hshell : ∀ k ≤ m, ∀ i j : Fin d, Measurable fun ω : ℤ → ShellField d ↦ ω k x i j)
    (i j : Fin d) : Measurable fun ω : ℤ → ShellField d ↦ coeffField ν m ω x i j := by
  classical
  set c : ℝ := ν * (1 : Mat d) i j with hc
  set s : ℕ → (ℤ → ShellField d) → ℝ := fun q ω ↦
    if Cutoff.LowerTailGood ω then c + ∑ r ∈ Finset.range q, ω (m - r) x i j else c with hs
  refine measurable_of_tendsto_metrizable (f := s) (fun q ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  · exact Measurable.ite hgood (measurable_const.add
      (Finset.measurable_sum _ fun r _ ↦ hshell _ (by lia) i j)) measurable_const
  by_cases h : Cutoff.LowerTailGood ω
  · have hval : coeffField ν m ω x i j = c + ∑' r : ℕ, ω (m - r) x i j := by
      rw [coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hval]
    simp only [hs, ite_eq_left h]
    exact tendsto_const_nhds.add (summable_shell_entry h m x i j).hasSum.tendsto_sum_nat
  · have hval : coeffField ν m ω x i j = c := by
      rw [coeffField, dite_eq_right h, RegCoeffField.constRegCoeffField_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [hval]
    simp only [hs, ite_eq_right h]
    exact tendsto_const_nhds

/-- **`l.pre.pullback`(c)**: `a_l(x)`, `x ∈ S`, is `𝓕_{≤l}(S)`-measurable. -/
theorem measurable_coeffField_entry_sigmaLE (M : ABKModel d) (ν : ℝ) (l : ℤ)
    {S : Set (Vec d)} {x : Vec d} (hx : x ∈ S) (i j : Fin d) :
    Measurable[sigmaLE M l S] fun ω : ℤ → ShellField d ↦ coeffField ν l ω x i j := by
  refine measurable_coeffField_entry_of ν l x ?_ (fun k hk a b ↦ ?_) i j
  · refine MeasurableSet.of_compl (le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
      (MeasurableSpace.measurableSet_generateFrom ?_))
    exact ae_iff.1 (Cutoff.ae_lowerTailGood M)
  · have h : Measurable[sigmaLE M l S] fun ω : ℤ → ShellField d ↦ ω k x :=
      Measurable.of_comap_le (le_trans (le_trans (le_trans
        (le_iSup₂ (f := fun x (_ : x ∈ S) ↦ MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) x hx)
        (le_iSup₂ (f := fun k (_ : k ≤ l) ↦ ⨆ x ∈ S, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) k hk)) le_rfl) le_sup_left)
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

/-- **`l.pre.pullback`(c)**: the restriction of `a_l` to `closure U` is
`𝓕_{≤l}(closure U)`-measurable, as a continuous map. -/
theorem measurable_coeffField_restrict_sigmaLE (M : ABKModel d) (ν : ℝ) (l : ℤ)
    (U : Set (Vec d)) :
    Measurable[sigmaLE M l (closure U)] fun ω : ℤ → ShellField d ↦
      (⟨fun x : closure U ↦ fun i j ↦ coeffField ν l ω x.1 i j,
        continuous_pi fun i ↦ continuous_pi fun j ↦
          ((continuous_coeffField ν l ω).matrix_elem i j).comp continuous_subtype_val⟩ :
        C(closure U, Fin d → Fin d → ℝ)) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l (closure U)
  have : LocallyCompactSpace (closure U) := isClosed_closure.locallyCompactSpace
  exact ContinuousMap.measurable_iff_eval.2 fun x ↦ Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ measurable_coeffField_entry_sigmaLE M ν l x.2 i j

/-! ### Fields with symmetric part `ν I` on a compact set -/

/-- Continuous fields on `K` with symmetric part `ν I`, with the uniform topology. -/
abbrev SkewField (ν : ℝ) (K : Set (Vec d)) :=
  {b : C(K, Fin d → Fin d → ℝ) // ∀ x i j, b x i j + b x j i = 2 * ν * (1 : Mat d) i j}

open scoped Classical in
/-- The field on `ℝ^d` equal to `b` on `K` and to `ν I` outside. -/
@[expose] noncomputable def skewExt {ν : ℝ} {K : Set (Vec d)} (b : SkewField ν K) :
    CoeffField d :=
  fun x ↦ if h : x ∈ K then Matrix.of (b.1 ⟨x, h⟩) else ν • (1 : Mat d)

theorem skewExt_add_swap {ν : ℝ} {K : Set (Vec d)} (b : SkewField ν K) (x : Vec d)
    (i j : Fin d) : skewExt b x i j + skewExt b x j i = 2 * ν * (1 : Mat d) i j := by
  by_cases h : x ∈ K
  · simp only [skewExt, dite_eq_left h]
    exact b.2 _ i j
  · have h1 : (1 : Mat d) j i = (1 : Mat d) i j := by
      rw [← Matrix.transpose_apply (1 : Mat d), Matrix.transpose_one]
    simp only [skewExt, dite_eq_right h, Matrix.smul_apply, smul_eq_mul, h1]
    ring

/-- Symmetric part `ν I` means `ζ · a ζ = ν |ζ|²`. -/
theorem vecDot_matVecMul_of_add_swap {ν : ℝ} {A : Mat d}
    (hA : ∀ i j, A i j + A j i = 2 * ν * (1 : Mat d) i j) (ζ : Vec d) :
    vecDot ζ (matVecMul A ζ) = ν * vecNormSq ζ := by
  have hs : vecDot ζ (matVecMul A ζ) = ∑ i, ∑ j, ζ i * A i j * ζ j := by
    simp only [vecDot, matVecMul, Finset.mul_sum, mul_assoc]
  have ht : vecDot ζ (matVecMul A ζ) = ∑ i, ∑ j, ζ i * A j i * ζ j := by
    rw [hs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : vecDot ζ (matVecMul A ζ) + vecDot ζ (matVecMul A ζ) =
      2 * (ν * vecNormSq ζ) := by
    conv_lhs => arg 1; rw [hs]
    conv_lhs => arg 2; rw [ht]
    have h : ∀ i, (∑ j, ζ i * A i j * ζ j) + ∑ j, ζ i * A j i * ζ j = 2 * (ν * (ζ i * ζ i)) := by
      intro i
      have hterm : ∀ j, ζ i * A i j * ζ j + ζ i * A j i * ζ j =
          if i = j then 2 * (ν * (ζ i * ζ i)) else 0 := fun j ↦ by
        rw [show ζ i * A i j * ζ j + ζ i * A j i * ζ j = (A i j + A j i) * (ζ i * ζ j) by ring,
          hA, Matrix.one_apply]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [← Finset.sum_add_distrib]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib]
    simp only [h, vecNormSq, vecDot, Finset.mul_sum]
  linarith only [h2]

/-- A field of `SkewField ν K` is uniformly elliptic on every bounded set. -/
theorem isUniformlyElliptic_skewExt {ν : ℝ} (hν : 0 < ν) {K : Set (Vec d)} [CompactSpace K]
    (hK : MeasurableSet K) (b : SkewField ν K) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (skewExt b) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  refine ⟨fun i j ↦ ?_, ν, hν, ae_of_all _ fun x ζ ↦
    (vecDot_matVecMul_of_add_swap (skewExt_add_swap b x) ζ).ge⟩
  have hm : Measurable fun x ↦ skewExt b x i j := by
    classical
    have h : Measurable fun x : Vec d ↦
        (if h : x ∈ K then b.1 ⟨x, h⟩ i j else (ν • (1 : Mat d)) i j) :=
      Measurable.dite (s := K) (f := fun x : K ↦ b.1 x i j)
        (g := fun _ ↦ (ν • (1 : Mat d)) i j)
        ((continuous_apply j).comp ((continuous_apply i).comp b.1.continuous)).measurable
        measurable_const hK
    have heq : (fun x ↦ skewExt b x i j) = fun x ↦
        if h : x ∈ K then b.1 ⟨x, h⟩ i j else (ν • (1 : Mat d)) i j := by
      funext x
      by_cases hx : x ∈ K
      · simp only [skewExt, dite_eq_left hx, Matrix.of_apply]
      · simp only [skewExt, dite_eq_right hx]
    exact heq ▸ h
  refine MemLp.of_bound hm.aestronglyMeasurable (‖b.1‖ + |(ν • (1 : Mat d)) i j|)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ K
  · simp only [skewExt, dite_eq_left hx, Matrix.of_apply]
    refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
    exact ((norm_le_pi_norm (b.1 ⟨x, hx⟩ i) j).trans
      (norm_le_pi_norm (b.1 ⟨x, hx⟩) i)).trans (b.1.norm_coe_le_norm _)
  · simp only [skewExt, dite_eq_right hx, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Two fields of `SkewField ν K` differ entrywise by at most their uniform distance. -/
theorem abs_skewExt_sub_le {ν : ℝ} {K : Set (Vec d)} [CompactSpace K] (b c : SkewField ν K)
    (x : Vec d) (i j : Fin d) : |skewExt b x i j - skewExt c x i j| ≤ dist b c := by
  by_cases hx : x ∈ K
  · simp only [skewExt, dite_eq_left hx, Matrix.of_apply]
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (b.1 ⟨x, hx⟩ i) (c.1 ⟨x, hx⟩ i) j).trans
      ((dist_le_pi_dist (b.1 ⟨x, hx⟩) (c.1 ⟨x, hx⟩) i).trans (ContinuousMap.dist_apply_le_dist _))
  · simp only [skewExt, dite_eq_right hx, sub_self, abs_zero, dist_nonneg]

/-- **Measurability convention.** Let `Φ` depend only on the field on `U` and be continuous, in the
uniform topology of `closure U`, on fields with symmetric part `ν I`. Then `Φ (A ω)` is measurable
in `ω` for every family `A` of continuous fields with symmetric part `ν I` whose values at the
points of `closure U` are measurable. -/
theorem stronglyMeasurable_of_continuous_skew {Ω β : Type*} [MeasurableSpace Ω]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] {ν : ℝ} {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {A : Ω → CoeffField d}
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j)
    (Φ : CoeffField d → β) (hlocal : ∀ a b, Set.EqOn a b U → Φ a = Φ b)
    (hΦ : [CompactSpace (closure U)] →
      Continuous fun b : SkewField ν (closure U) ↦ Φ (skewExt b)) :
    StronglyMeasurable fun ω ↦ Φ (A ω) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hU.isCompact_closure
  let r : Ω → SkewField ν (closure U) := fun ω ↦
    ⟨⟨fun x i j ↦ A ω x.1 i j, continuous_pi fun i ↦ continuous_pi fun j ↦
      (hAc ω i j).comp continuous_subtype_val⟩, fun x i j ↦ hAs ω x.1 i j⟩
  have hr : Measurable r := Measurable.subtype_mk
    (ContinuousMap.measurable_iff_eval.2 fun x ↦ Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ hAm x.1 x.2 i j)
  have h : (fun ω ↦ Φ (A ω)) = (fun b ↦ Φ (skewExt b)) ∘ r := by
    funext ω
    refine hlocal _ _ fun x hx ↦ ?_
    ext i j
    simp only [skewExt, dite_eq_left (subset_closure hx : x ∈ closure U), Matrix.of_apply]
    rfl
  rw [h]
  exact hΦ.stronglyMeasurable.comp_measurable hr

end AnomalousScaling
