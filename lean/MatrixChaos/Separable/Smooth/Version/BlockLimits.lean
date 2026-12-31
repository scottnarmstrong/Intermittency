module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Separable.Smooth.Drivers.Increments
import MatrixChaos.Separable.Smooth.Moments.Bounds
import MatrixChaos.Separable.Smooth.Moments.DiffQuot
import MatrixChaos.Separable.Smooth.Moments.Difference

/-! # Coordinate jets of spatial Euler limits

At each successive coordinate derivative, the lower-left entry of the doubled
driver represents the derivative of the previously selected entry.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def jetSize (d : ℕ) : List (Fin d) → ℕ
  | [] => d
  | _ :: μ => jetSize d μ + jetSize d μ

private def jetRow {d : ℕ} (i : Fin d) : (μ : List (Fin d)) → Fin (jetSize d μ)
  | [] => i
  | _ :: μ => finSumFinEquiv (.inr (jetRow i μ))

private def jetCol {d : ℕ} (j : Fin d) : (μ : List (Fin d)) → Fin (jetSize d μ)
  | [] => j
  | _ :: μ => finSumFinEquiv (.inl (jetCol j μ))

private abbrev JetData (d n : ℕ) :=
  Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) (Fin d → ℕ) ×
    Matrix (Fin n) (Fin n) (Fin d) × Matrix (Fin n) (Fin n) (Fin d)

private noncomputable def jetData {d : ℕ} (β : ℝ) :
    (μ : List (Fin d)) → JetData d (jetSize d μ)
  | [] => (of fun _ _ => β, 0, of fun a _ => a, of fun _ b => b)
  | e :: μ =>
    let (c, a, k, l) := jetData β μ
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks c 0 c c),
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks a a (of fun i j => a i j + Pi.single e 1) a),
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks k k k k),
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks l l l l))

private abbrev constPoints {d n : ℕ} (x : Space d) : Matrix (Fin n) (Fin n) (Space d) :=
  of fun _ _ => x

private theorem reindex_constPoints {d n : ℕ} (x : Space d) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (constPoints (n := n) x) (constPoints (n := n) x)
        (constPoints (n := n) x) (constPoints (n := n) x)) = constPoints x := by
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

private theorem entry_rpow_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {q C : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun ω => frobNorm (A ω) ^ q) P)
    (hC : (∫ ω, frobNorm (A ω) ^ q ∂P) ≤ C) (i j : Fin n)
    (hm : AEMeasurable (fun ω => A ω i j) P) :
    Integrable (fun ω => |A ω i j| ^ q) P ∧ (∫ ω, |A ω i j| ^ q ∂P) ≤ C := by
  have hb (ω : Ω) : |A ω i j| ^ q ≤ frobNorm (A ω) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_frobNorm _ _ _) hq
  have hm' : AEMeasurable (fun ω => |A ω i j| ^ q) P := by
    fun_prop
  have hp := hi.mono' hm'.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hb ω)
  exact ⟨hp, (integral_mono hp hi hb).trans hC⟩

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The entries selected from the successive block limits have uniform moments, spatial
increment estimates, and the coordinate difference-quotient estimate. -/
theorem exists_sepChaos_blockJets (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) :
    ∃ Y : List (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → Fin d → Fin d → ℝ,
      (∀ μ t x i j, MemLp (fun ω => Y μ t x ω i j) 2 P) ∧
      (∀ t x i j, (fun ω => Y [] t x ω i j) =ᵐ[P] fun ω => sepChaos hX β t x ω i j) ∧
      (∀ μ (q : ℝ), 2 ≤ q → ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x i j,
        Integrable (fun ω => |Y μ t x ω i j| ^ q) P ∧
        (∫ ω, |Y μ t x ω i j| ^ q ∂P) ≤ C) ∧
      (∀ μ (q : ℝ), 2 ≤ q → ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x v i j,
        Integrable (fun ω => |Y μ t (x + v) ω i j - Y μ t x ω i j| ^ q) P ∧
        (∫ ω, |Y μ t (x + v) ω i j - Y μ t x ω i j| ^ q ∂P) ≤ C * ‖v‖ ^ q) ∧
      (∀ μ e (T : ℝ≥0), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x (h : ℝ), h ≠ 0 → |h| ≤ 1 → ∀ i j,
        Integrable (fun ω => (h⁻¹ * (Y μ t (x + h • EuclideanSpace.single e 1) ω i j -
          Y μ t x ω i j) - Y (e :: μ) t x ω i j) ^ 2) P ∧
        (∫ ω, (h⁻¹ * (Y μ t (x + h • EuclideanSpace.single e 1) ω i j -
          Y μ t x ω i j) - Y (e :: μ) t x ω i j) ^ 2 ∂P) ≤ C * |h| ^ 2) := by
  classical
  obtain ⟨Xd, hzero, hm, hc, hg, hcov, hder⟩ := exists_derivFields hk₀ hX
  have hcen := integral_derivFields_eq_zero hX hzero hg hder
  let c (μ : List (Fin d)) := (jetData β μ).1
  let a (μ : List (Fin d)) := (jetData β μ).2.1
  let k (μ : List (Fin d)) := (jetData β μ).2.2.1
  let l (μ : List (Fin d)) := (jetData β μ).2.2.2
  let B (μ : List (Fin d)) (x : Space d) := derivDriver Xd (c μ) (a μ) (k μ) (l μ) (constPoints x)
  have hlim (μ : List (Fin d)) (t : ℝ≥0) (x : Space d) :
      ∃ L, TendstoInL2 P (fun m : ℕ => eulerProd (B μ x) (uniformPartition t (2 ^ m))) atTop L := by
    obtain ⟨_, hB⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov (c μ) (a μ) (k μ) (l μ) t
    simpa only [eulerProduct_eq_eulerProd, one_smul] using (hB (constPoints x)).exists_limit_dyadic
  choose L hL using hlim
  let Y μ t x ω i j := L μ t x ω (jetRow i μ) (jetCol j μ)
  have hmem (μ t x i j) : MemLp (fun ω => Y μ t x ω i j) 2 P := (hL μ t x).1 _ _
  refine ⟨Y, hmem, ?_, ?_, ?_, ?_⟩
  · intro t x i j
    have hbase : B [] x = fun t ω => β • X t ω x := by
      funext t ω
      ext r s
      change β * Xd 0 t ω x r s = β * X t ω x r s
      rw [hzero]
    have hE := (sepChaos_spec hX β t x).1
    simp_rw [eulerProduct_eq_eulerProd, ← hbase] at hE
    exact ((hL [] t x).ae_eq hE).mono fun ω h => congrFun (congrFun h i) j
  · intro μ q hq T
    obtain ⟨C, hC, hbound⟩ := integral_frobNorm_rpow_blockLimit_le hk₀ hm hc hg hcen hcov
      (c μ) (a μ) (k μ) (l μ) hq T
    refine ⟨C, hC, fun t ht x i j => ?_⟩
    obtain ⟨hi, hb⟩ := hbound t ht (constPoints x) _ (hL μ t x)
    exact entry_rpow_bound (by linarith) hi hb _ _ (hmem μ t x i j).aemeasurable
  · intro μ q hq T
    obtain ⟨C, hC, hbound⟩ := integral_frobNorm_rpow_blockLimit_sub_le hk₀ hm hc hg hcen hcov hder
      (c μ) (a μ) (k μ) (l μ) hq T
    refine ⟨C, hC, fun t ht x v i j => ?_⟩
    obtain ⟨hi, hb⟩ := hbound t ht (constPoints x) v _ _ (hL μ t x) (hL μ t (x + v))
    exact entry_rpow_bound (by linarith) hi hb _ _
      ((hmem μ t (x + v) i j).sub (hmem μ t x i j)).aemeasurable
  · intro μ e T
    obtain ⟨C, hC, hbound⟩ := integral_frobNorm_rpow_blockLimit_diffQuot_sub_le
      hk₀ hm hc hg hcen hcov hder (c μ) (a μ) (k μ) (l μ) e (q := 2) le_rfl T
    refine ⟨C, hC, fun t ht x h hh hh₁ i j => ?_⟩
    have hB : blockDriver (B μ x)
        (derivDriver Xd (c μ) (of fun i j => a μ i j + Pi.single e 1) (k μ) (l μ)
          (constPoints x)) = B (e :: μ) x := by
      simp only [B, blockDriver_derivDriver, reindex_constPoints]
      rfl
    dsimp only [B] at hB
    obtain ⟨hi, hb⟩ := hbound t ht (constPoints x) h hh hh₁ _ _ (L (e :: μ) t x) (hL μ t x)
      (hL μ t (x + h • EuclideanSpace.single e 1)) (by rw [hB]; exact hL (e :: μ) t x)
    have hentry := entry_rpow_bound (by norm_num : (0 : ℝ) ≤ 2) hi hb (jetRow i μ) (jetCol j μ)
      (((hmem μ t (x + h • EuclideanSpace.single e 1) i j).sub
        (hmem μ t x i j)).const_mul h⁻¹ |>.sub (hmem (e :: μ) t x i j)).aemeasurable
    simpa only [Y, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, jetRow, jetCol,
      Real.rpow_two, sq_abs] using hentry

end MatrixChaos.Smooth
