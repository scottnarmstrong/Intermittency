module

public import SpontaneousStochasticity.LocalBlock.MatrixAverage
public import SpontaneousStochasticity.LocalBlock.ColorCard
public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.LocalBlock.MatrixWeightedMoment
import SpontaneousStochasticity.LocalBlock.TriadicColors

/-! # Fourth moments of full matrix groups from their child colors -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.L2Operator

private theorem localBlock_matrixNorm_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Ω → Mat d) (hA : Measurable A)
    (h4 : ∀ i j, MemLp (fun ω => A ω i j) 4 μ) :
    MemLp (fun ω => matrixOperatorNorm (A ω)) 4 μ := by
  let f (p : Fin d × Fin d) (ω : Ω) := |A ω p.1 p.2|
  have h4f (p : Fin d × Fin d) : MemLp (f p) 4 μ := by
    simpa only [f, Real.norm_eq_abs] using (h4 p.1 p.2).norm
  have hsum : MemLp (fun ω => ∑ p, f p ω) 4 μ :=
    memLp_finsetSum Finset.univ (fun p _ => h4f p)
  have hnorm : Measurable (fun ω => matrixOperatorNorm (A ω)) := by
    simpa only [matrixOperatorNorm_eq_l2_opNorm] using hA.norm
  refine hsum.mono hnorm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun p _ => abs_nonneg (A ω p.1 p.2))]
  have hh := matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (A ω) 0
  simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add, Fintype.sum_prod_type, f] using hh

private theorem localBlock_matrixReferenceColor {d : ℕ} {γ cstar : ℝ} {ι : Type*}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (U : Finset ι) (i₀ : U) (m : ℤ) {R : ℝ} (hR : 0 < R) (z : ι → Vec d)
    (hsep : Pairwise fun a b : U =>
      ∀ ⦃x y⦄, x ∈ openCube (z a.1) R → y ∈ openCube (z b.1) R →
        Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y))
    (M : ShellSequence d → Mat d)
    (hM : @Measurable _ _ (Shell.lowerSigma m (openCube 0 R)) _ M)
    {K : ℝ} (h4 : ∀ i j, MemLp (fun ω => M ω i j) 4 P.toMeasure)
    (hMom : ∀ i j, lpNorm (fun ω => M ω i j) 4 P.toMeasure ≤ K) :
    let T (a : ι) := ShellField.translateSequence (z a)
    let B : Mat d := fun i j => ∫ ω, M ω i j ∂P.toMeasure
    let V (ω : ShellSequence d) := ((U.card : ℝ)⁻¹) • (∑ a ∈ U, M (T a ω))
    eLpNorm (fun ω => matrixOperatorNorm (V ω)) 4 P.toMeasure ≤ ENNReal.ofReal
      (matrixOperatorNorm B + (d : ℝ) ^ 2 * (3 * (U.card : ℝ) ^ (-(1 / 2) : ℝ) * K)) := by
  intro T B V
  have hMa : Measurable M := hM.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hT (a : ι) : MeasurePreserving (T a) P.toMeasure P.toMeasure :=
    Shell.measurePreserving_translate hP (z a)
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [V, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum U (fun a _ =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hMa.comp (hT a).measurable))))
  have hVr : MemLp (fun ω => matrixOperatorNorm (V ω)) 4 P.toMeasure := by
    apply localBlock_matrixNorm_memLp V hV
    intro i j
    have hh := memLp_finsetSum U (f := fun a ω => M (T a ω) i j)
      (fun a _ => (h4 i j).comp_measurePreserving (hT a))
    simpa only [V, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] using hh.const_mul ((U.card : ℝ)⁻¹)
  have hh := localBlock_matrixColorAverage_le hP i₀ m hR
    (fun a : U => z a.1) hsep M hM h4 hMom
  have he (ω : ShellSequence d) : (fun i j =>
      (∑ a : U, M ((T a.1) ω) i j) / (Fintype.card U : ℝ)) = V ω := by
    ext i j
    rw [Finset.sum_coe_sort U (fun a => M (T a ω) i j), Fintype.card_coe]
    simp only [V, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, div_eq_mul_inv, mul_comm]
  have hNorm : lpNorm (fun ω => matrixOperatorNorm (V ω)) 4 P.toMeasure ≤
      matrixOperatorNorm B + (d : ℝ) ^ 2 * (3 * (U.card : ℝ) ^ (-(1 / 2) : ℝ) * K) := by
    change lpNorm (fun ω => matrixOperatorNorm (fun i j =>
      (∑ a : U, M ((T a.1) ω) i j) / (Fintype.card U : ℝ))) 4 P.toMeasure ≤ _ at hh
    simp_rw [he] at hh
    simpa only [Fintype.card_coe, B] using hh
  rw [← ofReal_lpNorm hVr]
  exact ENNReal.ofReal_le_ofReal hNorm

/-- On each residue class, the fluctuations are bounded by the reciprocal
square root of its size. The complete reference parent then has the same
operator-norm bound, with exact class weights. -/
theorem localBlock_matrixGroupMoment {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m k : ℤ) (hk : dirichletCellMinScale d ≤ k)
    (N J : ℕ) (hNJ : 2 * (N : ℤ) + 1 = (3 ^ 4 : ℤ) * (J : ℤ))
    (M : ShellSequence d → Mat d)
    (hM : @Measurable _ _ (Shell.lowerSigma m (openCube 0 ((3 : ℝ) ^ (m + k + 2)))) _ M)
    (K : ℝ) (_hK : 0 ≤ K) (h4 : ∀ i j, MemLp (fun ω => M ω i j) 4 P.toMeasure)
    (hMom : ∀ i j, lpNorm (fun ω => M ω i j) 4 P.toMeasure ≤ K) :
    let S := localBlock_parentGrid d N
    let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m + k - 1) • fun i => (a i : ℝ)
    let T (a : Fin d → ℤ) := ShellField.translateSequence (z a)
    let B : Mat d := fun i j => ∫ ω, M ω i j ∂P.toMeasure
    let F (ω : ShellSequence d) := ((S.card : ℝ)⁻¹) • (∑ a ∈ S, M (T a ω))
    eLpNorm (fun ω => matrixOperatorNorm (F ω)) 4 P.toMeasure ≤
      ENNReal.ofReal (matrixOperatorNorm B + (d : ℝ) ^ 2 *
        (3 * ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) * K)) := by
  classical
  intro S z T B F
  let q : ℤ := 3 ^ 4
  let color (a : Fin d → ℤ) (i : Fin d) := a i % q
  let U (r : Fin d → ℤ) := S.filter fun a => color a = r
  let L := matrixOperatorNorm B + (d : ℝ) ^ 2 * (3 * ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) * K)
  have hMa : Measurable M := hM.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hT (a : Fin d → ℤ) : MeasurePreserving (T a) P.toMeasure P.toMeasure :=
    Shell.measurePreserving_translate hP (z a)
  have hMeas (a : Fin d → ℤ) : Measurable (M ∘ T a) := hMa.comp (hT a).measurable
  have hVbound (r : Fin d → ℤ) (hr : r ∈ S.image color) :
      eLpNorm (fun ω => matrixOperatorNorm ((((U r).card : ℝ)⁻¹) • (∑ a ∈ U r, M (T a ω)))) 4 P.toMeasure ≤
        ENNReal.ofReal L := by
    obtain ⟨a₀, ha₀, hr₀⟩ := Finset.mem_image.1 hr
    let i₀ : U r := ⟨a₀, Finset.mem_filter.2 ⟨ha₀, hr₀⟩⟩
    have hcard : (U r).card = J ^ d := by
      have hh : U r = S.filter (fun a => ∀ i, a i % q = r i) :=
        Finset.filter_congr (fun _ _ => ⟨fun h i => congrFun h i, funext⟩)
      rw [hh]
      apply localBlock_card_color (by positivity) hNJ
      intro i
      rw [← hr₀]
      exact Int.emod_emod _ _
    have hsep : Pairwise fun a b : U r =>
        ∀ ⦃x y⦄, x ∈ openCube (z a.1) ((3 : ℝ) ^ (m + k + 2)) →
          y ∈ openCube (z b.1) ((3 : ℝ) ^ (m + k + 2)) →
          Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y) := by
      intro a b hab x y hx hy
      exact localBlock_childColors_separated hd m k hk
        (fun h => hab (Subtype.ext h))
        (fun i => congrFun ((Finset.mem_filter.1 a.2).2.trans (Finset.mem_filter.1 b.2).2.symm) i)
        x hx y hy
    have hh := localBlock_matrixReferenceColor hP (U r) i₀ m (by positivity) z hsep M hM h4 hMom
    simpa only [hcard, L, B] using hh
  have hFM : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [F, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum S (fun a _ =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hMeas a))))
  have hS : 0 < S.card := by
    dsimp only [S]
    rw [localBlock_card_parentGrid]
    positivity
  have hFM' : Measurable (fun ω => ‖F ω‖) := hFM.norm
  simp only [matrixOperatorNorm_eq_l2_opNorm] at hVbound ⊢
  exact localBlock_matrixWeightedMoment P.toMeasure S hS color (fun a ω => M (T a ω))
    (ENNReal.ofReal L) hFM'.aestronglyMeasurable hVbound

end SpontaneousStochasticity.LocalBlock
