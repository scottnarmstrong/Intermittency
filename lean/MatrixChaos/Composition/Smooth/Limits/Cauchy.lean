module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Cauchy estimates for the derivative of a family of random fields

Generalizing `Composition/Jacobian/Cauchy.lean`: let `F i`, `i : ι`, be random fields `Ω → E → G`
that are uniformly `L^p`-Cauchy over the admissible indices `Q i` of small size `μ i`, uniformly in
the point, and whose Taylor remainders at order one are bounded by `C ‖v‖²` in `L^p`. Then the
derivatives `fderiv (F i ω)` are uniformly `L^p`-Cauchy in the same sense (a finite difference
along each basis direction, with an optimized step).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A random linear map is controlled in `L^p` by its values on the standard basis. -/
theorem exists_eLpNorm_clm_le :
    ∃ K > (0 : ℝ), ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {D : Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] G)},
      AEStronglyMeasurable D P → ∀ {A : ℝ}, 0 ≤ A →
      (∀ i : Fin d, eLpNorm (fun ω => D ω (EuclideanSpace.single i 1)) p P ≤ ENNReal.ofReal A) →
      eLpNorm D p P ≤ ENNReal.ofReal (K * A) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  obtain ⟨K, hK, hK'⟩ := e.exists_opNorm_le (F := G)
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

private theorem eLpNorm_scaled_direction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : Ω → E → G} {J K : Ω → E →L[ℝ] G} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x e : E) {r A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hpos : ∀ y, eLpNorm (fun ω => F ω y - F' ω y) p P ≤ ENNReal.ofReal A)
    (hF : eLpNorm (fun ω => F ω (x + r • e) - F ω x - J ω (r • e)) p P ≤
      ENNReal.ofReal (C * r ^ 2))
    (hF' : eLpNorm (fun ω => F' ω (x + r • e) - F' ω x - K ω (r • e)) p P ≤
      ENNReal.ofReal (C * r ^ 2)) :
    eLpNorm (fun ω => (r • (J ω - K ω)) e) p P ≤ ENNReal.ofReal (2 * A + 2 * C * r ^ 2) := by
  let v := r • e
  let D (y : E) (ω : Ω) := F ω y - F' ω y
  let R (ω : Ω) := F ω (x + v) - F ω x - J ω v
  let S (ω : Ω) := F' ω (x + v) - F' ω x - K ω v
  have he : (fun ω => (r • (J ω - K ω)) e) = (D (x + v) - D x) - (R - S) := by
    funext ω
    simp only [D, R, S, v, Pi.sub_apply, smul_apply,
      sub_apply, map_smul, smul_sub]
    abel
  rw [he]
  refine ((eLpNorm_sub_le hp).trans (add_le_add
    ((eLpNorm_sub_le hp).trans (add_le_add (hpos (x + v)) (hpos x)))
    ((eLpNorm_sub_le hp).trans (add_le_add hF hF')))).trans_eq ?_
  rw [← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Derivatives of an `L^p`-Cauchy family are `L^p`-Cauchy.** `Q` selects the admissible indices
and `μ` measures their size. -/
theorem exists_eLpNorm_fderiv_sub_le {ι : Type*} {Q : ι → Prop} {μ : ι → ℝ}
    {F : ι → Ω → EuclideanSpace ℝ (Fin d) → G} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hD : ∀ i x, AEStronglyMeasurable (fun ω => fderiv ℝ (F i ω) x) P)
    (hpos : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i j, Q i → Q j → μ i ≤ δ → μ j ≤ δ →
      ∀ x, eLpNorm (fun ω => F i ω x - F j ω x) p P ≤ ENNReal.ofReal ε)
    (hrem : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Q i → ∀ x v : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun ω => F i ω (x + v) - F i ω x - fderiv ℝ (F i ω) x v) p P ≤
        ENNReal.ofReal (C * ‖v‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ i j, Q i → Q j → μ i ≤ δ → μ j ≤ δ → ∀ x,
      eLpNorm (fun ω => fderiv ℝ (F i ω) x - fderiv ℝ (F j ω) x) p P ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hrem⟩ := hrem
  obtain ⟨K, hK, hbasis⟩ := exists_eLpNorm_clm_le (d := d) (P := P) (G := G)
  let η := ε / (4 * K)
  let r := η / (C + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrC : C * r ≤ η := by
    have e : (C + 1) * r = η := by
      rw [mul_comm, div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)]
    linarith
  obtain ⟨δ, hδ, hpos⟩ := hpos (r * η) (by positivity)
  refine ⟨δ, hδ, fun i j hi hj hiδ hjδ x => ?_⟩
  let D (ω : Ω) := fderiv ℝ (F i ω) x - fderiv ℝ (F j ω) x
  have hDm : AEStronglyMeasurable (r • D) P := ((hD i x).sub (hD j x)).const_smul r
  have hscaled : eLpNorm (r • D) p P ≤ ENNReal.ofReal (K * (2 * (r * η) + 2 * C * r ^ 2)) := by
    apply hbasis hp hDm (by positivity)
    intro l
    let e := EuclideanSpace.single (𝕜 := ℝ) l 1
    have hnorm : ‖r • e‖ ^ 2 = r ^ 2 := by
      simp [e, norm_smul, Real.norm_of_nonneg hr.le]
    exact eLpNorm_scaled_direction_le hp x e (by positivity) hC (hpos i j hi hj hiδ hjδ)
      (by simpa only [hnorm] using hrem i hi x (r • e))
      (by simpa only [hnorm] using hrem j hj x (r • e))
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
  rw [eLpNorm_const_smul r D p P, ← ofReal_norm, Real.norm_of_nonneg hr.le,
    ENNReal.ofReal_mul hr.le] at hscale
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  exact (ENNReal.mul_le_mul_iff_right hr0 ENNReal.ofReal_ne_top).1
    (by simpa only [mul_comm] using hscale)

end MatrixChaos
