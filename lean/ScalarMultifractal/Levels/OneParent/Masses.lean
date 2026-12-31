module

public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Levels.OneParent.Energy
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Lower.Main.GoodScale
import ScalarMultifractal.Levels.OneParent.CellMoments

/-!
# The masses of the cells and the energies of the slopes

Source: `sections/07-levels.tex:96-99, 109-112, 124-127` (proof of Proposition 7.5). The mass of a cell is the sum of
the energies of at most `d` slopes. So the sums of the powers of the relative masses follow from the moments of the
energy densities of single slopes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- `(∑ y)^q ≤ (#Ξ)^q ∑ y^q`. -/
private theorem sum_rpow_le {ι : Type*} (Ξ : Finset ι) {y : ι → ℝ} (hy : ∀ ξ, 0 ≤ y ξ) {q : ℝ} (hq : 0 < q) :
    (∑ ξ ∈ Ξ, y ξ) ^ q ≤ (Ξ.card : ℝ) ^ q * ∑ ξ ∈ Ξ, y ξ ^ q := by
  rcases Ξ.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hq.ne']
  obtain ⟨ξ₀, h₀, hmax⟩ := Ξ.exists_max_image y hne
  have h1 : ∑ ξ ∈ Ξ, y ξ ≤ Ξ.card * y ξ₀ := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hmax
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun ξ _ ↦ hy ξ) h1 hq.le).trans ?_
  rw [Real.mul_rpow (Nat.cast_nonneg _) (hy _)]
  gcongr
  exact Finset.single_le_sum (f := fun ξ ↦ y ξ ^ q) (fun ξ _ ↦ Real.rpow_nonneg (hy ξ) q) h₀

/-- **The slopes of the energy measures**: one unit vector, or the coordinate vectors. -/
theorem exists_slopes (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : ∃ Ξ : Finset (Vec d), Ξ.Nonempty ∧ Ξ.card ≤ d ∧
    (∀ ξ ∈ Ξ, Book.Ch02.vecNorm ξ = 1) ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (S : Set (Vec d)),
      viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S := by
  classical
  cases e with
  | none =>
    refine ⟨Finset.univ.image fun a : Fin d ↦ (Pi.single a 1 : Vec d), ⟨Pi.single 0 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
      Finset.card_image_le.trans_eq (by simp), fun ξ hξ ↦ ?_, fun M ω S ↦ ?_⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hξ
      simp [Book.Ch02.vecNorm]
    · rw [viscousMeasure, Measure.finsetSum_apply, Finset.sum_image]
      intro a _ b _ h
      by_contra hab
      have := congrFun h a
      simp [hab] at this
  | some ξ => exact ⟨{ξ.1}, Finset.singleton_nonempty _, by simpa using NeZero.one_le, by simpa using ξ.2, fun M ω S ↦ by simp [viscousMeasure]⟩

/-- The mass of a cube for one slope. -/
theorem slopeViscousMeasure_cube_eq (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {q : Vec d} {i : ℤ} (h : cube q i ⊆ cube 0 0) :
    (slopeViscousMeasure M ω ξ (cube q i)).toReal = (sigmaBar M 0)⁻¹ * (((3 : ℝ) ^ i) ^ d * meanEnergy M ω ξ q i) := by
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  rw [slopeViscousMeasure_apply M ω ξ (measurableSet_cube _ _) h,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_energyDensity M ω ξ).mono_set h) (.of_forall fun x ↦ energyDensity_nonneg M ω ξ x),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hσ.le)
      (integral_nonneg fun x ↦ energyDensity_nonneg M ω ξ x)), meanEnergy, mul_div_cancel₀ _ (by positivity)]

/-- The mass of a cube. -/
theorem viscousMeasure_cube_eq {M : ABKModel d} {ω : ℤ → ShellField d} {e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}} {Ξ : Finset (Vec d)}
    (hΞ : ∀ S : Set (Vec d), viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S) {q : Vec d} {i : ℤ} (h : cube q i ⊆ cube 0 0) :
    (viscousMeasure M ω e (cube q i)).toReal = (sigmaBar M 0)⁻¹ * ((3 : ℝ) ^ i) ^ d * ∑ ξ ∈ Ξ, meanEnergy M ω ξ q i := by
  rw [hΞ, ENNReal.toReal_sum fun ξ _ ↦ measure_ne_top _ _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [slopeViscousMeasure_cube_eq M ω ξ h, mul_assoc]

omit [NeZero d] in
/-- The number of the cells of scale `n` in a cell of scale `v`. -/
theorem card_lowCellsOf {n v : ℤ} (hnv : n ≤ v) (z : Fin d → ℤ) : ((lowCellsOf_finite hnv z).toFinset.card : ℝ) = ((3 : ℝ) ^ (v - n)) ^ d := by
  rw [← Set.ncard_eq_toFinset_card _ (lowCellsOf_finite hnv z), lowCellsOf_ncard hnv, ncard_cellIndex_eq_pow hnv]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hnv)
  rw [hk, Int.toNat_natCast, zpow_natCast, ← pow_mul, mul_comm]
  push_cast
  rfl

section Sums

variable {M : ABKModel d} {ω : ℤ → ShellField d} {e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}} {Ξ : Finset (Vec d)}

/-- The relative mass of a cell, with the energy density `E` of `I`. -/
private theorem relative_mass (hΞ : ∀ S : Set (Vec d), viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S) {c : Vec d} {i₀ : ℤ}
    (hc : cube c i₀ ⊆ cube 0 0) {E : ℝ} (hE : E = ∑ ξ ∈ Ξ, meanEnergy M ω ξ c i₀) {q : Vec d} {n : ℤ}
    (hq : cube q n ⊆ cube 0 0) : (viscousMeasure M ω e (cube q n)).toReal / (viscousMeasure M ω e (cube c i₀)).toReal =
      ((3 : ℝ) ^ (n - i₀)) ^ d / E * ∑ ξ ∈ Ξ, meanEnergy M ω ξ q n := by
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  rw [viscousMeasure_cube_eq hΞ hc, viscousMeasure_cube_eq hΞ hq, ← hE, zpow_sub₀ three_ne_zero, div_pow]
  field_simp

/-- **The sum of the powers of the masses, from above.** -/
theorem sum_mass_le (hΞ : ∀ S : Set (Vec d), viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S) (hcard : Ξ.card ≤ d)
    {c : Vec d} {i₀ : ℤ} (hc : cube c i₀ ⊆ cube 0 0) {E : ℝ} (hE0 : 0 < E) (hE : E = ∑ ξ ∈ Ξ, meanEnergy M ω ξ c i₀) {n v : ℤ} (hnv : n ≤ v)
    (z : Fin d → ℤ) (hz : cube (latticePt v z) v ⊆ cube 0 0) {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (h : ∀ ξ ∈ Ξ, (cellAvg (lowCellsOf n v z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ q) ≤ B) :
    ∑ i ∈ (lowCellsOf_finite hnv z).toFinset, ((viscousMeasure M ω e (cube (latticePt n i) n)).toReal /
      (viscousMeasure M ω e (cube c i₀)).toReal) ^ q ≤ (((3 : ℝ) ^ (n - i₀)) ^ d / E) ^ q * ((d : ℝ) ^ q * d * (((3 : ℝ) ^ (v - n)) ^ d * B)) := by
  set S := (lowCellsOf_finite hnv z).toFinset with hS
  have hS0 : (0 : ℝ) < S.card := by rw [hS, card_lowCellsOf hnv z]; positivity
  have hsum (ξ : Vec d) (hξ : ξ ∈ Ξ) : ∑ i ∈ S, meanEnergy M ω ξ (latticePt n i) n ^ q ≤ ((3 : ℝ) ^ (v - n)) ^ d * B := by
    have h1 := h ξ hξ
    rw [cellAvg_eq_sum (lowCellsOf_finite hnv z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ q,
      Set.ncard_eq_toFinset_card _ (lowCellsOf_finite hnv z), div_le_iff₀ hS0, card_lowCellsOf hnv z] at h1
    linarith
  calc _ ≤ ∑ i ∈ S, (((3 : ℝ) ^ (n - i₀)) ^ d / E) ^ q * ((d : ℝ) ^ q * ∑ ξ ∈ Ξ, meanEnergy M ω ξ (latticePt n i) n ^ q) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : cube (latticePt n i) n ⊆ cube 0 0 :=
          (qilowC_aligned_subcell hnv (show i ∈ lowCellsOf _ _ _ from (Set.Finite.mem_toFinset _).1 hi)).trans hz
        rw [relative_mass hΞ hc hE hi', Real.mul_rpow (by positivity) (Finset.sum_nonneg fun ξ _ ↦ meanEnergy_nonneg _ _ _ _ _)]
        refine mul_le_mul_of_nonneg_left ((sum_rpow_le Ξ (fun ξ ↦ meanEnergy_nonneg M ω ξ _ _) hq).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) hq.le) ?_
        exact Finset.sum_nonneg fun ξ _ ↦ Real.rpow_nonneg (meanEnergy_nonneg _ _ _ _ _) _
    _ = (((3 : ℝ) ^ (n - i₀)) ^ d / E) ^ q * ((d : ℝ) ^ q * ∑ ξ ∈ Ξ, ∑ i ∈ S, meanEnergy M ω ξ (latticePt n i) n ^ q) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (((3 : ℝ) ^ (n - i₀)) ^ d / E) ^ q * ((d : ℝ) ^ q * (d * (((3 : ℝ) ^ (v - n)) ^ d * B))) := by
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ _ hsum).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- **The sum of the powers of the masses, from below.** -/
theorem le_sum_mass (hΞ : ∀ S : Set (Vec d), viscousMeasure M ω e S = ∑ ξ ∈ Ξ, slopeViscousMeasure M ω ξ S) {c : Vec d} {i₀ : ℤ}
    (hc : cube c i₀ ⊆ cube 0 0) {E : ℝ} (hE0 : 0 < E) (hE : E = ∑ ξ ∈ Ξ, meanEnergy M ω ξ c i₀) {n l : ℤ} (hnl : n ≤ l)
    (z : Fin d → ℤ) (hz : cube (latticePt l z) l ⊆ cube 0 0) {q : ℝ} (hq : 0 < q) {ξ : Vec d} (hξ : ξ ∈ Ξ) :
    (((3 : ℝ) ^ (n - i₀)) ^ d / E) ^ q * (((3 : ℝ) ^ (l - n)) ^ d * cellAvg (lowCellsOf n l z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ q) ≤
      ∑ i ∈ (lowCellsOf_finite hnl z).toFinset, ((viscousMeasure M ω e (cube (latticePt n i) n)).toReal /
        (viscousMeasure M ω e (cube c i₀)).toReal) ^ q := by
  set S := (lowCellsOf_finite hnl z).toFinset with hS
  have hS0 : (0 : ℝ) < S.card := by rw [hS, card_lowCellsOf hnl z]; positivity
  rw [cellAvg_eq_sum (lowCellsOf_finite hnl z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ q, 
    Set.ncard_eq_toFinset_card _ (lowCellsOf_finite hnl z), ← card_lowCellsOf hnl z, mul_div_cancel₀ _ hS0.ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : cube (latticePt n i) n ⊆ cube 0 0 := (qilowC_aligned_subcell hnl (show i ∈ lowCellsOf _ _ _ from (Set.Finite.mem_toFinset _).1 hi)).trans hz
  rw [relative_mass hΞ hc hE hi', ← Real.mul_rpow (by positivity) (meanEnergy_nonneg _ _ _ _ _)]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (meanEnergy_nonneg _ _ _ _ _)) ?_ hq.le
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun ξ ↦ meanEnergy M ω ξ (latticePt n i) n)
    (fun ξ _ ↦ meanEnergy_nonneg _ _ _ _ _) hξ) (by positivity)

end Sums

end ScalarMultifractal.Levels.OneParent
