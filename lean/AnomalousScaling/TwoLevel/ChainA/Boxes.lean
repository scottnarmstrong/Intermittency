module

public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import AnomalousScaling.Frozen.Defs.affineSlope
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.TwoLevel.IterSeq.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-!
# Weighted iteration along boxes

The second assertion of AZ Lemma `l.two.chain`(a), sections/09-two-levels.tex:122–126.
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {U V : Set (Vec d)} {i j : ℤ}

private theorem box_volume_bounds (hU : IsBox U i) :
    ((3 : ℝ) ^ i / 4) ^ d ≤ (volume U).toReal ∧ (volume U).toReal ≤ ((3 : ℝ) ^ i) ^ d := by
  obtain ⟨a, b, rfl, hab⟩ := hU
  have hp : (0 : ℝ) ≤ (3 : ℝ) ^ i / 4 := by positivity
  have hlen k := hp.trans (hab k).1
  rw [Real.volume_pi_Ioo_toReal fun k ↦ sub_nonneg.mp (hlen k)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    And.intro
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hp) (fun k _ ↦ (hab k).1))
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ ↦ hlen k) (fun k _ ↦ (hab k).2))

private theorem adjacent_box_factor_le (hU : IsBox U i) (hV : IsBox V (i - 1)) :
    (3 : ℝ) ^ (i - (i - 1)) * Real.sqrt ((volume U).toReal / (volume V).toReal) ≤
      3 * Real.sqrt (12 ^ d) := by
  have h3 : 0 < (3 : ℝ) ^ (i - 1) := zpow_pos three_pos _
  have hs : (3 : ℝ) ^ i = 12 * ((3 : ℝ) ^ (i - 1) / 4) := by
    rw [show i = (i - 1) + 1 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [show i - 1 + 1 - 1 = i - 1 by omega, zpow_one]
    ring
  have hv := hV.volume_toReal_pos
  have hrat : (volume U).toReal / (volume V).toReal ≤ 12 ^ d := by
    rw [div_le_iff₀ hv]
    refine (box_volume_bounds hU).2.trans ?_
    rw [hs, mul_pow]
    exact mul_le_mul_of_nonneg_left (box_volume_bounds hV).1 (by positivity)
  rw [show i - (i - 1) = (1 : ℤ) by omega, zpow_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) (by norm_num)

private theorem excess_nonneg (U : Set (Vec d)) (i : ℤ) (F : Vec d → ℝ) :
    0 ≤ affineExcessScaled i U F :=
  mul_nonneg (zpow_pos three_pos _).le (affineExcessRaw_nonneg _ _)

/-- The domain data needed to read the affine slope of a box. -/
theorem IsBox.affineDomain (hU : IsBox U i) :
    IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := by
  refine ⟨hU.isDomain.1, hU.isBounded, ?_⟩
  by_contra hn
  have h := hU.volume_toReal_pos
  simp [Set.not_nonempty_iff_eq_empty.mp hn] at h

/-- The affine slope of the `L²` class of `F` minimizes the affine distance of `F` itself. -/
theorem affineMinimizer_toLp (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    ∃ c : ℝ, IsAffineMinimizer U F c (affineSlope U hU (hF.toLp F)) := by
  have hdist (c : ℝ) (g : Vec d) :
      affineDistOn U (hF.toLp F) c g = affineDistOn U F c g := by
    unfold affineDistOn normalizedL2On volumeAverage
    congr 2
    exact integral_congr_ae ((hF.coeFn_toLp).mono fun x hx ↦ by dsimp only; rw [hx])
  have hex : affineExcessRaw U (hF.toLp F) = affineExcessRaw U F := by
    unfold affineExcessRaw affineDistSet
    simp only [hdist]
  obtain ⟨c, hc⟩ := (eq_affineSlope_iff U hU (hF.toLp F) _).1 rfl
  exact ⟨c, (hdist _ _).symm.trans (hc.trans hex)⟩

/-- Adjacent boxes have slope jump at most `42 √(12^d) E(F,U)`. -/
theorem adjacent_box_affineSlope_sub_le (hU : IsBox U i) (hV : IsBox V (i - 1)) (hVU : V ⊆ U)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    let hFV := hF.mono_measure (Measure.restrict_mono hVU le_rfl)
    vecNorm (affineSlope V hV.affineDomain (hFV.toLp F) -
        affineSlope U hU.affineDomain (hF.toLp F)) ≤
      (42 * Real.sqrt (12 ^ d)) * affineExcessScaled i U F := by
  intro hFV
  obtain ⟨_, hmin⟩ := affineMinimizer_toLp hU.affineDomain hF
  obtain ⟨_, hmin'⟩ := affineMinimizer_toLp hV.affineDomain hFV
  refine (vecNorm_slope_sub_le_of_subset_box hU hV hVU hF hmin hmin').trans ?_
  calc
    _ ≤ 14 * ((3 * Real.sqrt (12 ^ d)) * affineExcessScaled i U F) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (adjacent_box_factor_le hU hV) (excess_nonneg U i F))
        (by norm_num)
    _ = _ := by ring

private theorem norm_toLp_eq_vecNorm (x : Vec d) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ = vecNorm x := rfl

/-- The box assertion of AZ Lemma `l.two.chain`(a). The error sums range over the scales
where the assumed decay applies. -/
theorem exists_box_chain_bound (d : ℕ) (b : ℕ) (hb : 1 ≤ b) (ϑ : ℝ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l₀ l₁ : ℤ), ∀ (hlt : l₀ < l₁),
      ∀ (U : ℤ → Set (Vec d)) (F : Vec d → ℝ),
      ∀ (hbox : ∀ l ∈ Finset.Icc l₀ l₁, IsBox (U l) l)
        (hnest : MonotoneOn U (Set.Icc l₀ l₁)) (hF : MemLp F 2 (volume.restrict (U l₁))),
      ∀ ε : ℤ → ℝ, (∀ l ∈ Finset.Icc (l₀ + b) l₁, 0 ≤ ε l) →
      let E l := affineExcessScaled l (U l) F
      let ξ (l : ℤ) := if hl : l ∈ Finset.Icc l₀ l₁ then
        affineSlope (U l) (hbox l hl).affineDomain
          ((hF.mono_measure (Measure.restrict_mono
            (hnest (Finset.mem_Icc.mp hl) ⟨hlt.le, le_rfl⟩ (Finset.mem_Icc.mp hl).2)
            le_rfl)).toLp F)
        else 0
      (∀ l ∈ Finset.Icc (l₀ + b) l₁,
        E (l - b) ≤ ϑ ^ b * E l + ε l * (1 + vecNorm (ξ l))) →
      let ς := ∑ l ∈ Finset.Icc (l₀ + b) l₁, ε l
      let P := C * (1 + vecNorm (ξ l₁) + E l₁) * Real.exp (C * ς)
      (∀ l ∈ Finset.Icc l₀ l₁, 1 + vecNorm (ξ l) ≤ P) ∧
      E l₀ ≤ C * (ϑ ^ (l₁ - l₀) * E l₁ +
        P * ∑ l ∈ Finset.Icc (l₀ + b) l₁, ϑ ^ (l - l₀) * ε l) ∧
      ∑ l ∈ Finset.Icc l₀ l₁, E l + vecNorm (ξ l₀ - ξ l₁) ≤ C * (E l₁ + P * ς) := by
  obtain ⟨C, hC, hiter⟩ := exists_iterSeq_bound b hb ϑ hϑ0 hϑ1
    (3 * Real.sqrt (12 ^ d)) (42 * Real.sqrt (12 ^ d))
  refine ⟨C, hC, ?_⟩
  intro l₀ l₁ hlt U F hbox hnest hF ε hε E ξ hdecay
  let ξe (l : ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (ξ l)
  have he (l : ℤ) : ‖ξe l‖ = vecNorm (ξ l) := norm_toLp_eq_vecNorm _
  have hsub (l k : ℤ) : ‖ξe l - ξe k‖ = vecNorm (ξ l - ξ k) := norm_toLp_eq_vecNorm _
  have hstep (l : ℤ) (hl : l ∈ Finset.Ioc l₀ l₁) :
      ∃ (hi : l ∈ Finset.Icc l₀ l₁) (hj : l - 1 ∈ Finset.Icc l₀ l₁), U (l - 1) ⊆ U l := by
    have ⟨ha, hz⟩ := Finset.mem_Ioc.mp hl
    have hi : l ∈ Finset.Icc l₀ l₁ := Finset.mem_Icc.mpr ⟨ha.le, hz⟩
    have hj : l - 1 ∈ Finset.Icc l₀ l₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨hi, hj, hnest (Finset.mem_Icc.mp hj) (Finset.mem_Icc.mp hi) (by omega)⟩
  have hs (l : ℤ) (hl : l ∈ Finset.Ioc l₀ l₁) :
      ‖ξe (l - 1) - ξe l‖ ≤ (42 * Real.sqrt (12 ^ d)) * E l := by
    obtain ⟨hi, hj, huv⟩ := hstep l hl
    rw [hsub]
    dsimp only [ξ]
    rw [dite_eq_left hj, dite_eq_left hi]
    exact adjacent_box_affineSlope_sub_le (hbox l hi) (hbox (l - 1) hj) huv _
  have hm (l : ℤ) (hl : l ∈ Finset.Ioc l₀ l₁) :
      E (l - 1) ≤ (3 * Real.sqrt (12 ^ d)) * E l := by
    obtain ⟨hi, hj, huv⟩ := hstep l hl
    have hUi := hbox l hi
    have hUj := hbox (l - 1) hj
    have hFi := hF.mono_measure (Measure.restrict_mono
      (hnest (Finset.mem_Icc.mp hi) ⟨hlt.le, le_rfl⟩ (Finset.mem_Icc.mp hi).2) le_rfl)
    exact (excess_le_of_subset_box hUi hUj huv hFi).trans
      (mul_le_mul_of_nonneg_right (adjacent_box_factor_le hUi hUj) (excess_nonneg _ _ _))
  have h := hiter l₀ l₁ hlt.le E ε ξe (fun l _ ↦ excess_nonneg _ l _) hε hs hm
    (fun l hl ↦ by rw [he]; exact hdecay l hl)
  dsimp only at h ⊢
  simpa only [he, hsub] using h

end AnomalousScaling.TwoLevel
