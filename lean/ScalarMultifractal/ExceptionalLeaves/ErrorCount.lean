module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Count.Count
import IntermittentField.Frozen.pathError_eq_cubeError

/-! # The scales with a large error along a path of cells (Lemma 5.6, (ii))

Source: `sections/05-dimension.tex:240`. The scales `l` are divided into the residue classes modulo
`b + 2`. In one class the scales `l - 1` are the marked scales of AZ Section 5.5: the band
`[l + 2, l + 2 + b]` contains no marked scale of a larger `l` of the class, so the cube of the path at
a scale `r` of the band is `x_Q + □_r` for the cell `Q` of scale `l`, and the bands of one class are
disjoint. AZ Lemma 5.4(a) bounds the number of scales with a large error for each class. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

/-- If the scales of `S` are congruent modulo `b + 2`, the centre of the path with the marked scales
`l - 1`, `l ∈ S`, is the centre of the cell of scale `l` for all the scales of `[l + 2, l + 2 + b]`. -/
private theorem pathCentre_residue {b : ℕ} {S : Finset ℤ} {v : ℤ}
    (hS : ∀ l ∈ S, l % (b + 2 : ℕ) = v) {l r : ℤ} (hl : l ∈ S)
    (hr : r ∈ Finset.Icc (l + 2) (l + 2 + b)) (x : Vec d) :
    pathCentre (S.image (· - 1)) r x = latticePt l (cellOf l x) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hr
  have hm : l - 1 ∈ (S.image (· - 1)).filter fun t ↦ t + 2 ≤ r :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hl, by lia⟩
  have hne : ((S.image (· - 1)).filter fun t ↦ t + 2 ≤ r).Nonempty := ⟨_, hm⟩
  have hmax : ((S.image (· - 1)).filter fun t ↦ t + 2 ≤ r).max' hne = l - 1 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_) (Finset.le_max' _ _ hm)
    obtain ⟨ht, htr⟩ := Finset.mem_filter.1 ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hdvd : ((b + 2 : ℕ) : ℤ) ∣ k - l :=
      Int.ModEq.dvd ((hS l hl).trans (hS k hk).symm)
    by_contra! hlt
    have := Int.le_of_dvd (by lia) hdvd
    push_cast at this
    lia
  rw [pathCentre, dite_eq_left hne]
  ext i
  simp only [hmax, sub_add_cancel, latticePt, cellOf, Pi.smul_apply, smul_eq_mul, round_eq]

open Classical in
/-- **Lemma 5.6, (ii).** Let `C` be the constant of AZ Lemma 5.4(a). For every point `x`, the number
of scales `l ∈ [s - 2, e - 2 - b]` for which the cell `Q ∋ x` of scale `l` has an error
`e(x_Q + □_r; m'') > ε₂` for some `r ∈ [l + 2, l + 2 + b]` and `m'' ≥ r` exceeds
`(b + 2) ϑ (e - s + 1)` with probability at most `2 (b + 2) exp(-ϑ (e - s + 1)/(C γ))`. -/
theorem exists_errorCount_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₂ : ℝ} (hcstar : 0 < cstar)
    (hε₂ : 0 < ε₂) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (b : ℕ) (x : Vec d) (s e : ℤ), s ≤ e → ∀ ϑ ∈ Set.Icc (C * γ) 1,
        M.P.toMeasure {ω | (b + 2) * (ϑ * ((e : ℝ) - s + 1)) <
          ((Finset.Icc (s - 2) (e - 2 - b)).filter fun l : ℤ ↦ ∃ r ∈ Finset.Icc (l + 2) (l + 2 + b),
            ∃ m'' ≥ r, ε₂ < cubeError M m'' (latticePt l (cellOf l x)) r (1 / 32) ω).card} ≤
          ENNReal.ofReal ((b + 2) * (2 * Real.exp (-(ϑ * ((e : ℝ) - s + 1)) / (C * γ)))) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := pre_count d hd cstar (min ε₂ (1 / 2)) hcstar
    ⟨lt_min hε₂ (by norm_num), min_le_right _ _⟩
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hR hγ b x s e hse ϑ hϑ ↦ ?_⟩
  let S (v : ℕ) : Finset ℤ :=
    (Finset.Icc (s - 2) (e - 2 - b)).filter fun l : ℤ ↦ l % ((b + 2 : ℕ) : ℤ) = v
  let T (v : ℕ) : Finset ℤ := (S v).image (· - 1)
  let bad (ω : ℤ → ShellField d) (l : ℤ) := ∃ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∃ m'' ≥ r,
    ε₂ < cubeError M m'' (latticePt l (cellOf l x)) r (1 / 32) ω
  let E (v : ℕ) := {ω | ϑ * ((e : ℝ) - s + 1) < ((Finset.Icc s e).filter fun r ↦ ∃ m'' ≥ r,
    min ε₂ (1 / 2) < pathError M.nu (sigmaBar M) (T v) 1 ω x r m'').card}
  -- one residue class
  have hclass (v : ℕ) (ω : ℤ → ShellField d) : ((S v).filter (bad ω)).card ≤
      ((Finset.Icc s e).filter fun r ↦ ∃ m'' ≥ r,
        min ε₂ (1 / 2) < pathError M.nu (sigmaBar M) (T v) 1 ω x r m'').card := by
    have hw (l : ℤ) (hl : bad ω l) := hl
    choose! f hf m hm hlt using hw
    refine Finset.card_le_card_of_injOn f (fun l hl ↦ ?_) fun l hl k hk hlk ↦ ?_
    · obtain ⟨hlS, hlb⟩ := Finset.mem_filter.1 hl
      have hI := Finset.mem_Icc.1 (Finset.mem_filter.1 hlS).1
      have hr := Finset.mem_Icc.1 (hf l hlb)
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by lia, by lia⟩, m l, hm l hlb, ?_⟩
      rw [pathError_eq_cubeError M (T v) ω x (hm l hlb),
        pathCentre_residue (fun k hk ↦ (Finset.mem_filter.1 hk).2) hlS (hf l hlb)]
      exact (min_le_left _ _).trans_lt (hlt l hlb)
    · obtain ⟨hlS, hlb⟩ := Finset.mem_filter.1 hl
      obtain ⟨hkS, hkb⟩ := Finset.mem_filter.1 hk
      have hr := Finset.mem_Icc.1 (hf l hlb)
      have hr' := Finset.mem_Icc.1 (hf k hkb)
      have hdvd : ((b + 2 : ℕ) : ℤ) ∣ k - l := Int.ModEq.dvd
        ((Finset.mem_filter.1 hlS).2.trans (Finset.mem_filter.1 hkS).2.symm)
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; push_cast; constructor <;> lia)
      lia
  -- some residue class has many bad scales
  have hsub : {ω | (b + 2) * (ϑ * ((e : ℝ) - s + 1)) <
      ((Finset.Icc (s - 2) (e - 2 - b)).filter (bad ω)).card} ⊆
        ⋃ v ∈ Finset.range (b + 2), E v := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_iUnion, not_exists] at hn
    have hcard : ((Finset.Icc (s - 2) (e - 2 - b)).filter (bad ω)).card =
        ∑ v ∈ Finset.range (b + 2), ((S v).filter (bad ω)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun l : ℤ ↦ (l % (b + 2 : ℕ)).toNat)
        (t := Finset.range (b + 2)) fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
        ext l
        have := Int.emod_nonneg l (show ((b + 2 : ℕ) : ℤ) ≠ 0 by lia)
        simp only [S, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          exact ⟨⟨h₁, by lia⟩, h₂⟩
        · rintro ⟨⟨h₁, h₃⟩, h₂⟩
          exact ⟨⟨h₁, h₂⟩, by lia⟩
      · have h₁ := Int.emod_nonneg l (show ((b + 2 : ℕ) : ℤ) ≠ 0 by lia)
        have h₂ := Int.emod_lt_of_pos l (show (0 : ℤ) < (b + 2 : ℕ) by lia)
        exact Finset.mem_coe.2 (Finset.mem_range.2 (by lia))
    have hle : (((Finset.Icc (s - 2) (e - 2 - b)).filter (bad ω)).card : ℝ) ≤
        ∑ _v ∈ Finset.range (b + 2), ϑ * ((e : ℝ) - s + 1) := by
      rw [hcard, Nat.cast_sum]
      exact Finset.sum_le_sum fun v hv ↦
        (Nat.cast_le.2 (hclass v ω)).trans (not_lt.1 (hn v hv))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    push_cast at hle
    exact absurd hω (not_lt.2 hle)
  refine (measure_mono fun ω hω ↦ hsub (by convert hω)).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun v _ ↦ (H γ M hM hR hγ (T v) 1 (one_mem _)).1 x s e hse ϑ hϑ).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  push_cast
  exact le_rfl

end ScalarMultifractal.ExceptionalLeaves
