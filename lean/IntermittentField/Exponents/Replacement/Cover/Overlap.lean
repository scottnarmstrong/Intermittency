module

public import IntermittentField.Exponents.Replacement.Cover.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Neighbouring cubes of `𝒯` overlap in `2/3` of their volume

Two cubes of `𝒯` whose indices differ by a coordinate vector intersect in a set of measure `2/3` of
the volume of either (`sections/08-exponents.tex:116–117`): the side is `3^{i-2}` and the centres
are `3^{i-3}` apart.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel

namespace IntermittentField

variable {d : ℕ}

private theorem exrepl_volume_cube (c : Vec d) (l : ℤ) :
    volume (cube c l) = ENNReal.ofReal ((3 : ℝ) ^ l) ^ d := by
  rw [← ENNReal.ofReal_pow (zpow_pos three_pos l).le, ← chain_volume_cube,
    ENNReal.ofReal_toReal (volume_cube_lt_top c l).ne]

/-- The cubes `c + □_l` and `c + δ e_a + □_l`, `δ = 3^l/3`, overlap in `2/3` of their volume. -/
private theorem exrepl_overlap_aux (c : Vec d) (l : ℤ) (a : Fin d) :
    ENNReal.ofReal (2 / 3) * volume (cube c l) ≤
      volume (cube c l ∩ cube (c + ((3 : ℝ) ^ l / 3) • Pi.single a 1) l) := by
  have h3 : (0 : ℝ) < 3 ^ l := zpow_pos three_pos l
  set lo : Vec d := fun b ↦ c b - 3 ^ l / 2 + if b = a then 3 ^ l / 3 else 0 with hlo
  set hi : Vec d := fun b ↦ c b + 3 ^ l / 2 with hhi
  have hsub : Set.univ.pi (fun b ↦ Set.Ioo (lo b) (hi b)) ⊆
      cube c l ∩ cube (c + ((3 : ℝ) ^ l / 3) • Pi.single a 1) l := by
    intro y hy
    rw [Set.mem_univ_pi] at hy
    rw [chain_cube_eq_pi, chain_cube_eq_pi]
    refine ⟨Set.mem_univ_pi.2 fun b ↦ ?_, Set.mem_univ_pi.2 fun b ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hy b
      simp only [hlo, hhi] at h1 h2
      split_ifs at h1 <;> constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hy b
      simp only [hlo, hhi] at h1 h2
      by_cases hb : b = a
      · subst hb; simp only [↓reduceIte] at h1; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]; constructor <;> linarith
      · simp only [hb, ↓reduceIte] at h1; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hb,
          smul_zero, add_zero]; constructor <;> linarith
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_pi_Ioo, exrepl_volume_cube]
  have : ∀ b, ENNReal.ofReal (hi b - lo b) =
      (if b = a then ENNReal.ofReal (2 / 3) else 1) * ENNReal.ofReal ((3 : ℝ) ^ l) := fun b ↦ by
    by_cases hb : b = a
    · simp only [hhi, hlo, hb, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    · simp only [hhi, hlo, hb, ↓reduceIte, one_mul]; congr 1; ring
  simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_rfl

/-- Cubes of `𝒯` with indices differing by `e_a` overlap in `2/3` of their volume. -/
theorem exrepl_overlap (x₀ : Vec d) (i : ℤ) (k : Fin d → ℤ) (a : Fin d) :
    ENNReal.ofReal (2 / 3) * volume (cube (exreplCentre x₀ i k) (i - 2)) ≤
      volume (cube (exreplCentre x₀ i k) (i - 2) ∩
        cube (exreplCentre x₀ i (k + Pi.single a 1)) (i - 2)) := by
  have h := exrepl_overlap_aux (exreplCentre x₀ i k) (i - 2) a
  have e : (3 : ℝ) ^ (i - 2) / 3 = 3 ^ (i - 3) := by
    rw [show i - 2 = i - 3 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have e2 : exreplCentre x₀ i (k + Pi.single a 1) =
      exreplCentre x₀ i k + ((3 : ℝ) ^ (i - 2) / 3) • Pi.single a 1 := by
    rw [e, exreplCentre, exreplCentre, add_assoc, ← smul_add]
    congr 2
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  rwa [e2]

/-- The cubes of `𝒯` all have the same volume. -/
theorem exrepl_volume_cube_eq (x₀ : Vec d) (i : ℤ) (k k' : Fin d → ℤ) :
    volume (cube (exreplCentre x₀ i k) (i - 2)) = volume (cube (exreplCentre x₀ i k') (i - 2)) := by
  rw [exrepl_volume_cube, exrepl_volume_cube]

end IntermittentField
