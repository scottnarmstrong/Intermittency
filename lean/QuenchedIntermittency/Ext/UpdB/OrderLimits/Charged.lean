module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Main.DiscardedEnergy
public import QuenchedIntermittency.Lower.Cells.Index
public import QuenchedIntermittency.Lower.Cells.Scales
public import AnomalousScaling.Frozen.Defs.cellAvg
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.ScaleMoment
import AnomalousScaling.Model.Core.Facts

/-! # Moments of a charged cube at orders at least two

§11, Step 8.5. An energy density `f` of a charged cube `U` which loses at most a fifth of its mass
outside the interior and on the bad region has a scale at which the good cells carry a fixed share
of the mass. The cell readouts at that scale give the moment of the cube. The diffusivities `σ`, the
moments `S` and the readouts are arbitrary, and only their values at the scales between `m' - k` and
the interior scale are used. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The moment of order `p ≥ 2` of a charged cube from the readouts of its good interior cells.
The comparison `S₀ ≤ S l` is needed only at the scales which the energy selection can return. -/
theorem order_charged_moment {d : ℕ} [NeZero d] (ω : ℤ → ShellField d) {n m' k : ℤ}
    (y : Fin d → ℤ) {Δ b : ℕ} (hΔ : 4 ≤ Δ) (hkΔ : 25 * (Δ : ℤ) ≤ k) (hkb : 2 * (b : ℤ) + 20 ≤ k)
    (hn : n ≤ m' - k) (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d))
    {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hf : IntegrableOn f (cube (latticePt m' y) m'))
    (hdisc : (∫ x in cube (latticePt m' y) m' \
          lowInteriorRegion (cube (latticePt m' y) m') (m' - lowS k), f x) +
        (∫ x in lowBadRegion (m' - k) (lowInteriorRegion (cube (latticePt m' y) m') (m' - lowS k))
          (lowBadCellEvent (m' - k) Δ (lowT Δ k) good) ω, f x) ≤
      1 / 5 * ∫ x in cube (latticePt m' y) m', f x)
    {F : (Fin d → ℤ) → ℝ} (hF : ∀ z, 0 ≤ F z) {B Cc ε p cw σm η ρ : ℝ} (hB : 0 < B) (hCc : 0 < Cc)
    (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) (hp : 2 ≤ p) (hcw : 0 ≤ cw) (hσm : 0 ≤ σm) (hη : 0 ≤ η)
    (hcharge : η * (σm * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in cube (latticePt m' y) m', f x)
    {σ : ℤ → ℝ} {S : ℤ → ℝ≥0∞} {S₀ : ℝ≥0∞} (hρ : 0 ≤ ρ)
    (hscale : ∀ l, m' - k ≤ l → l + 2 + b ≤ m' → 0 < σ l ∧ ρ ≤ σm / σ l ∧ S₀ ≤ S l)
    (hread : ∀ l, m' - k ≤ l → l + 2 + b ≤ m' → ∀ j,
      cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt m' y) m' → ω ∈ good l j →
      ∃ r M : ℝ, 0 ≤ r ∧ 0 ≤ M ∧
        ∫ x in cube (latticePt l j) l, f x ≤
          16 * Cc * (σ l * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε ^ 2 * M ^ 2)) ∧
        σ l * M ^ 2 ≤ B *
          ((∫ x in cube (latticePt l j) (l + 2 + b), f x) / ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
        (M ^ 2 ≤ B / (3 / (200 * Cc)) * r ^ 2 →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * S l ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ F z.1))) :
    ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * (3 / (200 * Cc) * η * ρ) ^ (p / 2)) * S₀ ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hT : 0 < lowT Δ k := by
    rcases Nat.eq_zero_or_pos (lowT Δ k) with h | h
    · have H := le_mul_lowT hΔ hkΔ
      rw [h, Nat.cast_zero, mul_zero] at H
      omega
    · exact h
  have hrange (t : Fin (lowT Δ k)) : m' - k ≤ lowScale (m' - k) 0 Δ (t.val + 1) ∧
      lowScale (m' - k) 0 Δ (t.val + 1) + 2 + b ≤ m' - lowS k := by
    have hle : ((t.val + 1 : ℕ) : ℤ) * Δ ≤ (lowT Δ k : ℤ) * Δ := by gcongr; exact t.2
    have h0 : (0 : ℤ) ≤ ((t.val + 1 : ℕ) : ℤ) * Δ := by positivity
    have H := lowScale_top_le (show 0 < Δ by omega) (m' := m') hkb
    unfold lowScale at H ⊢
    omega
  obtain ⟨t, P, hP, hE⟩ := qilowC_select_energy_scale ω y hT (by unfold lowS; omega) (by omega)
    (fun t ↦ by have := (hrange t).2; omega) good f hf₀ hf hdisc
  obtain ⟨hlo, hhi⟩ := hrange t
  revert hP hE hlo hhi
  generalize lowScale (m' - k) 0 Δ (t.val + 1) = l
  intro hP hE hlo hhi
  have hU : cube (latticePt m' y) m' ≠ Set.univ := fun h ↦ by
    have hc := (cube_isDomain (latticePt m' y) m').2.1.isCompact_closure
    exact (h ▸ hc).ne_univ (closure_univ)
  have hsub j (hj : j ∈ P) : cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt m' y) m' :=
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior hU hhi (hP j hj).1)
  obtain ⟨hσ, hratio, hS⟩ := hscale l hlo (by omega)
  have H := qilowC_scale_moment (n := n) (L := l + 2 + b) (k := b + 2) (by omega) (by omega)
    (by push_cast; ring) y hf₀ hf F hF (S l) hB hCc rfl hε hp hcw hσ hσm hη P hsub hE hcharge
    (fun j hj ↦ hread l hlo (by omega) j (hsub j hj) (hP j hj).2)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hS).trans H
  gcongr

end QuenchedIntermittency
