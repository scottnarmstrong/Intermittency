module

public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Scales
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Inviscid.Coarse.Geometry
import QuenchedIntermittency.Lower.Main.BadEnergy
import QuenchedIntermittency.Lower.Main.EnergyBudget
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.Strip

/-! # The energy discarded in the lower bound (Lemma 13.5(a))

Source: `sections/14-forced.tex:147`. Let `f ≥ 0` have mean at most `E 3^{a j}` on the cubes of
scale `m' - j` centred in `U = 3^{m'} y + □_{m'}`, for `j ≥ s = ⌊k/8⌋`, with `a ≤ 1/(12Δ)`, `Δ ≥ 4`
and `k ≥ 25Δ`. The boundary layer of `U` consists of `2d 3^{(d-1)s}` cells of scale `m' - s`, and
the bad cells of scale `m' - k` have total volume at most `3^{-T} |U|`. So the integral of `f` over
both is at most `2d E |U| (3^{-3s/4} + 3^{-k/(10Δ)})`. The volume of the bad cells is a hypothesis;
no equation is used. -/

public section

open MeasureTheory Homogenization AnomalousScaling QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ} [NeZero d]

/-- The integral over the boundary layer. -/
private theorem strip_integral_le {m' : ℤ} (s : ℕ) (y : Fin d → ℤ) {f : Vec d → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) {e : ℝ}
    (hcell : ∀ x ∈ cube (latticePt m' y) m', IntegrableOn f (cube x (m' - s)) ∧
      ∫ z in cube x (m' - s), f z ≤ e * volume.real (cube x (m' - s))) (he : 0 ≤ e) :
    ∫ x in cube (latticePt m' y) m' \ lowInteriorRegion (cube (latticePt m' y) m') (m' - s), f x ≤
      2 * d * e * volume.real (cube (latticePt m' y) m') * (3 : ℝ) ^ (-(s : ℝ)) := by
  obtain ⟨B, hB, hBU, hcov⟩ := qilowC_boundary_cells m' s y
  have hc := fun j hj ↦ hcell _ (hBU j hj).1
  have hvol (x : Vec d) (r : ℤ) : volume.real (cube x r) = ((3 : ℝ) ^ r) ^ d :=
    TwoLevel.chain_volume_cube x r
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  calc _ ≤ ∫ x in ⋃ j ∈ B, cube (latticePt (m' - s) j) (m' - s), f x :=
        setIntegral_mono_set (integrableOn_finset_iUnion.2 fun j hj ↦ (hc j hj).1)
          (.of_forall fun x ↦ hf₀ x) hcov
    _ = ∑ j ∈ B, ∫ x in cube (latticePt (m' - s) j) (m' - s), f x :=
        integral_biUnion_finset B (fun _ _ ↦ measurableSet_cube _ _)
          (fun _ _ _ _ h ↦ IntermittentField.ivcoarse_cube_disjoint _ h) fun j hj ↦ (hc j hj).1
    _ ≤ B.card • (e * ((3 : ℝ) ^ (m' - s)) ^ d) :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ (hc j hj).2.trans_eq (by rw [hvol])
    _ ≤ (2 * d * 3 ^ ((d - 1) * s) : ℕ) * (e * ((3 : ℝ) ^ (m' - s)) ^ d) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB) (by positivity)
    _ = _ := by
        have h3 : (3 : ℝ) ^ (m' - s) = (3 : ℝ) ^ m' * ((3 : ℝ) ^ s)⁻¹ := by
          rw [zpow_sub₀ three_ne_zero, zpow_natCast, div_eq_mul_inv]
        have h4 : ((3 : ℝ) ^ s) ^ d = 3 ^ ((d - 1) * s) * 3 ^ s := by
          rw [← pow_mul, ← pow_add]
          congr 1
          obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
          simp only [Nat.add_sub_cancel]
          ring
        rw [hvol, h3, mul_pow, inv_pow, h4, Real.rpow_neg zero_le_three, Real.rpow_natCast]
        push_cast
        field_simp

/-- **The discarded energy**: the integral of `f` over the boundary layer and over the bad cells of
scale `m' - k`, if `f` has mean at most `E 3^{a j}` on the cubes `x + □_{m'-j}`, `x ∈ U`,
`j ≥ ⌊k/8⌋`, with `a ≤ 1/(12Δ)`, and the bad cells have volume at most `3^{-T} |U|`. -/
theorem discarded_integral_le {Ω : Type*} (ω : Ω) {k m' : ℤ} {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hk : 25 * (Δ : ℤ) ≤ k)
    (y : Fin d → ℤ) {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (bad : (Fin d → ℤ) → Set Ω) {a E : ℝ}
    (hE : 0 ≤ E)
    (ha : a ≤ 1 / (12 * (Δ : ℝ))) :
    let U := cube (latticePt m' y) m'
    let Ω₀ := lowInteriorRegion U (m' - lowS k)
    let V := lowBadRegion (m' - k) Ω₀ bad ω
    (∀ x ∈ U, ∀ j : ℤ, lowS k ≤ j → IntegrableOn f (cube x (m' - j)) ∧
      ∫ z in cube x (m' - j), f z ≤ E * (3 : ℝ) ^ (a * (j : ℝ)) * volume.real (cube x (m' - j))) →
    volume V ≤ (1 / 3) ^ lowT Δ k * volume U →
    (∫ x in U \ Ω₀, f x) + (∫ x in V, f x) ≤ 2 * d * E * volume.real U *
      ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
        (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) := by
  intro U Ω₀ V hcell hvol
  have hs0 : 0 ≤ lowS k := by unfold lowS; omega
  have hsk : lowS k ≤ k := by unfold lowS; omega
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨h1, h2⟩ := qilowC_energy_discounts hΔ hk ha
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hU : 0 ≤ volume.real U := measureReal_nonneg
  have hstrip := strip_integral_le s y hf₀ (e := E * (3 : ℝ) ^ (a * (lowS k : ℝ)))
    (fun x hx ↦ by simpa only [hs] using hcell x hx (lowS k) le_rfl) (by positivity)
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells (L := m' - k) (s := m' - lowS k) (m' := m')
    (by omega) (by omega) y
  have hpow : (1 / 3 : ℝ≥0∞) ^ lowT Δ k = ENNReal.ofReal ((3 : ℝ) ^ (-(lowT Δ k : ℝ))) := by
    rw [Real.rpow_neg zero_le_three, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
  have hbad :=
    (qilowC_bad_region_energy (m' - k) hfin bad ω f (E := E * (3 : ℝ) ^ (a * (k : ℝ))) (by
    positivity)
    (Real.rpow_nonneg zero_le_three _) (volume_cube_lt_top (latticePt m' y) m').ne (hpow ▸ hvol)
    fun z hz _ ↦ hcell _ (hbase z hz (TwoLevel.twoRem_centre_mem_cube _ _)) k hsk).2
  have hstrip' : ∫ x in U \ Ω₀, f x ≤ 2 * d * E * volume.real U *
      (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) := by
    simp only [Ω₀, hs]
    refine hstrip.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity)))
    rw [Real.rpow_add three_pos, hs, Int.cast_natCast]
    ring
  have hbad' : ∫ x in V, f x ≤ 2 * d * E * volume.real U *
    (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ)))) := by
    refine hbad.trans (le_trans (le_of_eq ?_) (mul_le_mul (b := 2 * d * (E * volume.real U))
      (le_mul_of_one_le_left (by positivity) (by linarith only [hd])) h2 (by positivity)
        (by positivity)) |>.trans_eq
        (by ring))
    rw [Real.rpow_add three_pos]
    ring
  rw [mul_add]
  exact add_le_add hstrip' hbad'

end ScalarMultifractal.Forced
