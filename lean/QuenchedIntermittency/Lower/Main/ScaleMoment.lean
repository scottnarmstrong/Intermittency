module

public import QuenchedIntermittency.Lower.Main.Overlap
public import QuenchedIntermittency.Lower.Main.RetainedMoment
public import QuenchedIntermittency.Lower.Main.Slopes
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # From the cell estimates to the moment of the retained cells

`05-lower.tex:38-42`: the energy estimates on the good cells of one scale (local energy, overlap of the
enlarged windows) select the cells whose oscillation test passes (`qilowC_retained_slope_mass`); their
squared slopes carry a fixed fraction of the energy and the moments of the cells give the moment of
the parent cube (`qilowC_retained_moment`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The good cells passing the oscillation test retain normalized squared
slope mass at least `c₁ η σ̄ₘ / σ̄ₗ`. The weight of each cell in the sum is
its volume divided by the volume of the parent. -/
theorem qilowC_retained_cell_slope_mass {d : ℕ} [NeZero d] {l m' : ℤ} {k : ℕ}
    (hlm : l ≤ m') (y : Fin d → ℤ) {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (cube (latticePt m' y) m'))
    {B Cc ε σl σm η : ℝ} (hB : 0 < B) (hCc : 0 < Cc)
    (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) (hσ : 0 < σl)
    (G : Finset (Fin d → ℤ)) (r M : (Fin d → ℤ) → ℝ)
    (hG : ∀ j ∈ G, cube (latticePt l j) (l + (k : ℤ)) ⊆ cube (latticePt m' y) m')
    (hE : 2 / 25 * ∫ x in cube (latticePt m' y) m', f x ≤ ∑ j ∈ G, ∫ x in cube (latticePt l j) l, f x)
    (hY : η * (σm * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in cube (latticePt m' y) m', f x)
    (hN1 : ∀ j ∈ G, ∫ x in cube (latticePt l j) l, f x ≤
      16 * Cc * (σl * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r j ^ 2 + ε ^ 2 * M j ^ 2)))
    (hN2 : ∀ j ∈ G, σl * M j ^ 2 ≤ B *
      ((∫ x in cube (latticePt l j) (l + (k : ℤ)), f x) / ((3 : ℝ) ^ (l + (k : ℤ))) ^ d)) :
    let c₁ := 3 / (200 * Cc)
    let G₁ := G.filter (fun j ↦ M j ^ 2 ≤ B / c₁ * r j ^ 2)
    (G₁ : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y ∧
      c₁ * η * (σm / σl) ≤ (∑ q ∈ G₁, r q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ) := by
  classical
  intro c₁ G₁
  set U := cube (latticePt m' y) m' with hU
  set Y := ∫ x in U, f x with hYdef
  have hc₁ : 0 < c₁ := by positivity
  set P : ℝ := ((3 : ℝ) ^ l) ^ d with hP
  set K : ℝ := ((3 : ℝ) ^ k) ^ d with hK
  have hP0 : 0 < P := by positivity
  have hK0 : 0 < K := by positivity
  have hLPK : ((3 : ℝ) ^ (l + (k : ℤ))) ^ d = P * K := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast, mul_pow]
  have hov := qilowC_grid_window_integrals (d := d) l k G (U := U) hG hf hf₀
  have hY0 : 0 ≤ Y := integral_nonneg fun x ↦ hf₀ x
  have hover : ∑ j ∈ G, σl * P * M j ^ 2 ≤ B * Y := by
    calc ∑ j ∈ G, σl * P * M j ^ 2 ≤ ∑ j ∈ G, B / K * ∫ x in cube (latticePt l j) (l + (k : ℤ)), f x := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h := mul_le_mul_of_nonneg_left (hN2 j hj) hP0.le
          rw [hLPK] at h
          calc σl * P * M j ^ 2 = P * (σl * M j ^ 2) := by ring
            _ ≤ _ := h
            _ = _ := by field_simp
      _ = B / K * ∑ j ∈ G, ∫ x in cube (latticePt l j) (l + (k : ℤ)), f x := by rw [← Finset.mul_sum]
      _ ≤ B / K * (K * Y) := mul_le_mul_of_nonneg_left hov (by positivity)
      _ = B * Y := by field_simp
  have hsm : c₁ * Y ≤ ∑ j ∈ G.filter (fun j ↦ M j ^ 2 ≤ B / c₁ * r j ^ 2), σl * P * r j ^ 2 :=
    qilowC_retained_slope_mass G (fun _ ↦ σl * P) (fun j ↦ M j ^ 2) (fun j ↦ r j ^ 2)
      (fun j ↦ ∫ x in cube (latticePt l j) l, f x) hY0 hB hCc (fun _ _ ↦ by positivity)
      (fun j _ ↦ sq_nonneg _) (fun j hj ↦ hN1 j hj) hE hover hε
  have hG₁G : G₁ ⊆ G := Finset.filter_subset _ _
  have hsub : (G₁ : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y := fun j hj ↦
    hG j (hG₁G hj) (TwoLevel.twoRem_centre_mem_cube _ _)
  have hN : ((lowCellsOf l m' y).ncard : ℝ) * P = ((3 : ℝ) ^ m') ^ d := by
    rw [lowCellsOf_ncard hlm, TwoLevel.ncard_cellIndex_eq_pow hlm]
    push_cast
    have h3 : (3 : ℝ) ^ (m' - l).toNat = (3 : ℝ) ^ (m' - l) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [pow_mul', hP, h3, ← mul_pow, ← zpow_add₀ three_ne_zero, sub_add_cancel]
  have hmass : c₁ * η * (σm / σl) ≤ (∑ q ∈ G₁, r q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ) := by
    have hncpos : 0 < ((lowCellsOf l m' y).ncard : ℝ) := by
      exact_mod_cast lowCellsOf_ncard_pos hlm y
    rw [le_div_iff₀ hncpos]
    have h1 : c₁ * Y ≤ σl * P * ∑ q ∈ G₁, r q ^ 2 := by rw [Finset.mul_sum]; exact hsm
    have h2 := mul_le_mul_of_nonneg_left hY hc₁.le
    refine le_of_mul_le_mul_left ?_ (mul_pos hσ hP0)
    calc σl * P * (c₁ * η * (σm / σl) * ((lowCellsOf l m' y).ncard : ℝ))
        = c₁ * (η * (σm * (((lowCellsOf l m' y).ncard : ℝ) * P))) := by field_simp
      _ = c₁ * (η * (σm * ((3 : ℝ) ^ m') ^ d)) := by rw [hN]
      _ ≤ c₁ * Y := h2
      _ ≤ _ := h1
  exact ⟨hsub, hmass⟩

/-- The cells `G` of scale `l` in `U = cube (latticePt m' y) m'` carry `2/25` of the energy `∫_U f`,
the enlarged cubes `cube (latticePt j) L`, `L = l + k`, lie in `U`, and each cell `j` has a slope `r`
and an oscillation `M` with the local energy bound, the overlap bound and, if `M² ≤ A r²`, the cell
moment bound. Then the cells of `U` have moment at least `4/5 (cw/2)^p (c₁ η σ̄ₘ/σ̄ₗ)^(p/2)` times `S`,
where `η σ̄ₘ |U|` is at most the energy `∫_U f`. -/
theorem qilowC_scale_moment {d : ℕ} [NeZero d] {n l m' L : ℤ} {k : ℕ} (hnl : n ≤ l) (hlm : l ≤ m')
    (hL : L = l + k) (y : Fin d → ℤ) {f : Vec d → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (cube (latticePt m' y) m')) (F : (Fin d → ℤ) → ℝ) (hF : ∀ z, 0 ≤ F z)
    {B Cc ε p cw σl σm η A : ℝ} (S : ℝ≥0∞) (hB : 0 < B) (hCc : 0 < Cc)
    (hA : A = B / (3 / (200 * Cc))) (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) (hp : 2 ≤ p) (hcw : 0 ≤ cw) (hσ : 0 < σl) (hσm : 0 ≤ σm)
    (hη : 0 ≤ η) (G : Finset (Fin d → ℤ))
    (hG : ∀ j ∈ G, cube (latticePt l j) L ⊆ cube (latticePt m' y) m')
    (hE : 2 / 25 * ∫ x in cube (latticePt m' y) m', f x ≤ ∑ j ∈ G, ∫ x in cube (latticePt l j) l, f x)
    (hY : η * (σm * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in cube (latticePt m' y) m', f x)
    (hcell : ∀ j ∈ G, ∃ r M : ℝ, 0 ≤ r ∧ 0 ≤ M ∧
      ∫ x in cube (latticePt l j) l, f x ≤
        16 * Cc * (σl * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε ^ 2 * M ^ 2)) ∧
      σl * M ^ 2 ≤ B * ((∫ x in cube (latticePt l j) L, f x) / ((3 : ℝ) ^ L) ^ d) ∧
      (M ^ 2 ≤ A * r ^ 2 →
        ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * S ≤
          ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ F z.1))) :
    ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * (3 / (200 * Cc) * η * (σm / σl)) ^ (p / 2)) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  classical
  subst hL hA
  choose! r M hr hM hN1 hN2 hN3 using hcell
  let c₁ : ℝ := 3 / (200 * Cc)
  let G₁ := G.filter (fun j ↦ M j ^ 2 ≤ B / c₁ * r j ^ 2)
  obtain ⟨hsub, hmass⟩ :=
    qilowC_retained_cell_slope_mass hlm y hf₀ hf hB hCc hε hσ G r M hG hE hY hN1 hN2
  let r' (q : Fin d → ℤ) := if q ∈ G then r q else 0
  have hr' (q : Fin d → ℤ) : 0 ≤ r' q := by
    by_cases hq : q ∈ G <;> simp [r', hq, hr]
  have hEq (q : Fin d → ℤ) (hq : q ∈ G₁) : r' q = r q :=
    ite_eq_left (Finset.mem_filter.1 hq).1
  have hmass' : c₁ * η * (σm / σl) ≤ (∑ q ∈ G₁, r' q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ) := by
    simpa only [Finset.sum_congr rfl (fun q hq ↦ congrArg (· ^ (2 : ℕ)) (hEq q hq))] using hmass
  have hcell' : ∀ q ∈ G₁, ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * r' q ^ p) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1) := by
    intro q hq
    obtain ⟨hqG, hqA⟩ := Finset.mem_filter.1 hq
    have h := hN3 q hqG hqA
    rwa [show cw * r q / 2 = cw / 2 * r q by ring, Real.mul_rpow (by positivity) (hr q hqG),
      ← mul_assoc, ← hEq q hq] at h
  exact qilowC_retained_moment hnl hlm y G₁ hsub r' F hr' hF hp (by positivity)
    (by positivity) S hmass' hcell'

end QuenchedIntermittency
