module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Good
public import ScalarMultifractal.Increments.Viscous.Skew
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.Good.IndependentTests
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import QuenchedIntermittency.Lower.Bad.PathCopies
import QuenchedIntermittency.Lower.Bad.TopErrors
import QuenchedIntermittency.Lower.Bad.TopSkew

/-! # The volume without good cells (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 2: good cells". A cell of scale `l` is good when its top
errors and its top skew part are small and one cell of scale `l - 5 - b` in it, far from the smaller cells of
the path, passes a test; this replaces the conditions (B1)-(B4) of the source.
The test is made for an environment with the same cutoffs near the tested cell, so that the
tests along a path are independent. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField QuenchedIntermittency
open scoped Classical ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ} [NeZero d]

/-- **The good event of a cell** of scale `l` for the failure events `bad` of its cells of scale `l - 5 - b`. -/
@[expose] def goodEvent (M : ABKModel d) (ε : ℝ) (bQ b : ℕ) (bad : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d))
    (l : ℤ) (j : Fin d → ℤ) : Set (ℤ → ShellField d) :=
  {ω | LowTopErrors M ω ε bQ l j ∧ LowTopSkew M ω 0 l j ∧ ∃ (w : Fin d → ℤ) (ω' : ℤ → ShellField d),
    latticePt (l - 5 - b) w ∈ cube (latticePt l j) l ∧
    CutoffsAgree M (l + 2) (cube (latticePt (l - 5 - b) w) (l - 3)) ω ω' ∧ ω' ∉ bad l w}

omit [NeZero d] in
/-- A cell of scale `l` has a cell of scale `l - 5` far from a given one. -/
private theorem exists_far (hd : 0 < d) (l : ℤ) (z J : Fin d → ℤ) : ∃ u, u ∈ lowFarIndex l z J := by
  refine ⟨fun i ↦ 243 * z i + if 243 * z i ≤ J i then -46 else 46, ?_, ⟨0, hd⟩, ?_⟩
  · have h3 : (0 : ℝ) < 3 ^ (l - 5) := by positivity
    have hl : (3 : ℝ) ^ l = 243 * 3 ^ (l - 5) := by
      rw [show l = 5 + (l - 5) by omega, zpow_add₀ three_ne_zero, show 5 + (l - 5) - 5 = l - 5 by omega]
      norm_num
    rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
    intro i
    simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [hl, abs_lt]
    split_ifs <;> push_cast <;> constructor <;> nlinarith only [h3]
  · dsimp only
    split_ifs with h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

/-- **The volume without good cells is small.** The only input on the tests is that each of them fails with
probability at most `1/100`. -/
theorem exists_good_volume (hd : 2 ≤ d) {cstar ε : ℝ} (hcstar : 0 < cstar) (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (bQ b Δ jd T : ℕ), bQ + 10 ≤ Δ → jd + 20 ≤ Δ → 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 →
      C * γ ≤ 1 / (20 * Δ) → ∀ L : ℤ, lowScale L 0 Δ T + 2 ≤ 0 →
      ∀ bad : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d),
      (∀ l : ℤ, L + Δ ≤ l → l + 2 ≤ 0 → ∀ w, M.P.toMeasure (bad l w) ≤ 1 / 100) →
      ∀ {Ω₀ U : Set (Vec d)}, {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite →
      (∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U) → volume U ≠ 0 → volume U ≠ ⊤ →
      M.P.toMeasure {ω | (1 / 3) ^ T * volume U <
        volume (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T (goodEvent M ε bQ b bad)) ω)} ≤ 3 * (1 / 3) ^ T := by
  obtain ⟨C, γ₁, hC, hγ₁, H₁⟩ := qilowB_top_errors hd hcstar hε
  obtain ⟨γ₂, hγ₂, H₂⟩ := qilowB_top_skew (d := d)
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hR hγ bQ b Δ jd T hbQ hjd hj hCγ L hL bad hbad Ω₀ U hfin hU hU₀ hUtop
  let l (t : Fin T) : ℤ := lowScale L 0 Δ (t.val + 1)
  have hΔ : (0 : ℤ) < Δ := by omega
  have hl (t : Fin T) : l t = L + (t.val + 1) * Δ := by simp [l, lowScale]
  have hlow (t : Fin T) : L + Δ ≤ l t := by rw [hl]; nlinarith only [hΔ, Int.natCast_nonneg t.val]
  have htop (t : Fin T) : l t + 2 ≤ 0 := by
    have h : ((t.val : ℤ) + 1) ≤ T := by exact_mod_cast t.isLt
    have h' : lowScale L 0 Δ T = L + T * Δ := by simp [lowScale]
    rw [hl]; nlinarith only [hL, h', h, hΔ]
  have hinj : Function.Injective l := fun s t h ↦ by
    rw [hl, hl, add_right_inj, mul_left_inj' hΔ.ne', add_left_inj] at h
    exact Fin.ext (by exact_mod_cast h)
  choose μ hμ hfst hind hsnd hag using fun z ↦ qilowB_path_cutoff_resampling (T := T) M hM.2.2 L Δ jd z hj hjd
  choose u hu using fun (z : Fin d → ℤ) (t : Fin T) ↦ exists_far (by omega) (l t) (cellOf (l t) (latticePt L z))
    (cellOf (l t - 5) (latticePt L z))
  let w (z : Fin d → ℤ) (t : Fin T) : Fin d → ℤ := fun i ↦ 3 ^ b * u z t i
  have hw (z t) : latticePt (l t - 5 - b) (w z t) = latticePt (l t - 5) (u z t) := by
    funext i
    simp only [latticePt, w, Pi.smul_apply, smul_eq_mul]
    rw [zpow_sub₀ three_ne_zero (l t - 5) b, zpow_natCast]
    push_cast
    field_simp
  have : Nonempty (ℤ → ShellField d) := M.P.nonempty
  have H := qgood_volume_event_of_chain_tests M.P.toMeasure L Δ T hfin hU hU₀ hUtop (goodEvent M ε bQ b bad)
    (fun z t ↦ {ω | ¬ LowTopErrors M ω ε bQ (l t) (cellOf (l t) (latticePt L z))})
    (fun z t ↦ {ω | ¬ LowTopSkew M ω 0 (l t) (cellOf (l t) (latticePt L z))})
    (fun z t ↦ bad (l t) (w z t)) μ hμ hfst hind hsnd ?_ ?_ ?_ ?_
  · refine (measure_mono fun ω hω ↦ ?_).trans H
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hω
  · intro z
    have h := H₁ γ M hM hR (hγ.trans (min_le_left ..)) bQ Δ T hbQ hCγ L (latticePt L z)
    simpa only [Set.mem_ofPred_eq, ← hl] using h
  · intro z
    simpa only [Set.mem_ofPred_eq] using H₂ M (hM.1.trans_le (hγ.trans (min_le_right ..))) l
      (fun t ↦ cellOf (l t) (latticePt L z)) (latticePt L z) 0 hinj htop
      fun t ↦ qilowB_lattice_mem_ancestor (by have := hlow t; omega) z
  · exact fun z t ↦ hbad (l t) (hlow t) (htop t) (w z t)
  · intro z
    filter_upwards [hag z] with q hq t hA hB hE
    refine ⟨not_not.1 hA, not_not.1 hB, w z t, q.2 t, by rw [hw]; exact (hu z t).1, ?_, hE⟩
    have hgeo := qilowB_replacement_geometry (latticePt L z) (lowScale L 0 Δ t.val) (l t) jd hj (by
      have h : l t = lowScale L 0 Δ t.val + Δ := by simp only [l, lowScale]; push_cast; ring
      omega)
    intro k hk
    refine (hq t k hk).mono fun y hy ↦ ?_
    rw [hw] at hy
    have h := hgeo.2.2.2.2 (u z t) (hu z t) (subset_closure (TwoLevel.chainA_cube_subset _ (by omega : l t - 3 ≤ l t - 1) hy))
    exact ⟨subset_closure h.1, fun h' ↦ h.2 (subset_closure (TwoLevel.chainA_cube_subset _
      (by omega : lowScale L 0 Δ t.val + 2 + (jd : ℤ) ≤ lowScale L 0 Δ t.val + 2 + (jd : ℤ) + 2) h'))⟩

end ScalarMultifractal.Viscous
