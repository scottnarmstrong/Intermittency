module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Moments.Window.Spatial.AnnularSum
import QuenchedIntermittency.Moments.Window.Spatial.Integrated
import QuenchedIntermittency.Moments.Window.Spatial.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Geometry

import QuenchedIntermittency.Ext.Window.OrderRestriction

/-! # Proposition 5.4(b): one- and two-window moment bounds -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The window moment bound (e.mom.multi) for one or two separated windows. Below two it uses AZ same-residue growth. -/
theorem qiwinB2_multi_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m → ∀ r : ℕ, 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
    ∀ hx : ∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2,
    Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
    ∀ hU : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    let hWQ (a : Fin r) : (w a).carrier ⊆ cube (x a) (l + jd) := by
      have H := qiwinB6_window_geometry hjd (w a) (hw a).1 (x a) (by simpa only [(hw a).2] using hx a)
      exact subset_closure.trans (H.1.trans ((hw a).2 ▸ H.2.1))
    let hI (a : Fin r) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
      refine (compare_cube_mono _ (by omega : (w a).scale - 2 ≤ (w a).scale)).trans ?_
      rw [← exmax_carrier_of_rot_one (hw a).1]
      exact (hWQ a).trans ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans
        (subset_closure.trans (hU a)))
    (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hU b)) ω ^ (10 / 7 * ((r : ℝ) * p))
          ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨D, γD, hD, hγD, HD⟩ := qiwinB7_integrate_of_one_le d hd cstar hcstar jd
  obtain ⟨Cδ₀, hCδ₀, HA⟩ := qiwinB7_annular_sum_of_growth d hd hcstar hκ hjd
  refine ⟨Cδ₀, hCδ₀, fun Cδ hδ ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, HA⟩ := HA Cδ hδ
  refine ⟨D * A, one_le_mul_of_one_le_of_one_le hD hA, c₀, hc₀, fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γA, hγA, HA⟩ := HA c hc Cmol hCmol
  refine ⟨min γD γA, ⟨lt_min hγD hγA.1, (min_le_right ..).trans hγA.2⟩, ?_⟩
  intro γ p hrange M hM hrot hrd n hmol hGrowth e he m l hn hm r hr hr₂ w x hw hx hsep hU ξ _ hWQ hI
  have hU' (a) : cube (x a) (l + jd + 4) ⊆ cube 0 m := subset_closure.trans (hU a)
  have hvol := ENNReal.toReal_mono (TwoLevel.chain_volume_cube_ne_top (0 : Vec d) m)
    (measure_mono (μ := volume) (hU' ⟨0, hr⟩))
  rw [TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube] at hvol
  have hm' : l + jd + 4 ≤ m := by
    by_contra! h
    exact (not_lt_of_ge hvol)
      (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) h) (by positivity) (NeZero.ne d))
  have hdisj : Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) :=
    fun a b hab ↦ (qiwinB6_disjoint_enlarged (hx a) (hx b) (hsep hab)).mono
      (compare_cube_mono _ (by omega)) (compare_cube_mono _ (by omega))
  have hdet := HD hrange.1 (hrange.2.1.trans (min_le_left ..)) M hM hrot Cδ n p hrange.2.2.1
    m l r hr hr₂ w x hw hn hm hU' hdisj hWQ hI ξ
  have hsum := HA (γ := γ) (p := p) ⟨hrange.1, hrange.2.1.trans (min_le_right ..), hrange.2.2⟩
    M hM hrot hrd n hmol hGrowth e he m l hn hm' r hr hr₂ w x hw hx hU' hdisj ξ
  refine hdet.trans ((mul_le_mul' le_rfl hsum).trans_eq ?_)
  have hp₀ : 0 ≤ p := zero_le_one.trans hrange.2.2.1
  rw [← ENNReal.ofReal_rpow_of_nonneg (by bound : 0 ≤ D * A) hp₀,
    ENNReal.ofReal_mul (by bound : 0 ≤ D), ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  simp only [mul_assoc]

/-- The window moment bound (e.mom.multi) for one or two separated windows. -/
theorem qiwinB2_multi (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m → ∀ r : ℕ, 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
    ∀ hx : ∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2,
    Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
    ∀ hU : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    let hWQ (a : Fin r) : (w a).carrier ⊆ cube (x a) (l + jd) := by
      have H := qiwinB6_window_geometry hjd (w a) (hw a).1 (x a) (by simpa only [(hw a).2] using hx a)
      exact subset_closure.trans (H.1.trans ((hw a).2 ▸ H.2.1))
    let hI (a : Fin r) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
      refine (compare_cube_mono _ (by omega : (w a).scale - 2 ≤ (w a).scale)).trans ?_
      rw [← exmax_carrier_of_rot_one (hw a).1]
      exact (hWQ a).trans ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans
        (subset_closure.trans (hU a)))
    (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p) * structureFn M e p l n hn ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hU b)) ω ^ (10 / 7 * ((r : ℝ) * p))
          ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_order_with_coefficient (qiwinB2_multi_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

/-- The one-window moment bound (e.mom.window), the singleton case of (e.mom.multi). -/
theorem qiwinB2_window_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
    ∀ (w : Window d) (x : Vec d), ∀ hrotW : w.rot = 1, ∀ hscale : w.scale = l,
    ∀ hx : ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2, ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    let hI : cube w.centre (w.scale - 2) ⊆ cube 0 m := by
      have H := qiwinB6_window_geometry hjd w hrotW x (by simpa only [hscale] using hx)
      refine (compare_cube_mono _ (by omega : w.scale - 2 ≤ w.scale)).trans ?_
      rw [← exmax_carrier_of_rot_one hrotW]
      exact subset_closure.trans (H.1.trans (((hscale ▸ H.2.1) : _ ⊆ cube x (l + jd)).trans
        ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans (subset_closure.trans hU))))
    (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) *
      structureFn M e p l n hn *
      (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (10 / 7 * p) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨Cδ₀, hCδ₀, H⟩ := qiwinB2_multi_of_growth d hd hcstar hκ hjd
  refine ⟨Cδ₀, hCδ₀, fun Cδ hδ ↦ ?_⟩
  obtain ⟨C, hC, c₀, hc₀, H⟩ := H Cδ hδ
  refine ⟨C, hC, c₀, hc₀, fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc Cmol hCmol
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hrange M hM hrot hrd n hmol hGrowth e he m l hn hm w x hrotW hscale hx hU ξ hξ
  simpa only [Fin.prod_univ_one, Fin.sum_univ_one, pow_one, Nat.cast_one, one_mul] using
    H hrange M hM hrot hrd n hmol hGrowth e he m l hn hm 1 (by decide) (by decide)
      (fun _ ↦ w) (fun _ ↦ x) (fun _ ↦ ⟨hrotW, hscale⟩) (fun _ ↦ hx)
      (fun _ _ hab ↦ (hab (Subsingleton.elim _ _)).elim) (fun _ ↦ hU) ξ hξ

/-- The one-window moment bound (e.mom.window), the singleton case of (e.mom.multi). -/
theorem qiwinB2_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
    ∀ (w : Window d) (x : Vec d), ∀ hrotW : w.rot = 1, ∀ hscale : w.scale = l,
    ∀ hx : ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2, ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    let hI : cube w.centre (w.scale - 2) ⊆ cube 0 m := by
      have H := qiwinB6_window_geometry hjd w hrotW x (by simpa only [hscale] using hx)
      refine (compare_cube_mono _ (by omega : w.scale - 2 ≤ w.scale)).trans ?_
      rw [← exmax_carrier_of_rot_one hrotW]
      exact subset_closure.trans (H.1.trans (((hscale ▸ H.2.1) : _ ⊆ cube x (l + jd)).trans
        ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans (subset_closure.trans hU))))
    (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) *
      structureFn M e p l n hn *
      (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (10 / 7 * p) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_order_with_coefficient (qiwinB2_window_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

end QuenchedIntermittency.Moments
