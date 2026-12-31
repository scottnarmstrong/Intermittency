module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Interfaces.WeightedChain
import QuenchedIntermittency.Ext.UpdB.OrderWideWindow.Root
import QuenchedIntermittency.Moments.Window.Spatial.AnnularMoments
import QuenchedIntermittency.Moments.Window.Spatial.AnnularSum
import QuenchedIntermittency.Moments.Window.Spatial.Geometry
import QuenchedIntermittency.Moments.Window.Spatial.Integrated
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Geometry
import IntermittentField.Exponents.Maximal.Geometry

/-!
# One and two windows at the orders `p ≤ Λ γ ^ (-1/2)`

`sections/12-order.tex`, Step 8.1 (ii), (e.ord7.win): the bound of Proposition 5.4(b) for one or two separated
windows, with the Hölder exponents `(R, R, R/(R-2))` for a fixed integer `R ≥ 10`, the running maximum of the
structure functions, and no condition on the molecular scale.

* `orderWideWindow_oscillation_multi`: the oscillations of the windows at the order `t ∈ [p/2, 5p/4]`
  times the maximal observables at the order `p`.
* `orderWideWindow_cellAvg_multi`: the averages over the cells of the inner cubes, the case `t = p`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- **The window bound at the wide orders** (e.ord7.win), for one window or two separated windows.
The constant `Cδ₀` depends on the data, on `R` and on `Λ` only; `C` and `γ₀` depend also on `Cδ`. The index
`l - 4` of the oscillation on the left is the cube of the window, of scale `l`. -/
theorem orderWideWindow_oscillation_multi (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ), n + 2 ≤ l → l ≤ m → ∀ r : ℕ, 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
    ∀ hx : ∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2,
    Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
    ∀ hU : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    let hWQ (a : Fin r) : (w a).carrier ⊆ cube (x a) (l + jd) := by
      have H := qiwinB6_window_geometry hjd (w a) (hw a).1 (x a) (by simpa only [(hw a).2] using hx a)
      exact subset_closure.trans (H.1.trans ((hw a).2 ▸ H.2.1))
    let hW (a : Fin r) : cube (w a).centre (l - 4 + 4) ⊆ cube 0 m := by
      rw [sub_add_cancel, ← (hw a).2, ← exmax_carrier_of_rot_one (hw a).1]
      exact (hWQ a).trans ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans
        (subset_closure.trans (hU a)))
    let r₀ : ℝ := 1 - 2 / R
    (∫⁻ ω, ∏ a, (cubeOscAvg M (l - 4) m (w a).centre ξ (hW a) ω ^ t *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w a) ω) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hU b)) ω ^ ((r : ℝ) * t / r₀)
          ∂M.P.toMeasure) ^ r₀ := by
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : (0 : ℝ) < R := by linarith only [hR']
  obtain ⟨D, γD, hD, hγD, HD⟩ := qiwin_integrate_oscillation d hd cstar hcstar jd
  obtain ⟨γB, K, B, hγB, hK, hB, HB⟩ := qiwinB6_annular_moments hd hcstar.1
  obtain ⟨γr, hγr, Hr⟩ := orderWideWindow_range Λ (K := K * (10 * R)) (by positivity)
  obtain ⟨Cδ₀, hCδ₀, Hroot⟩ := orderWideWindow_root d hd hcstar (R := R) (by linarith only [hR']) Λ
  refine ⟨Cδ₀, hCδ₀, fun Cδ hδ ↦ ?_⟩
  obtain ⟨C, hC, γR, hγR, Hroot⟩ := Hroot Cδ hδ
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 9 * C ^ 2 * (B ^ 2) ^ 8 := ⟨_, rfl⟩
  have hA : 1 ≤ A := by rw [hAdef]; bound
  refine ⟨D ^ 2 * A, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hA, min (min γR γD) (min γB γr),
    ⟨lt_min (lt_min hγR.1 hγD) (lt_min hγB hγr.1), (min_le_left ..).trans ((min_le_left ..).trans hγR.2)⟩, ?_⟩
  intro γ hγ p hp t ht M hM hrot hrd n e he m l hn hm r hr hr₂ w x hw hx hsep hU ξ _ hWQ hW r₀
  obtain ⟨⟨hleR, hleD⟩, hleB, hler⟩ : (γ ≤ γR ∧ γ ≤ γD) ∧ γ ≤ γB ∧ γ ≤ γr := by
    simpa only [le_min_iff] using hγ.2
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  have ht₁ : 1 ≤ t := by linarith only [hp.1, ht.1]
  have htp : t ≤ 2 * p := by linarith only [ht.2, hp₀]
  have hU' (a) : cube (x a) (l + jd + 4) ⊆ cube 0 m := subset_closure.trans (hU a)
  have hm' : l + jd + 4 ≤ m := FirstOrder.foGood_scale_le (hU' ⟨0, hr⟩)
  have hdisj : Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) :=
    fun a b hab ↦ (qiwinB6_disjoint_enlarged (hx a) (hx b) (hsep hab)).mono
      (compare_cube_mono _ (by omega)) (compare_cube_mono _ (by omega))
  have hr₀ : 0 < r₀ := sub_pos.2 ((div_lt_one hR₀).2 (by linarith only [hR']))
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr₂
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- the order of the moments of the errors
  have hq : 2 * ((r : ℝ) * t) / (1 / (2 * R)) = 4 * R * (r * t) := by field_simp; ring
  have hrt₁ : 1 ≤ (r : ℝ) * t := one_le_mul_of_one_le_of_one_le hr₁ ht₁
  have hrt : (r : ℝ) * t ≤ 5 / 2 * p := by
    have := mul_le_mul hr' ht.2 (zero_le_one.trans ht₁) zero_le_two
    linarith only [this]
  have hqγ : K * (4 * R * (r * t)) * γ ≤ 1 := by
    refine le_trans ?_ (Hr γ ⟨hγ.1, hler⟩ p hp.2).2
    have := mul_le_mul_of_nonneg_left hrt (show 0 ≤ K * (4 * R) * γ by
      have := hγ.1.le
      positivity)
    linarith only [this]
  have hsum := qiwin_annular_sum_of_majorant hjd M hrd (α := 1 / R) (β := 1 / (2 * R)) (r₀ := r₀) (Cδ := Cδ)
    hC hB hp₁ (zero_le_one.trans ht₁) htp (by positivity) (by positivity) hr₀
    (by simp only [r₀]; field_simp; ring) hn hr hr₂ w x hw hx hU' hdisj _
    (fun a ↦ by
      have h := Hroot γ ⟨hγ.1, hleR⟩ p hp t ht M hM hrot n e he (w a) ((hw a).2 ▸ hn) (hw a).1 m ((hw a).2 ▸ hm)
      rw [show (Finset.Icc (n + 2) (w a).scale) = Finset.Icc (n + 2) l by rw [(hw a).2]] at h
      simpa only [show (2 : ℝ) / (1 / R) = 2 * R by field_simp] using h)
    (fun b ↦ by
      rw [hq]
      exact HB γ M hM hrot hleB (l + jd) m hm' (x b) _ (one_le_mul_of_one_le_of_one_le
        (by linarith only [hR']) hrt₁) hqγ) ξ
  rw [← hAdef] at hsum
  have hDt : ENNReal.ofReal D ^ t ≤ ENNReal.ofReal (D ^ 2) ^ p := by
    rw [ENNReal.ofReal_pow (zero_le_one.trans hD), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hD)
      (by exact_mod_cast htp)
  refine (HD hγ.1 hleD M hM hrot Cδ n p t hp₀ ht₁ m l r hr hr₂ w x hw hn hU' hdisj hWQ hW ξ).trans
    ((mul_le_mul' hDt hsum).trans_eq ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ D ^ 2 * A) hp₀,
    ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ 2), ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  simp only [mul_assoc]

/-- **The mean of the cell averages at the wide orders**, for one window or two separated windows: the
bound of `qiwinB2_multi_of_growth` with the exponents `1/r₀` and `r₀ = 1 - 2/R`, at the orders
`2 ≤ p ≤ Λ γ ^ (-1/2)`, with the running maximum of the structure functions and without a condition on
the molecular scale. -/
theorem orderWideWindow_cellAvg_multi (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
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
    let r₀ : ℝ := 1 - 2 / R
    (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hU b)) ω ^ ((r : ℝ) * p / r₀)
          ∂M.P.toMeasure) ^ r₀ := by
  obtain ⟨Cδ, -, H⟩ := orderWideWindow_oscillation_multi d hd hcstar hjd hR Λ
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := H Cδ le_rfl
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC, γ₀, hγ₀, ?_⟩
  intro γ hγ p hp M hM hrot hrd n e he m l hn hm r hr hr₂ w x hw hx hsep hU ξ hξ hWQ hI r₀
  have hp₀ : 0 ≤ p := zero_le_two.trans hp.1
  have hsub (a) : (w a).carrier ⊆ cube 0 m := (hWQ a).trans
    ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans (subset_closure.trans (hU a)))
  refine (lintegral_mono fun ω ↦ qiwin_prod_windowCellAvg_le M Cδ (one_le_two.trans hp.1) hr₂ w hw hn hm hsub hI
    (fun a ↦ by
      rw [sub_add_cancel, ← (hw a).2, ← exmax_carrier_of_rot_one (hw a).1]
      exact hsub a) ξ ω).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.mul_rpow (by positivity) (zero_le_one.trans hC),
    ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← mul_assoc]
  exact H γ hγ p hp p ⟨by linarith only [hp₀], by linarith only [hp₀]⟩ M hM hrot hrd n e he m l hn hm r hr hr₂
    w x hw hx hsep hU ξ hξ

end QuenchedIntermittency
