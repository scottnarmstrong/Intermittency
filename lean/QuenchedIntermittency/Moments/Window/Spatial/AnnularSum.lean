module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import IntermittentField.Exponents.Joining.Copy.Shell
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Moments.Window.Spatial.Summand
import QuenchedIntermittency.Moments.Window.Spatial.Holder
import QuenchedIntermittency.Moments.Window.Spatial.Conditioning
import QuenchedIntermittency.Moments.Window.Spatial.LocalFactors
import QuenchedIntermittency.Moments.Window.Spatial.RootStructure
import QuenchedIntermittency.Moments.Window.Spatial.AnnularMoments
import QuenchedIntermittency.Moments.Window.Spatial.Integrands
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Weighted.Sigma.Independence

import QuenchedIntermittency.Ext.Window.OrderRestriction

/-!
# The annular sum in Proposition 5.4(b)

The common conditioning region is the exterior of all replacement cubes.
For the first window in the two-window estimate, use the larger region
outside its own replacement cube.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

private theorem qiwinB7_absorb {r : ℕ} (hr : r ≤ 2) {C B p : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hp : 1 ≤ p) (S X : ℝ≥0∞) :
    (ENNReal.ofReal C ^ p * S) ^ r * (3 ^ r * ENNReal.ofReal B ^ (4 * ((r : ℝ) * p)) * X) ≤
      ENNReal.ofReal (9 * C ^ 2 * B ^ 8) ^ p * S ^ r * X := by
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hp₀ : 0 ≤ p := by linarith
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hc : (ENNReal.ofReal C ^ p) ^ r ≤ ENNReal.ofReal (C ^ 2) ^ p := by
    rw [ENNReal.ofReal_pow hC₀, ← ENNReal.rpow_natCast _ r, ← ENNReal.rpow_natCast _ 2,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hC)
      (by norm_num; nlinarith only [mul_nonneg (sub_nonneg.mpr hr') hp₀])
  have hb : ENNReal.ofReal B ^ (4 * ((r : ℝ) * p)) ≤ ENNReal.ofReal (B ^ 8) ^ p := by
    rw [ENNReal.ofReal_pow hB₀, ← ENNReal.rpow_natCast _ 8, ← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hB)
      (by norm_num; nlinarith only [mul_nonneg (sub_nonneg.mpr hr') hp₀])
  have h3 : (3 : ℝ≥0∞) ^ r ≤ 9 ^ p := by
    rw [← ENNReal.rpow_natCast]
    calc
      (3 : ℝ≥0∞) ^ (r : ℝ) ≤ 3 ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hr'
      _ = 9 := by rw [ENNReal.rpow_two]; norm_num
      _ ≤ 9 ^ p := by
        simpa only [ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 9) hp
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9),
    ENNReal.ofReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ hp₀, ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  calc
    _ = (((ENNReal.ofReal C ^ p) ^ r * 3 ^ r) * ENNReal.ofReal B ^ (4 * ((r : ℝ) * p))) * S ^ r * X := by ring
    _ ≤ ((ENNReal.ofReal (C ^ 2) ^ p * 9 ^ p) * ENNReal.ofReal (B ^ 8) ^ p) * S ^ r * X :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hc h3) hb) le_rfl) le_rfl
    _ = _ := by ring

/-- Steps 2–4 for one law and an arbitrary majorant `S`: a conditional bound `C^p S G_a` on each window
factor, with weights `G_a` in `L^{2/α}` which depend on the shells above the windows, and moments of the order
`2 r t / β` of the errors bound the annular sum. The errors and the oscillations have the order `t ≤ 2 p`. -/
theorem qiwin_annular_sum_of_majorant {d : ℕ} [NeZero d] {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (M : ABKModel d) (hrd : PointRangeDependence M)
    {C B Cδ p t α β r₀ : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hp : 1 ≤ p) (ht : 0 ≤ t) (htp : t ≤ 2 * p)
    (hα : 0 < α) (hβ : 0 < β) (hr₀ : 0 < r₀) (hsum : r₀ + (α + (β + β)) = 1) {n m l : ℤ} (hn : n + 2 ≤ l)
    {r : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2) (w : Fin r → Window d) (x : Fin r → Vec d)
    (hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l) (hx : ∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2)
    (hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m)
    (hdisj : Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2))) (S : ℝ≥0∞)
    (hroot : ∀ a, ∃ G : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M (w a).scale] G ∧
      (∫⁻ ω, G ω ^ (2 / α) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (2 / α) ∧
      ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M (w a).scale ≤ g → g ≤ outsideSigma M (w a) →
        @Indep _ (localSigma M (w a) (w a).scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) (qiwin_factor_of_orders M Cδ n m t p (w a)) ω ≤
          ENNReal.ofReal C ^ p * S * G ω)
    (herr : ∀ b, (∫⁻ ω, qiwinB7_innerError M (l + jd) m (x b) ω ^ (2 * ((r : ℝ) * t) / β) ∂M.P.toMeasure) ≤
        ENNReal.ofReal B ^ (2 * ((r : ℝ) * t) / β) ∧
      (∫⁻ ω, qiwinB7_outerError M (l + jd) m (x b) ω ^ (2 * ((r : ℝ) * t) / β) ∂M.P.toMeasure) ≤
        ENNReal.ofReal B ^ (2 * ((r : ℝ) * t) / β)) (ξ : Vec d) :
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * t
    (∑ b, ∫⁻ q, (∏ a, qiwin_factor_of_orders M Cδ n m t p (w a) q.1) *
        ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
          cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q) ≤
      ENNReal.ofReal (9 * C ^ 2 * (B ^ 2) ^ 8) ^ p * S ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (hU b) ω ^ (s / r₀) ∂M.P.toMeasure) ^ r₀ := by
  intro Q s
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) ht
  let a₀ : Fin r := ⟨0, hr⟩
  let g := sigmaGT M l ⊔ sigmaLE M l Qᶜ
  let v := sigmaGT M l ⊔ sigmaLE M l (cube (x a₀) (l + jd))ᶜ
  let _ : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
  have hfar (a : Fin r) : Qᶜ ⊆ (cube (x a) (l + jd))ᶜ :=
    Set.compl_subset_compl.2 (Set.subset_iUnion (fun b ↦ cube (x b) (l + jd)) a)
  have hgv : g ≤ v := sup_le_sup le_rfl (wtSigmaLE_mono M le_rfl (hfar a₀))
  have hE : MeasurableSet Qᶜ := (MeasurableSet.iUnion fun a ↦ measurableSet_cube (x a) (l + jd)).compl
  have hcond (a : Fin r) :
      g ≤ outsideSigma M (w a) ∧ @Indep _ (localSigma M (w a) (w a).scale) g
        (completedSigma M) (completedLaw M) := by
    have H := qiwinB6_conditioning M hrd hjd (w a) (hw a).1 (x a)
    simpa only [(hw a).2] using H (by simpa only [(hw a).2] using hx a) hE
      (by simpa only [(hw a).2] using hfar a)
  have hcond₀ : v ≤ outsideSigma M (w a₀) ∧ @Indep _ (localSigma M (w a₀) (w a₀).scale) v
      (completedSigma M) (completedLaw M) := by
    have H := qiwinB6_conditioning M hrd hjd (w a₀) (hw a₀).1 (x a₀)
    simpa only [(hw a₀).2] using H (by simpa only [(hw a₀).2] using hx a₀)
      (measurableSet_cube (x a₀) ((w a₀).scale + jd)).compl le_rfl
  have hn' (a) : n + 2 ≤ (w a).scale := (hw a).2 ▸ hn
  choose G hG hGm hGcond using hroot
  let F := fun a ↦ qiwin_factor_of_orders M Cδ n m t p (w a)
  let k := ENNReal.ofReal C ^ p * S
  have hGcond' (a : Fin r) (u : MeasurableSpace (ℤ → ShellField d)) (hu₁ : sigmaGT M l ≤ u) :=
    hGcond a u (by simpa only [(hw a).2] using hu₁)
  have hFm (a : Fin r) (ha : a ≠ a₀) : Measurable[v] (F a) := by
    refine qiwin_local_window_factor_of_orders M Cδ hp₀ (w a) (hw a).1 (hn' a) ?_
    have hgeo := qiwinB6_window_geometry hjd (w a) (hw a).1 (x a)
      (by simpa only [(hw a).2] using hx a)
    refine hgeo.1.trans (hgeo.2.1.trans ?_)
    rw [(hw a).2]
    exact Set.disjoint_left.mp ((hdisj ha).mono
      (compare_cube_mono _ (by omega)) (compare_cube_mono _ (by omega)))
  -- the order of the errors is at most `2 p`, so the square of `B` absorbs it
  have hBt : ENNReal.ofReal B ^ (4 * s) ≤ ENNReal.ofReal (B ^ 2) ^ (4 * ((r : ℝ) * p)) := by
    rw [ENNReal.ofReal_pow (zero_le_one.trans hB), ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    refine ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hB) ?_
    have := mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg (α := ℝ) r)
    push_cast
    linarith only [this]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hZg : Measurable[g] (qiwinB7_innerError M (l + jd) m (x b)) :=
    (qiwinB6_local_error M l _ m _ (fun j ↦ qiwinB6_annulus_exterior _ x hdisj b (exjIdx_mem j))).ennreal_ofReal
  have hZ : Measurable (qiwinB7_innerError M (l + jd) m (x b)) := (qiwinB5_borel_error M _ _ _).ennreal_ofReal
  have hZ' : Measurable (qiwinB7_outerError M (l + jd) m (x b)) := (qiwinB5_borel_error M _ _ _).ennreal_ofReal
  have hO : Measurable (cubeOscAvg M (l + jd) m (x b) ξ (hU b)) := by
    unfold cubeOscAvg
    exact qiwinB6_measurable_oscillation M m _ _ ξ (hU b)
  have HT := qiwin_annular_summand_of_exponents hr hr₂ M l Q hs hα hβ hr₀ hsum
    (fun a ↦ qiwin_measurable_factor_of_orders M Cδ (t := t) hp₀ (w a) (hn' a)) hZ hZ' hO hgv
    (hcond₀.1.trans (outsideSigma_le_completedSigma M _)) hZg
    (fun a ↦ (hG a).mono (show sigmaGT M (w a).scale ≤ g by rw [(hw a).2]; exact le_sup_left) le_rfl)
    hFm (hGcond' a₀ v le_sup_left hcond₀.1 hcond₀.2)
    (fun a ↦ hGcond' a g le_sup_left (hcond a).1 (hcond a).2) hGm (herr b).1 (herr b).2
  exact HT.trans ((mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hBt) le_rfl)).trans
    (qiwinB7_absorb hr₂ hC (one_le_pow₀ hB) hp S _))

/-- Steps 2–4 bound the annular sum by the structure function and the sum of oscillation moments. Below two it uses AZ same-residue growth. -/
theorem qiwinB7_annular_sum_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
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
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 4 ≤ m → ∀ (r : ℕ), 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    (∀ a, (w a).rot = 1 ∧ (w a).scale = l) →
    (∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2) →
    ∀ hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m,
    Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) →
    ∀ ξ : Vec d,
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * p
    (∑ b, ∫⁻ q, (∏ a, qiwinB7_factor M Cδ n m p (w a) q.1) *
        ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
          cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q) ≤
      ENNReal.ofReal C ^ p * structureFn M e p l n hn ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (hU b) ω ^ (10 / 7 * s) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨Cδ₀, hCδ₀, Hroot⟩ := qiwinB6_root_structure_of_growth d hd hcstar hκ
  obtain ⟨γB, K, B, hγB, hK, hB, HB⟩ := qiwinB6_annular_moments hd hcstar.1
  refine ⟨Cδ₀, hCδ₀, fun Cδ hδ ↦ ?_⟩
  obtain ⟨C, hC, c₀, hc₀, Hroot⟩ := Hroot Cδ hδ
  refine ⟨9 * C ^ 2 * (B ^ 2) ^ 8, by bound, c₀, hc₀, fun c hc Cmol hmol ↦ ?_⟩
  obtain ⟨γR, hγR, Hroot⟩ := Hroot c hc Cmol hmol
  obtain ⟨γA, hγA, HA⟩ := qiwinB6_annular_range_of_one_le hκ.1 ⟨hc.1, hc.2.trans hc₀.2⟩ hK
  refine ⟨min γR (min γA γB), ⟨lt_min hγR.1 (lt_min hγA.1 hγB), (min_le_left ..).trans hγR.2⟩, ?_⟩
  intro γ p hrange M hM hrot hrd n hmol hGrowth e he m l hn hm r hr hr₂ w x hw hx hU hdisj ξ Q s
  have hp := hrange.2.2.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hs₁ : 1 ≤ s := hp.trans (le_mul_of_one_le_left hp₀ (by exact_mod_cast hr))
  obtain ⟨hpg, hAnn⟩ := HA (γ := γ) (p := p)
    ⟨hrange.1, hrange.2.1.trans ((min_le_right ..).trans (min_le_left ..)), hrange.2.2⟩
  obtain ⟨h20, hs20, h7⟩ := qiwin_tenth_exponents s
  rw [← h7]
  refine qiwin_annular_sum_of_majorant hjd M hrd (α := 1 / 10) (β := 1 / 10) hC hB hp hp₀
    (le_mul_of_one_le_left hp₀ one_le_two) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hr hr₂
    w x hw hx hU hdisj _ (fun a ↦ ?_) (fun b ↦ ?_) ξ
  · have heq (t : ℤ) (ht : n + 2 ≤ t) (hst : (w a).scale = t) :
        structureFn M e p (w a).scale n ((hw a).2 ▸ hn) = structureFn M e p t n ht := by
      subst t
      rfl
    simpa only [h20, ENNReal.rpow_natCast, heq l hn (hw a).2] using
      Hroot ⟨hrange.1, hrange.2.1.trans (min_le_left ..), hrange.2.2⟩ hpg M hM hrot n hmol hGrowth e he
        (w a) ((hw a).2 ▸ hn) (hw a).1 m ((hw a).2 ▸ (show l ≤ m by omega))
  · rw [show 2 * ((r : ℝ) * p) / (1 / 10) = 20 * ((r : ℝ) * p) from hs20]
    exact HB γ M hM hrot (hrange.2.1.trans ((min_le_right ..).trans (min_le_right ..))) (l + jd) m hm (x b)
      (20 * s) (hs₁.trans (le_mul_of_one_le_left (zero_le_one.trans hs₁) (by norm_num))) (hAnn r hr hr₂)

/-- Steps 2–4 bound the annular sum by the structure function and the sum of oscillation moments. -/
theorem qiwinB7_annular_sum (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 4 ≤ m → ∀ (r : ℕ), 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    (∀ a, (w a).rot = 1 ∧ (w a).scale = l) →
    (∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2) →
    ∀ hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m,
    Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) →
    ∀ ξ : Vec d,
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * p
    (∑ b, ∫⁻ q, (∏ a, qiwinB7_factor M Cδ n m p (w a) q.1) *
        ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
          cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q) ≤
      ENNReal.ofReal C ^ p * structureFn M e p l n hn ^ r *
        ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (hU b) ω ^ (10 / 7 * s) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_order_with_coefficient (qiwinB7_annular_sum_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

end QuenchedIntermittency.Moments
