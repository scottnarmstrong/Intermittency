module

public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Exponents.Joining.Main.Nu
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
public import QuenchedIntermittency.Frozen.Defs.Moments_cubeOscAvg
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Exponents.Maximal.Condition
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Ext.Scale.Limit
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.UpdB.Extended.Oscillation
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.WindowAverage

/-!
# One step of the scale inequality

`sections/12-order.tex:452-461`, Step 8.1 (iv), the case `s ≥ j_d + 6`: the window bound `(e.ord7.win)` for
one window of scale `-s`, averaged over the windows whose inner cubes tile the inner cube of the unit cube,
gives at `ν = 0`
`𝒮⁰_p(s + N) ≤ C ^ p F_v(s) ^ p 𝒮⁰_p(N)`, `v = p / r₀`, `r₀ = 1 - 2 / R`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The windows of scale `-s` whose inner cubes tile the inner cube of the unit cube, and the cubes
around the nearest points of the lattice `3 ^ (-s) ℤ ^ d`. -/
private theorem scale_window_geometry {s jd : ℕ} (hs : jd + 6 ≤ s) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 s) :
    let w := childWindow s (baseWindow d 0) z
    let x := latticePt (-(s : ℤ)) (exjmain_zs 0 z)
    w.rot = 1 ∧ w.scale = -(s : ℤ) ∧ cube w.centre (w.scale - 2) ⊆ cube 0 0 ∧
      ‖w.centre - x‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2 ∧
      cube x (-(s : ℤ) + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
      closure (cube x (-(s : ℤ) + jd + 4)) ⊆ cube 0 0 := by
  intro w x
  have hs₂ : (2 : ℤ) ≤ s := by omega
  have hscale : w.scale = -(s : ℤ) := by simp [w, childWindow, baseWindow]
  have hin : cube w.centre (-(s : ℤ) - 2) ⊆ cube 0 (-2) := by
    have h := exjmain_child_cube (d := d) hs₂ (z := z) (by simpa using hz)
    simpa only [Int.toNat_natCast] using h
  have hdist (i : Fin d) : |w.centre i - (3 : ℝ) ^ (-(s : ℤ) + (0 : ℤ)) * exjmain_zs 0 z i| ≤
      (3 : ℝ) ^ (-(s : ℤ) + (0 : ℤ)) / 2 := by
    have h := exjmain_zs_dist (d := d) hs₂ 0 z i
    simpa only [Int.toNat_natCast, Nat.cast_zero] using h
  have hball : cube x (-(s : ℤ) + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) := by
    have h := exmax_starCube_subset_half (d := d) (N₁ := s) (g := 0) (jd := jd) (by push_cast; omega)
      hin hdist
    rw [add_zero] at h
    refine h.trans fun y hy ↦ ?_
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    exact fun i ↦ abs_lt.2 (hy i (Set.mem_univ i))
  refine ⟨rfl, hscale, ?_, ?_, hball, ?_⟩
  · rw [hscale]
    exact hin.trans (compare_cube_mono _ (by norm_num))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h := hdist i
    rw [add_zero] at h
    simpa only [Real.norm_eq_abs, Pi.sub_apply, x, latticePt, Pi.smul_apply, smul_eq_mul] using h
  · refine (closure_mono hball).trans (Metric.closure_ball_subset_closedBall.trans fun y hy ↦ ?_)
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    linarith only [hy]

/-- The average of one-window bounds at a positive viscosity, with the oscillations at the order `v`
under the concave power `r₀`. Here `c` lists the windows. -/
private theorem scale_average (M : ABKModel d) {s N : ℕ} (hs : 2 ≤ s) (hN : 2 ≤ N) (e' : Vec d)
    {c : Finset (Fin d → ℤ)} (hc : ∀ z, z ∈ c ↔ z ∈ cellIndex d 0 s) (hcard : c.card ≠ 0)
    {p v r₀ : ℝ} (hp : 1 ≤ p) (hv : 0 ≤ v) (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) (l : ℤ) (A : ℝ≥0∞)
    (hball : ∀ z ∈ cellIndex d 0 s,
      cube (latticePt (-(s : ℤ)) (exjmain_zs 0 z)) l ⊆ Metric.ball (0 : Vec d) (1 / 4))
    (hwin : ∀ (a : Fin d), ∀ z ∈ cellIndex d 0 s,
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-((s : ℤ) + N)) e' p (childWindow s (baseWindow d 0) z)
        (exjGrad M (Pi.single a 1) ω)) ∂M.P.toMeasure ≤
      A * (∫⁻ ω, ENNReal.ofReal (exjOsc M (latticePt (-(s : ℤ)) (exjmain_zs 0 z)) l
        (Pi.single a 1) ω) ^ v ∂M.P.toMeasure) ^ r₀) :
    structureFn M e' p 0 (-((s : ℤ) + N)) (by omega) ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) *
      ∑ a : Fin d, A * (∫⁻ ω, ENNReal.ofReal (∑ m ∈ c.image (exjmain_zs 0),
        ((c.filter fun z ↦ exjmain_zs 0 z = m).card : ℝ) / c.card *
          exjOsc M (latticePt (-(s : ℤ)) m) l (Pi.single a 1) ω ^ v) ∂M.P.toMeasure) ^ r₀ := by
  have hs' : (2 : ℤ) ≤ s := by omega
  refine (exjmain_structureFn_le M (by omega) e' hp).trans
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ ?_))
  have hce : (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ (s : ℤ).toNat by omega)).toFinset = c :=
    Finset.ext fun z ↦ by simp [hc]
  rw [exjmain_tiling M hs' (by omega : (2 : ℤ) ≤ N) e' (Pi.single a 1) p,
    Set.ncard_eq_toFinset_card _ (finite_cellIndex_window (d := d) (Int.natCast_nonneg _)), hce]
  have hO (m ω) : 0 ≤ exjOsc M (latticePt (-(s : ℤ)) m) l (Pi.single a 1) ω :=
    exosc_cubeOscillation_nonneg _ _ _
  have hsub : Metric.ball (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun y hy ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    exact (mem_ball_zero_iff.1 hy).trans (by norm_num)
  have hreg := exjmain_regroup M.P.toMeasure c (exjmain_zs 0)
    (fun m ω ↦ exjOsc M (latticePt (-(s : ℤ)) m) l (Pi.single a 1) ω ^ v)
    (fun z hz ↦ (exosc_measurable_oscillation (measurableSet_cube _ _) (cube_isDomain _ _).2.1
      (ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne)
      ((hball z ((hc z).1 hz)).trans hsub) (Pi.single a 1) _ ⟨M.nu, M.nu_pos⟩).pow_const v)
    (fun m ω ↦ Real.rpow_nonneg (hO m ω) _) hcard
  simp only [← ENNReal.ofReal_rpow_of_nonneg (hO _ _) hv] at hreg
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun z hz ↦ by
    simpa only [Int.toNat_natCast] using hwin a z ((hc z).1 hz))).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul' le_rfl ((order_mean_rpow_le _ (Finset.card_ne_zero.1 hcard) _ hr₀ hr₁).trans_eq ?_)
  rw [hreg]

/-- **One step of (e.ord7.scale).** The hypothesis `hwindow` is the window bound (e.ord7.win) for one
window, with `t = p`. The constant `C` depends on `d`, `cstar`, `R`, `Λ`, `jd` and on the constant of
`hwindow`; it is chosen before `γ`. -/
theorem order_scale_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℕ} (hR : 10 ≤ R) {Λ : ℝ} (hΛ : 0 < Λ) {jd : ℕ}
    (hwindow : ∃ C ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
      ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
      ∀ (w : Window d) (x : Vec d), w.rot = 1 → ∀ hscale : w.scale = l,
      ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2 →
      ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ hI : cube w.centre (w.scale - 2) ⊆ cube 0 m,
      let r₀ : ℝ := 1 - 2 / R
      (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) *
          (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (p / r₀)
            ∂M.P.toMeasure) ^ r₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ s N : ℕ, jd + 6 ≤ s → 2 ≤ N →
        exexistSeq M e' p (s + N) ≤
          ENNReal.ofReal (C ^ p * orderF M e' (p / (1 - 2 / R)) s ^ p) * exexistSeq M e' p N := by
  obtain ⟨Cw, hCw, γ₀, hγ₀, HW⟩ := hwindow
  obtain ⟨γ₁, hγ₁, HL⟩ := scale_limit d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HS⟩ := order_tendsto_structureMax d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HG⟩ := exosc_sum_limit d hd cstar hcstar.1
  obtain ⟨Co, hCo, γ₄, hγ₄, HO⟩ := order_oscillation_sum_uniform d hd cstar hcstar
    (δ := 1 / 4) (by norm_num)
  obtain ⟨γ₅, hγ₅, HB⟩ := orderRoot_bounds d hd cstar hcstar (δ := 1 / 4) (by norm_num)
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = 1 - 2 / R := ⟨_, rfl⟩
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have hr₀ : 4 / 5 ≤ r₀ := by
    have : (2 : ℝ) / R ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR'
    linarith only [this, hr₀def]
  have hr₁ : r₀ ≤ 1 := by
    have : 0 ≤ (2 : ℝ) / R := by positivity
    linarith only [this, hr₀def]
  have hr₀' : 0 < r₀ := by linarith only [hr₀]
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (by omega)
  have hCw₀ : 0 < Cw := zero_lt_one.trans_le hCw
  have hX : 0 < 5 / 4 * Λ := by positivity
  refine ⟨max 1 (d * Cw * (Co * 9 ^ d)), le_max_left ..,
    min (min γ₀ (min γ₁ γ₂)) (min (min γ₃ γ₄) (min γ₅ ((5 / 4 * Λ) ^ (-4 : ℝ)))), by positivity,
    fun γ hγ hle p hp M hM hrot hrd e' he s N hs hN ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₀, hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  rw [← hr₀def] at HW ⊢
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = p / r₀ := ⟨_, rfl⟩
  have hvr : v * r₀ = p := by rw [hv, div_mul_cancel₀ _ hr₀'.ne']
  have hpv : p ≤ v := by rw [hv]; exact le_div_self hp₀.le hr₀' hr₁
  have hv₀ : 0 ≤ v := hp₀.le.trans hpv
  have hg : 0 < γ ^ (-(1 / 2 : ℝ)) := by positivity
  -- the orders of the oscillations are at most `γ ^ (-3 / 4)`
  have hvup : v ≤ γ ^ (-1 + 1 / 4 : ℝ) := by
    have h₁ : v ≤ 5 / 4 * p := by
      rw [hv, div_le_iff₀ hr₀']
      have := mul_le_mul_of_nonneg_left hr₀ hp₀.le
      linarith only [this]
    have h₂ : 5 / 4 * Λ ≤ γ ^ (-(1 / 4) : ℝ) := by
      have h := Real.rpow_le_rpow_of_nonpos hγ hle₆ (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
      rwa [← Real.rpow_mul hX.le, show (-4 : ℝ) * -(1 / 4) = 1 by norm_num, Real.rpow_one] at h
    calc v ≤ 5 / 4 * Λ * γ ^ (-(1 / 2 : ℝ)) := by linarith only [h₁, hp.2]
      _ ≤ γ ^ (-(1 / 4) : ℝ) * γ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h₂ hg.le
      _ = _ := by rw [← Real.rpow_add hγ]; norm_num
  have hpup : p ≤ γ ^ (-1 + 1 / 4 : ℝ) := hpv.trans hvup
  have hvI : v ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + 1 / 4 : ℝ)) := ⟨hp.1.trans hpv, hvup⟩
  obtain ⟨K₁, -, HB⟩ := HB γ hγ hle₅ p ⟨hp.1, hpup⟩
  have hs₂ : 2 ≤ s := by omega
  have := ivlim_neBot
  have hl : -(s : ℤ) + jd + 4 = ((jd + 4 : ℕ) : ℤ) - s := by push_cast; ring
  have hballs (z) (hz : z ∈ cellIndex d 0 s) :
      cube (latticePt (-(s : ℤ)) (exjmain_zs 0 z)) (((jd + 4 : ℕ) : ℤ) - s) ⊆
        Metric.ball (0 : Vec d) (1 / 4) := hl ▸ (scale_window_geometry hs hz).2.2.2.2.1
  -- the windows, and the weights of the points of the lattice
  obtain ⟨c, hc⟩ : ∃ c : Finset (Fin d → ℤ), ∀ z, z ∈ c ↔ z ∈ cellIndex d 0 s :=
    ⟨(finite_cellIndex_window (d := d) (Int.natCast_nonneg s)).toFinset, fun z ↦ by simp⟩
  have hccard : c.card = 3 ^ (d * s) := by
    rw [← Set.ncard_coe_finset, show (c : Set (Fin d → ℤ)) = cellIndex d 0 s from Set.ext hc,
      TwoLevel.ncard_cellIndex_eq_pow (by omega), sub_zero, Int.toNat_natCast]
  have hν (ν : {v : ℝ // 0 < v}) := scale_average { M with nu := ν.1, nu_pos := ν.2 } hs₂ hN e'
    hc (by rw [hccard]; positivity) hp₁ hv₀ hr₀' hr₁ (((jd + 4 : ℕ) : ℤ) - s)
    (ENNReal.ofReal (Cw ^ p) * (Finset.Icc (-((s : ℤ) + N) + 2) (-(s : ℤ))).sup
      (structureFunction { M with nu := ν.1, nu_pos := ν.2 } (-((s : ℤ) + N)) e' e' p)) hballs
    (fun a z hz ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, -, h₆⟩ := scale_window_geometry hs hz
      refine (lintegral_mono fun ω ↦ order_windowCellMoment_le _ he hp₀.le _ h₁
        (by rw [h₂]; omega) h₃ _ ω).trans ?_
      refine (HW γ ⟨hγ, hle₀⟩ p hp { M with nu := ν.1, nu_pos := ν.2 } hM hrot hrd _ e' he 0
        (-(s : ℤ)) (by omega) (by omega) _ _ h₁ h₂ h₄ h₆ (Pi.single a 1) (by simp [vecNorm])
        h₃).trans_eq ?_
      rw [← hv]
      simp only [cubeOscAvg, exjOsc, hl])
  have hw (m : Fin d → ℤ) (hm : m ∈ c.image (exjmain_zs 0)) :
      0 ≤ ((c.filter fun z ↦ exjmain_zs 0 z = m).card : ℝ) / c.card ∧
      ((c.filter fun z ↦ exjmain_zs 0 z = m).card : ℝ) / c.card ≤
        (9 : ℝ) ^ d * (3 : ℝ) ^ (-(s * d : ℤ)) ∧
      cube (latticePt (-(s : ℤ)) m) (((jd + 4 : ℕ) : ℤ) - s) ⊆ Metric.ball (0 : Vec d) (1 / 4) := by
    refine ⟨by positivity, ?_, ?_⟩
    · have h : ((c.filter fun z ↦ exjmain_zs 0 z = m).card : ℝ) ≤ 9 ^ d := by
        have := exjmain_zs_card 0 c m
        rw [zero_add, pow_mul] at this
        exact_mod_cast this
      rw [hccard, zpow_neg, ← div_eq_mul_inv, mul_comm (s : ℤ)]
      push_cast
      rw [← Nat.cast_mul, zpow_natCast]
      gcongr
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hm
      exact hballs z ((hc z).1 hz)
  have hosc (a : Fin d) := HO γ hγ hle₄ v hvI M hM hrot e' (Pi.single a 1) he (by simp [vecNorm])
    (jd + 4) (9 ^ d) (by positivity) s (c.image (exjmain_zs 0)) _ hw
  have hF : 0 ≤ orderF M e' v s := orderSmooth_nonneg orderWeight_pos
    (fun n ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) s
  have hosc' (a : Fin d) := (ENNReal.rpow_le_rpow (hosc a) hr₀'.le).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀'.le)
  have hlimX := HL γ hγ hle₁ M hM hrot e' he p hp₀ ((s : ℤ) + N) (by omega)
  rw [exexistSeq_eq M e' p (n := s + N) _ (by push_cast; rfl)] at hlimX
  have hlimS := HS γ hγ hle₂ M hM hrot e' he p hp.1 (-((s : ℤ) + N)) (-(s : ℤ)) N hN (by ring)
  have hSfin : exexistSeq M e' p N ≠ ⊤ := by
    rw [(HB M hM hrot e' he).1]
    exact ENNReal.ofReal_ne_top
  have hlim := exjmain_limit (A := ENNReal.ofReal ((d : ℝ) ^ (p - 1))) (K := ENNReal.ofReal (Cw ^ p))
    (c := 0) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hlimX hlimS
    (fun a : Fin d ↦ (HG γ hγ hle₃ M hM hrot v hv₀ (jd + 4) (Pi.single a 1) s (c.image (exjmain_zs 0))
      _ fun m hm ↦ ⟨(hw m hm).1, (hw m hm).2.2⟩).ennrpow_const r₀)
    hSfin (fun a ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hosc' a))
    (Eventually.of_forall fun ν ↦ by simpa only [add_zero] using hν ν)
  simp only [add_zero] at hlim
  refine hlim.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦
    mul_le_mul' le_rfl (hosc' a))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    mul_right_comm (ENNReal.ofReal (Cw ^ p)), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  -- the constants
  have h₉ : ((9 : ℝ) ^ d) ^ r₀ ≤ ((9 : ℝ) ^ d) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (hr₁.trans hp₁)
  calc (d : ℝ) ^ (p - 1) * d * (Cw ^ p * (Co ^ v * 9 ^ d * orderF M e' v s ^ v) ^ r₀)
      = (d : ℝ) ^ p * Cw ^ p * (Co ^ p * ((9 : ℝ) ^ d) ^ r₀) * orderF M e' v s ^ p := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hCo.le, ← Real.rpow_mul hF, hvr, Real.rpow_sub_one hd₀.ne',
          div_mul_cancel₀ _ hd₀.ne']
        ring
    _ ≤ (d : ℝ) ^ p * Cw ^ p * (Co ^ p * ((9 : ℝ) ^ d) ^ p) * orderF M e' v s ^ p := by gcongr
    _ = (d * Cw * (Co * 9 ^ d)) ^ p * orderF M e' v s ^ p := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd₀.le hCw₀.le,
          Real.mul_rpow hCo.le (by positivity)]
    _ ≤ _ := by
        rw [← hv]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (le_max_right ..) hp₀.le)
          (by positivity)

end QuenchedIntermittency
