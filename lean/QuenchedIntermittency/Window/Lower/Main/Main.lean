module

public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Lower.Cells.Far
public import QuenchedIntermittency.Window.Lower.Net.Points
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Window.Lower.Main.Local
import QuenchedIntermittency.Window.Lower.Main.Empirical
import QuenchedIntermittency.Window.Lower.Main.Budget
import QuenchedIntermittency.Window.Lower.Main.Depth
import QuenchedIntermittency.Window.Lower.Main.Exceptions
import QuenchedIntermittency.Ext.Window.Growth
import QuenchedIntermittency.Window.Lower.Main.Events
import QuenchedIntermittency.Window.Lower.Main.Growth
import QuenchedIntermittency.Window.Lower.Main.Scale
import QuenchedIntermittency.Window.Lower.Net.Slopes
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # Lower bound in one window

Proposition 6.3, `sections/04-window.tex:64–89`. The full window has scale
`l + 2` and inner cube of scale `l`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- Restrict an estimate at the orders `p ≥ 1` of the range to `p ≥ 2`, for a window constant given explicitly. -/
theorem qiwinlowB_restrict_order {d : ℕ} {cstar κ cwin : ℝ} {P : ℝ → ℝ → ℝ → ℝ → ABKModel d → ℝ → Prop}
    (H : ∃ C₆ cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → P C₆ cwin Cmol γ M p) :
    ∃ C₆ cwin cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → P C₆ cwin Cmol γ M p := by
  obtain ⟨C₆, cflat, hC₆, hw, hw₁, hc, hc₁, H⟩ := H
  refine ⟨C₆, cwin, cflat, hC₆, hw, hw₁, hc, hc₁, fun Cmol hm ↦ ?_⟩
  obtain ⟨γwin, hγ, hγ₁, H⟩ := H Cmol hm
  exact ⟨γwin, hγ, hγ₁, fun γ h₀ h₁ M hM hR p hp ↦ H γ h₀ h₁ M hM hR p (one_le_two.trans hp)⟩

/-- With probability at least `1 - 1/500`, the far-cell moment is bounded below
simultaneously for all unit slopes, at every order `p ≥ 1` of the range. The constant is
`c_d / (32 d² e^{1/2})` of *The multifractal structure*, `06-pressure.tex:158` (iii). -/
theorem qiwinlowB_window_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let cwin : ℝ := qiwinlowA_density d / (32 * (d : ℝ) ^ 2 * Real.exp (1 / 2))
    ∃ C₆ cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ l : ℤ,
    let h := blockLength κ γ
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ (_ : n + kin ≤ l) (hl : n + 2 ≤ l + 2) (uJ : Fin d → ℤ),
      M.P.toMeasure {ω | ¬ ∀ ζ : Vec d, vecNorm ζ = 1 →
        ENNReal.ofReal (cwin ^ p) * structureFn M e' p (l + 2) n hl ≤
          ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p
            (lowFarRegion l 0 uJ) ω ζ)} ≤ ENNReal.ofReal (1 / 500) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro cwin
  obtain ⟨C₅, c₅, hC₅, hc₅, hc₅1, Hmom⟩ := qiwinlowB_local_moments_of_one_le d hd cstar hcstar κ hκ
  let C₆ := max 10 (2 / (d : ℝ) * Real.logb 3 (100 * d * ((d : ℝ) ^ 3 * C₅)))
  have hC₆ : 10 ≤ C₆ := le_max_left _ _
  obtain ⟨Cδ, c₄, C₄, hCδ, hc₄, hc₄1, hC₄, Hmax⟩ := qiwinlowB_maximal_sum_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨cs, hcs, hcs1, Hscale⟩ := qiwinlowB_scale d hd cstar hcstar κ hκ C₆ hC₆
  let ρ := qiwinlowA_density d
  have hρ := qiwinlowA_density_pos d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨a₁, ha₁⟩ := pow_unbounded_of_one_lt (40 * qiwinlowA_radius d : ℝ) (show (1 : ℝ) < 3 by norm_num)
  have hρ1 : ρ ≤ 1 := by
    let m : ℤ := a₁ + 5
    have hm : 0 ≤ m - 5 := by dsimp [m]; omega
    have hb : 40 * qiwinlowA_radius d ≤ 3 ^ (m - 5 - 0).toNat := by
      rw [show (m - 5 - 0).toNat = a₁ by dsimp [m]; omega]
      exact_mod_cast ha₁.le
    have H := qiwinlowA_points_card hd hm hb 0 0
    have hc : (qiwinlowA_points m 0 (0 : Fin d → ℤ) 0).ncard ≤ (lowCellsOf 0 m (0 : Fin d → ℤ)).ncard :=
      Set.ncard_le_ncard (fun _ hz ↦ by
        obtain ⟨_, _, _, hx, _⟩ := qiwinlowA_points_spec hm hz
        exact hx) (lowCellsOf_finite (by omega) _)
    rw [lowCellsOf_ncard (by omega), TwoLevel.ncard_cellIndex_eq_pow (by omega)] at hc
    have hcast : ((3 ^ (d * (m - 0).toNat) : ℕ) : ℝ) = ((3 : ℝ) ^ (m - 0)) ^ d := by
      push_cast
      rw [mul_comm d, pow_mul, ← zpow_natCast (3 : ℝ) (m - 0).toNat, Int.toNat_of_nonneg (by omega)]
    have hc' := (Nat.cast_le (α := ℝ)).2 hc
    rw [hcast] at hc'
    exact le_of_mul_le_mul_right ((H.trans hc').trans_eq (one_mul _).symm) (by positivity)
  have hw : 0 < cwin := div_pos hρ (by positivity)
  have hw1 : cwin ≤ 1 := (div_le_one (by positivity)).2 <| hρ1.trans <|
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd1))
      (Real.one_le_exp_iff.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  obtain ⟨N, hNunit, hNet⟩ := qiwinlowA_exists_net d (show 0 < cwin / (1250 * (d : ℝ) ^ 2) by positivity)
  let η : ℝ := (4000 * (max 1 N.card : ℕ))⁻¹
  have hη : 0 < η := by positivity
  have hN1 : (1 : ℝ) ≤ (max 1 N.card : ℕ) := by exact_mod_cast le_max_left 1 N.card
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (by change 1 ≤ 4000 * (↑(max 1 N.card) : ℝ); linarith only [hN1])
  obtain ⟨t, C, ht, hC, Hlocal⟩ := qiwinlowB_local_comparison_of_one_le hd hcstar.1 (zero_lt_one.trans_le hCδ)
  let ε := min t (8 * (d : ℝ) ^ 2 * C * (d / η) * C₄)⁻¹
  have hε : 0 < ε := lt_min ht (by positivity)
  have hεsmall : C * ε * (d / η * C₄) ≤ (8 * (d : ℝ) ^ 2)⁻¹ := by
    calc _ ≤ C * (8 * (d : ℝ) ^ 2 * C * (d / η) * C₄)⁻¹ * (d / η * C₄) := by
          gcongr
          exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨ε₀, δcnt, CX, γL, HL, hε₀, hδcnt, hCX, hγL, hHL, Hlocal⟩ :=
    Hlocal ε hε (min_le_left _ _)
  obtain ⟨ct, Jt, γt, hct, hJt, hγt, Htail⟩ :=
    qiwinlowB_localGood_tail_of_one_le d hd hcstar hκ (C₆ := C₆) (by linarith only [hC₆]) hε hε₀ hδcnt hCX
  obtain ⟨γE, hγE, Herr⟩ := qiwinlowB_error_tail d hcstar.1 hε
  obtain ⟨HD, Hdiscard⟩ := qiwinlowB_discard_budget
    (D := (d : ℝ) ^ 2 * C₅) (c := ct / 2) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC₅) hJt (half_pos hct) hη
  obtain ⟨a₀, ha₀⟩ := pow_unbounded_of_one_lt (4 * ρ⁻¹ / η) (show (1 : ℝ) < 3 by norm_num)
  have hb : 0 < Real.log 2 / (1 + |Real.log η|) := by positivity
  obtain ⟨γH, hγH, -, Hlength⟩ := Range.exists_block_length_threshold hκ.1
    (max (a₀ + a₁ + 8 : ℝ) (max HL HD)) (a := 3 / 4) (by norm_num) 0 hb
  refine ⟨C₆, min c₅ (min c₄ cs), hC₆, hw, hw1, lt_min hc₅ (lt_min hc₄ hcs),
    (min_le_left _ _).trans hc₅1, fun Cmol hm ↦ ?_⟩
  obtain ⟨γ₅, hγ₅, hγ₅1, Hmom⟩ := Hmom Cmol hm
  obtain ⟨γ₄, hγ₄, -, Hmax⟩ := Hmax Cmol hm
  obtain ⟨γs, hγs, -, Hscale⟩ := Hscale Cmol hm
  obtain ⟨γg, hγg, Hgrow⟩ := qwindow_forward_le_two d hd hcstar hκ (C₆ := C₆) (by linarith only [hC₆]) Cmol
  refine ⟨min γ₅ (min γ₄ (min γs (min γL (min γt (min γE (min γH γg)))))),
    lt_min hγ₅ (lt_min hγ₄ (lt_min hγs (lt_min hγL (lt_min hγt (lt_min hγE (lt_min hγH hγg.1)))))),
    (min_le_left _ _).trans hγ₅1, ?_⟩
  intro γ hγ hsmall M hM hR p hp hpmax n hmol e' he' l h kin hdepth hl uJ
  simp only [le_min_iff] at hsmall
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hγ₅', hγ₄', hγs', hγL', hγt', hγE', hγH', hγg'⟩ := hsmall
  have hpow0 := Real.rpow_nonneg (x := γ * (blockLength κ γ : ℝ)) (mul_nonneg hγ.le (Int.cast_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))))) (-(1 / 2 : ℝ))
  have hp₅ := hpmax.trans (mul_le_mul_of_nonneg_right (min_le_left c₅ (min c₄ cs)) hpow0)
  have hp₄ := hpmax.trans (mul_le_mul_of_nonneg_right ((min_le_right c₅ _).trans (min_le_left c₄ cs)) hpow0)
  have hps := hpmax.trans (mul_le_mul_of_nonneg_right ((min_le_right c₅ _).trans (min_le_right c₄ cs)) hpow0)
  have hhcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhreal : (h.toNat : ℝ) = (h : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hh, hγpow⟩ := Hlength γ hγ hγH' h.toNat hhcast
  rw [hhreal] at hh
  simp only [Real.rpow_zero, mul_one] at hγpow
  have hh' := (le_max_left _ _).trans hh
  have hhZ : (a₀ : ℤ) + a₁ + 8 ≤ h := by exact_mod_cast hh'
  have hh0 : 0 < h := by omega
  let K : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉
  let lp := l - K * h
  have hK : 2 ≤ K := le_max_left _ _
  have hgap : 2 * h ≤ K * h := mul_le_mul_of_nonneg_right hK hh0.le
  have hnlp : n ≤ lp := by change n + (K * h + 2) ≤ l at hdepth; dsimp [lp]; omega
  have hlp : lp ≤ l - 5 := by dsimp [lp]; omega
  have hnl : n + 5 ≤ l := by omega
  have hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat := by
    have hna : a₁ ≤ (l - 5 - lp).toNat := by dsimp [lp]; omega
    exact_mod_cast ha₁.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hna)
  let V := qiwinlowA_points l lp (0 : Fin d → ℤ) uJ
  let : Fintype V := (qiwinlowA_points_finite hlp 0 uJ).fintype
  have hVcard : 0 < V.ncard := by
    exact_mod_cast (mul_pos hρ (by positivity)).trans_le (qiwinlowA_points_card hd hlp hbig 0 uJ)
  let : Nonempty V := Set.nonempty_coe_sort.2 ((Set.ncard_pos (qiwinlowA_points_finite hlp 0 uJ)).1 hVcard)
  have hcard : Fintype.card V = V.ncard := (Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq V)
  let W (j : V) := lowWindow (lp + 5) j.1
  have hW (j : V) : (W j).scale = lp + 2 := by change lp + 5 - 3 = lp + 2; omega
  let S := structureFn M e' p (l + 2) n hl
  let T := structureFn M e' p (lp + 2) n (by omega)
  have hlow : n + 2 ≤ l + 2 - K * h := by dsimp [lp] at hnlp; omega
  have hs : structureFn M e' p (l + 2) n hl ≤
      ENNReal.ofReal (Real.exp (p / 2)) * structureFn M e' p (l + 2 - K * h) n hlow := by
    rcases le_total p 2 with h₂ | h₂
    · exact Hgrow γ hγ hγg' p hp h₂ M hM hR n hmol e' he' (l + 2) hlow hl
    · exact Hscale γ hγ hγs' M hM hR p h₂ hps n hmol e' he' (l + 2) hlow hl
  have hs : S ≤ ENNReal.ofReal (Real.exp (p / 2)) * T := by
    have heq : l + 2 - K * h = lp + 2 := by dsimp [lp]; ring
    have H (m : ℤ) (hm : n + 2 ≤ m) (he : m = lp + 2) :
        structureFn M e' p m n hm = T := by subst m; rfl
    rw [H _ _ heq] at hs
    exact hs
  have hη0 : ENNReal.ofReal η ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hη
  have hhL : HL ≤ (h.toNat : ℝ) := hhreal.symm ▸ (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hhD : HD ≤ (h : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hB₂num : 4 * ρ⁻¹ * (3 : ℝ) ^ (-((d : ℤ) * h)) ≤ η := by
    have ha : (a₀ : ℤ) ≤ (d : ℤ) * h :=
      (show (a₀ : ℤ) ≤ h by omega).trans (le_mul_of_one_le_left hh0.le (by exact_mod_cast (show 1 ≤ d by omega)))
    have hpow : 4 * ρ⁻¹ / η ≤ (3 : ℝ) ^ ((d : ℤ) * h) := ha₀.le.trans (by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) ha)
    rw [zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hη).1 hpow |>.trans_eq (mul_comm _ _)
  let B₁ := {ω | ε < homogErrorS (1 / 16) 1 (latticePt l (0 : Fin d → ℤ)) (l + 2)
    (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2))}
  have hB₁ : M.P.toMeasure B₁ ≤ ENNReal.ofReal η := by
    refine (Herr γ hγ hγE' M hM hR _ _).trans (ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le hη).1 ?_))
    have hg : (1 + |Real.log η|) ≤ Real.log 2 * γ ^ (-3 / 4 : ℝ) := by
      rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring, Real.rpow_neg hγ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 1 + |Real.log η|)).1 hγpow
    linarith only [hg, neg_le_abs (Real.log η)]
  let Y (ω : ℤ → ShellField d) (ζ : Vec d) :=
    lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ
  have hnet : M.P.toMeasure {ω | ¬ ∀ ζ : Vec d, vecNorm ζ = 1 →
      ENNReal.ofReal (cwin ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} ≤ ENNReal.ofReal (1 / 1000) +
        ∑ ζ ∈ N, M.P.toMeasure {ω | ¬ ENNReal.ofReal ((2 * cwin) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} := by
    rcases le_total p 2 with h₂ | h₂
    · exact qiwinlowA_reduce_to_net_le_two d hd cstar γ hcstar M hM hR n l hnl p hp h₂ e' he' uJ cwin hw N hNet
    · refine qiwinlowA_reduce_to_net d hd cstar γ hcstar M hM hR n l hnl p h₂ e' he' uJ cwin hw N
        fun ζ hζ ↦ (hNet ζ hζ).imp fun _ H ↦ ⟨H.1, H.2.trans (div_le_div_of_nonneg_left hw.le (by positivity) ?_)⟩
      have hsq : Real.sqrt d ≤ (d : ℝ) ^ 2 :=
        Real.sqrt_le_iff.2 ⟨by positivity, by
          rw [← pow_mul]; exact le_self_pow₀ hd1 (by norm_num)⟩
      nlinarith only [hsq, Real.sqrt_nonneg (d : ℝ)]
  refine hnet.trans ?_
  have hgoal : ∀ ζ ∈ N, M.P.toMeasure {ω | ¬ ENNReal.ofReal ((2 * cwin) ^ p) * S ≤
      ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ)} ≤
        ENNReal.ofReal (4 * η) := by
    intro ζ hζ
    obtain ⟨hT, hmean, hmoment, Hcheb⟩ :=
      Hmom γ hγ hγ₅' M hM hR p hp hp₅ n hmol lp hnlp e' ζ he' (hNunit ζ hζ)
    dsimp only at hT hmean hmoment Hcheb
    let a := ∫ ω, spatialAvg M p (lp + 2) n (by omega) ζ ω ∂M.P.toMeasure
    let Z (j : V) ω := lowCellMoment M.nu_pos (lp + 2) (latticePt lp j.1) n p
      (cube (latticePt lp j.1) lp) ω ζ
    let L (j : V) := qiwinlowB_localGood M γ ε ε₀ δcnt CX h.toNat (l + 2) (W j)
    let F (j : V) ω := ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) (W j) ω
    let B₂ := {ω | (∑ j, Z j ω) / Fintype.card V < a / 2}
    let B₃ := {ω | a / 4 < (∑ j, ((L j)ᶜ).indicator (Z j) ω) / Fintype.card V}
    let B₄ := {ω | (d : ℝ≥0∞) * ENNReal.ofReal (C₄ ^ p) * T / ENNReal.ofReal η <
      (∑ j, F j ω) / Fintype.card V}
    have hB₂ : M.P.toMeasure B₂ ≤ ENNReal.ofReal η := by
      have H := Hcheb l hlp hbig 0 uJ
      change M.P.toMeasure {ω | cellAvg V (fun j ↦ Z j ω) < a / 2} ≤ _ at H
      simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at H
      exact H.trans (ENNReal.ofReal_le_ofReal ((qiwinlowB_depth_card_of_nonneg hd (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC₅) hp₀.le hh0 l 0 uJ hlp hbig).trans hB₂num))
    have hZ (j : V) (ω) : 0 ≤ Z j ω :=
      div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
    have ha : 0 < a := (mul_pos (by positivity) hT).trans_le hmean
    have hB₃ : M.P.toMeasure B₃ ≤ ENNReal.ofReal η := by
      have H := qiwinlowB_prob_discarded_average_gt_quarter (fun j ↦ (L j)ᶜ) ha
        (show 0 ≤ C₅ ^ p * T.toReal ^ 2 by positivity)
        (show 0 ≤ Jt * Real.exp (-(ct * h * p)) by positivity)
        (fun j ↦ (hmoment j.1).1) hZ (fun j ↦ (hmoment j.1).2.2)
        (fun j ↦ Htail γ hγ hγt' M hM hR hc₅ hc₅1 hp hp₅ (l + 2) (W j) rfl
          (by rw [hW]; change lp + 2 = l + 2 - K * h; dsimp [lp]; ring))
      have hD := Hdiscard h (2 * p) hhD (by linarith only [hp])
      rw [show ct / 2 * h * (2 * p) = ct * h * p by ring, mul_div_cancel_left₀ p two_ne_zero] at hD
      refine H.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hD))
      rw [Real.sqrt_mul (Real.rpow_nonneg (by positivity) _), Real.sqrt_sq hT.le]
      refine (div_le_iff₀ ha).2 ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean (by positivity))
      have hroot : Real.sqrt (C₅ ^ p) ≤ C₅ ^ p :=
        Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ (Real.one_le_rpow hC₅ hp₀.le) two_ne_zero⟩
      have hd' : ((d : ℝ) ^ 2 * C₅) ^ p * (d : ℝ) ^ (-(2 * p)) = C₅ ^ p := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (d : ℝ) 2,
          ← Real.rpow_mul (by positivity), mul_right_comm, ← Real.rpow_add (zero_lt_one.trans_le hd1)]
        simp only [Nat.cast_ofNat, add_neg_cancel, Real.rpow_zero, one_mul]
      change 4 * (Real.sqrt (C₅ ^ p) * T.toReal) * _ ≤
        4 * ((d : ℝ) ^ 2 * C₅) ^ p * Real.sqrt (Jt * Real.exp (-(ct * h * p))) *
          ((d : ℝ) ^ (-(2 * p)) * T.toReal)
      calc _ ≤ 4 * (C₅ ^ p * T.toReal) * Real.sqrt (Jt * Real.exp (-(ct * h * p))) := by gcongr
        _ = _ := by rw [← hd']; ring
    have hB₄ : M.P.toMeasure B₄ ≤ ENNReal.ofReal η :=
      (Hmax γ hγ hγ₄' M hM hR p hp hp₄ n hmol e' he' (lp + 2) (by omega) (l + 2) (by omega)).2
        V W hW hη0 ENNReal.ofReal_ne_top
    have hTtop : T ≠ ⊤ := fun ht ↦ by simp [ht, T] at hT
    refine (measure_mono (t := B₁ ∪ B₂ ∪ B₃ ∪ B₄) ?_).trans
      (((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add hB₁ hB₂)) hB₃)) hB₄)).trans_eq ?_)
    · intro ω hω
      by_contra hb
      simp only [Set.mem_union, not_or] at hb
      apply hω
      have ht₁ : homogErrorS (1 / 16) 1 (latticePt l (0 : Fin d → ℤ)) (l + 2)
          (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2)) ≤ ε := le_of_not_gt hb.1.1.1
      have ht₂ : a / 2 ≤ (∑ j, Z j ω) / Fintype.card V := le_of_not_gt hb.1.1.2
      have ht₃ : (∑ j, ((L j)ᶜ).indicator (Z j) ω) / Fintype.card V ≤ a / 4 := le_of_not_gt hb.1.2
      have ht₄ : (∑ j, F j ω) / (Fintype.card V : ℝ≥0∞) ≤
          (d : ℝ≥0∞) * ENNReal.ofReal (C₄ ^ p) * T / ENNReal.ofReal η := le_of_not_gt hb.2
      let U (j : V) := lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p
        (cube (latticePt lp j.1) lp) ω ζ
      have hgeom := qiwinlowA_average hd hnlp hlp hbig 0 uJ
        (fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l 0) (cube (latticePt n y) n) ω) ζ) ^ p)
        (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
      rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard] at hgeom
      have hinv : 0 ≤ 1 / p := by positivity
      have hinv₁ : 1 / p ≤ 1 := (div_le_one hp₀).2 hp
      have key := qiwinlowB_empirical_readout_of_roots (b := (8 * (d : ℝ) ^ 2)⁻¹) hd1 hp hρ hρ.le (by positivity)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _) hC₄ (by positivity : 0 ≤ C * ε) hη hTtop
        ((Real.rpow_one ρ).ge.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hinv₁))
        (by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            show -(2 * p) * (1 / p) = -((2 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          have h₄ := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4⁻¹) (by norm_num) hinv₁
          rw [Real.rpow_one] at h₄
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ (by positivity))
          rw [mul_inv]; ring)
        (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ C₄),
            mul_one_div_cancel hp₀.ne', Real.rpow_one]
          have hk : 1 ≤ (d : ℝ) / η := (le_div_iff₀ hη).2 (by simpa only [one_mul] using hη1.trans hd1)
          have h₁ := Real.rpow_le_rpow_of_exponent_le hk hinv₁
          rw [Real.rpow_one] at h₁
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity))
            (by positivity)).trans hεsmall)
        hs {j | ω ∈ L j} (fun j ↦ Z j ω) U (fun j ↦ F j ω)
        (fun j ↦ hZ j ω) (fun _ ↦ div_nonneg
          (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _))
        hmean ht₂
        (by classical
            convert ht₃ using 2
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : ω ∈ L j <;> simp [hj, Set.indicator])
        (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]; exact ht₄) hgeom
        (fun j hj hF ↦ Hlocal M hM hγ hγL' hhL hnlp hlp j.2 ω hp ζ (hNunit ζ hζ) ht₁ hj hF)
      refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp₀.le)) le_rfl) key
      rw [Real.exp_neg, show ρ * (8 * (d : ℝ) ^ 2)⁻¹ * (Real.exp (1 / 2))⁻¹ = 4 * cwin by
        dsimp only [cwin, ρ]; field_simp; norm_num]
      linarith only [hw]
    · rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (add_nonneg hη.le hη.le) hη.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hη.le hη.le) hη.le) hη.le]
      congr 1
      ring
  refine (add_le_add le_rfl (Finset.sum_le_sum hgoal)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hη.le))]
  apply ENNReal.ofReal_le_ofReal
  have hhη : (N.card : ℝ) * (4 * η) ≤ 1 / 1000 := by
    dsimp only [η]
    have hN' : (N.card : ℝ) ≤ (max 1 N.card : ℕ) := by exact_mod_cast le_max_right 1 N.card
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 4000 * ((max 1 N.card : ℕ) : ℝ))]
    linarith only [hN']
  linarith only [hhη]

/-- With probability at least `1 - 1/500`, the far-cell moment is bounded below
simultaneously for all unit slopes. -/
theorem qiwinlowB_window (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C₆ cwin cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γwin → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ l : ℤ,
    let h := blockLength κ γ
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ (_ : n + kin ≤ l) (hl : n + 2 ≤ l + 2) (uJ : Fin d → ℤ),
      M.P.toMeasure {ω | ¬ ∀ ζ : Vec d, vecNorm ζ = 1 →
        ENNReal.ofReal (cwin ^ p) * structureFn M e' p (l + 2) n hl ≤
          ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p
            (lowFarRegion l 0 uJ) ω ζ)} ≤ ENNReal.ofReal (1 / 500) := by
  let : NeZero d := ⟨by omega⟩
  exact qiwinlowB_restrict_order (qiwinlowB_window_of_one_le d hd cstar hcstar κ hκ)

end QuenchedIntermittency.Window
