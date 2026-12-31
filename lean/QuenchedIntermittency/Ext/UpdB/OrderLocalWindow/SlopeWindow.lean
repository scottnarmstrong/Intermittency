module

public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Thresholds
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Lower.Cells.Far
public import QuenchedIntermittency.Window.Lower.Net.Points
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Corollaries.LLN.Facts
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Averages
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.FlatMean
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.PointCover
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeBound
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeMean
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeTests
import QuenchedIntermittency.Window.Lower.Main.Maximal

/-! # The lower window bound for one slope, from local variables

`sections/12-order.tex:513` (Step 8.4, "The conclusion"). The local variables `Z z` are nonnegative, at most the
average over the cells of the local window at `z`, and measurable with respect to the shells of the local window; they
have a common mean `a` which is at least `d ^ (-p/2) 𝒮' / 2`, and second moments at most `2 C₅ ^ p 𝒮' ^ 2`, where `𝒮'`
is the structure function of the local window. In case (a) of Step 8 they are the averages, in case (b) the truncated
averages. No molecular condition at the bottom scale is used: the molecular ratio is small at a scale `J₀` below the
local windows. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Window
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The number of localization points. -/
private theorem card_points_ge [NeZero d] (hd : 2 ≤ d) {lp m l : ℤ} (hml : m ≤ l - 5)
    (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - m).toNat) {ρ : ℝ}
    (hρ : ρ ≤ qiwinlowA_density d * (((3 : ℝ) ^ (m - lp)) ^ d)⁻¹) (uJ : Fin d → ℤ)
    [Fintype (qiwinlowA_points l m 0 uJ)] :
    ρ * ((3 : ℝ) ^ (l - lp)) ^ d ≤ Fintype.card (qiwinlowA_points l m 0 uJ) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine le_trans ?_ (qiwinlowA_points_card hd hml hbig 0 uJ)
  refine (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_eq ?_
  rw [mul_assoc, ← inv_pow, ← mul_pow, ← zpow_neg, ← zpow_add₀ (by norm_num)]
  congr 3
  omega

/-- The union bound for three exceptional events. -/
private theorem measure_not_le_three_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η : ℝ} (hη : 0 ≤ η)
    {f g f' g' : Ω → ℝ} {f'' : ℝ≥0∞} {g'' : Ω → ℝ≥0∞} {A : Ω → Prop} (h₂ : P {ω | f ω < g ω} ≤ ENNReal.ofReal η)
    (h₃ : P {ω | f' ω < g' ω} ≤ ENNReal.ofReal η) (h₄ : P {ω | f'' < g'' ω} ≤ ENNReal.ofReal η)
    (h : ∀ ω, g ω ≤ f ω → g' ω ≤ f' ω → g'' ω ≤ f'' → A ω) : P {ω | ¬ A ω} ≤ ENNReal.ofReal (3 * η) := by
  refine (measure_mono fun ω hω ↦ ?_).trans (((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h₂ h₃)) h₄)).trans_eq ?_)
  · by_contra hbad
    simp only [Set.mem_union, not_or] at hbad
    exact hω (h ω (le_of_not_gt hbad.1.1) (le_of_not_gt hbad.1.2) (le_of_not_gt hbad.2))
  · rw [← ENNReal.ofReal_add hη hη, ← ENNReal.ofReal_add (by positivity) hη]
    congr 1
    ring

/-- The cube of a localization point lies in the full window. -/
private theorem cube_point_subset {m l : ℤ} (hml : m ≤ l - 5) {uJ z : Fin d → ℤ}
    (hz : z ∈ qiwinlowA_points l m 0 uJ) : cube (latticePt m z) m ⊆ cube 0 (l + 2) := by
  obtain ⟨_, _, _, _, h⟩ := qiwinlowA_points_spec hml hz
  rw [latticePt_zero] at h
  exact (TwoLevel.chainA_cube_subset _ (by omega)).trans h

/-- The average over the localization points of the probability that the slope sum exceeds `θ`. -/
private theorem exists_slope_prob_le [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1) {Cf KB θ : ℝ} (hCf : 1 ≤ Cf) (hKB : 0 ≤ KB) (hθ : 0 < θ) :
    ∃ Cs γ₀ : ℝ, 0 < Cs ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ lp m l : ℤ, lp ≤ m → m ≤ l - 5 →
      40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - m).toNat → lp + 2 ≤ m →
      Real.sqrt γ * ((l - lp : ℤ) : ℝ) ≤ KB →
      molecularRatio M.nu γ cstar (lp - slopeDepth γ) ≤ 1 / blockLength κ γ →
      ∀ ζ : Vec d, vecNorm ζ = 1 →
      (∀ (k : ℤ) (hk : k + 2 ≤ l + 2), structureFn M ζ 2 (l + 2) k hk ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ (Cf * Real.sqrt γ * ((l + 2 - k : ℤ) : ℝ)))) →
      ∀ (uJ : Fin d → ℤ) [Fintype (qiwinlowA_points l m 0 uJ)],
        (∑ j : qiwinlowA_points l m 0 uJ, M.P.toMeasure {ω | ENNReal.ofReal θ < slopeSum M (l + 2) m ζ j.1 ω}) /
          (Fintype.card (qiwinlowA_points l m 0 uJ) : ℝ≥0∞) ≤ ENNReal.ofReal (Cs * Real.sqrt γ) := by
  obtain ⟨Cs, γ₃, hCs, hγ₃, Hslope⟩ := exists_slope_le d hd cstar hcstar κ hκ hCf (add_nonneg hKB zero_le_one)
  obtain ⟨γ₄, hγ₄, Hdepth⟩ := exists_slopeDepth_bounds
  refine ⟨Cs / θ, min γ₃ γ₄, by positivity, lt_min hγ₃ hγ₄, ?_⟩
  intro γ hγ hle M hM hR lp m l hlm hml hbig hlm₂ hdepth hmol ζ hζ hfloor uJ hfin
  obtain ⟨hJ0, hJγ, hJ1⟩ := Hdepth γ hγ (hle.trans (min_le_right _ _))
  have h₀ := average_prob_gt_le (P := M.P.toMeasure) (X := fun (j : qiwinlowA_points l m 0 uJ) ↦
    slopeSum M (l + 2) m ζ j.1) (fun j ↦ aemeasurable_slopeSum M j.1 (cube_point_subset hml j.2) ζ)
    (ENNReal.ofReal_pos.2 hθ).ne' ENNReal.ofReal_ne_top
  refine h₀.trans ?_
  rw [show Cs / θ * Real.sqrt γ = Cs * Real.sqrt γ / θ by ring, ENNReal.ofReal_div_of_pos hθ]
  refine ENNReal.div_le_div_right (Hslope γ hγ (hle.trans (min_le_left _ _)) M hM hR l m (slopeDepth γ) hJ0 hml
    hbig ?_ hJγ ((Corollaries.LLN.molecularRatio_anti hγ hcstar.1 (by omega)).trans hmol) ζ hζ hfloor uJ) _
  have h : ((l + 2 - m + slopeDepth γ : ℤ) : ℝ) ≤ ((l - lp : ℤ) : ℝ) + slopeDepth γ := by
    exact_mod_cast (show l + 2 - m + slopeDepth γ ≤ l - lp + slopeDepth γ by omega)
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg γ)
  linarith only [h', hdepth, hJ1]

/-- **The lower window bound for one slope.** The constant `cw` depends only on `d`, `cstar` and `κ`. The jump
of the structure function between the local and the full window is at most `Cj ^ p`, the second moment of the
local variables at most `2 C₅ ^ p 𝒮' ^ 2`, and `Cf` is the constant of the floor at the order two. -/
theorem exists_slope_window_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cw : ℝ, 0 < cw ∧ cw ≤ 1 ∧ ∀ Cj C₅ Cf KB Λ η : ℝ, 1 ≤ Cj → 1 ≤ C₅ → 1 ≤ Cf → 0 ≤ KB → 0 < η → η ≤ 1 →
    ∃ (X : ℝ) (G : ℕ) (γ₀ : ℝ), 0 < X ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ Λ * γ ^ (-(1 / 2 : ℝ)) → ∀ (n lp l : ℤ) (hn : n ≤ lp) (hl : lp + G ≤ l),
      X * (d * C₅) ^ p ≤ ((3 : ℝ) ^ (l - lp)) ^ d → Real.sqrt γ * ((l - lp : ℤ) : ℝ) ≤ KB →
      molecularRatio M.nu γ cstar (lp - slopeDepth γ) ≤ 1 / blockLength κ γ →
      ∀ e' : Vec d, vecNorm e' = 1 →
      let T := structureFn M e' p (lp + 2) n (by omega)
      T ≠ 0 → T ≠ ⊤ →
      structureFn M e' p (l + 2) n (by omega) ≤ ENNReal.ofReal (Cj ^ p) * T →
      (∀ (k : ℤ) (hk : n + 2 ≤ k), k ≤ lp + 2 → structureFn M e' p k n hk ≤ 2 * T) →
      ∀ ζ : Vec d, vecNorm ζ = 1 →
      (∀ (k : ℤ) (hk : k + 2 ≤ l + 2), structureFn M ζ 2 (l + 2) k hk ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ (Cf * Real.sqrt γ * ((l + 2 - k : ℤ) : ℝ)))) →
      ∀ (Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) (a : ℝ),
      (∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) →
      (∀ z ω, 0 ≤ Z z ω) →
      (∀ z ω, Z z ω ≤ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ) →
      (∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ∂M.P.toMeasure = ENNReal.ofReal a) →
      (d : ℝ) ^ (-p / 2) / 2 * T.toReal ≤ a →
      (∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C₅ ^ p * T.toReal ^ 2)) →
      ∀ uJ : Fin d → ℤ, M.P.toMeasure {ω | ¬ ENNReal.ofReal ((cw * Cj⁻¹) ^ p) *
          structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ)} ≤
          ENNReal.ofReal (3 * η) := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd1
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (1 + 2 * Real.sqrt d) (show (1 : ℝ) < 3 by norm_num)
  obtain ⟨jd, hjdef⟩ : ∃ jd, jd = j₀ + 2 := ⟨_, rfl⟩
  have hjd : 1 + 2 * Real.sqrt d ≤ (3 : ℝ) ^ jd :=
    hj₀.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = qiwinlowA_density d * (((3 : ℝ) ^ ((jd : ℤ) + 6)) ^ d)⁻¹ := ⟨_, rfl⟩
  have hρ₀0 : 0 < ρ₀ := hρ₀ ▸ mul_pos (qiwinlowA_density_pos d) (by positivity)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min 1 ρ₀ := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ lt_min one_pos hρ₀0
  have hρ1 : ρ ≤ 1 := hρdef ▸ min_le_left _ _
  have hρρ₀ : ρ ≤ ρ₀ := hρdef ▸ min_le_right _ _
  have hb1 : (8 * Real.sqrt d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hsd])
  refine ⟨ρ * (8 * Real.sqrt d)⁻¹, by positivity,
    (mul_le_of_le_one_right hρ.le hb1).trans hρ1, ?_⟩
  intro Cj C₅ Cf KB Λ η hCj hC₅ hCf hKB hη hη1
  obtain ⟨C₄, Cδ, hC₄, hCδ, Hflat⟩ := exists_flatObservable_mean_le d hd hcstar κ hκ
  obtain ⟨γ₁, hγ₁, Hflat⟩ := Hflat Λ
  obtain ⟨Cr, hCr, Hcover⟩ := exists_point_cover d hd hcstar.1 (by omega : 2 ≤ jd) hjd (zero_lt_one.trans_le hCδ)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 4) ((8 * Real.sqrt d)⁻¹ / (Real.sqrt d * (Cr + 1) * (d / η * C₄))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (by norm_num) (by positivity)
  have hεs : Real.sqrt d * (Cr + 1) * ε * (d / η * C₄) ≤ (8 * Real.sqrt d)⁻¹ := by
    have h : ε ≤ (8 * Real.sqrt d)⁻¹ / (Real.sqrt d * (Cr + 1) * (d / η * C₄)) := hε ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  obtain ⟨θ, c, K, γ₂, H, hθ, hc, hK, hγ₂, Hcover⟩ := Hcover ε hε0 (hε ▸ min_le_left _ _)
  obtain ⟨Cs, γ₃, hCs, hγ₃, Hslope⟩ := exists_slope_prob_le hd hcstar hκ hCf hKB hθ
  obtain ⟨γ₅, hγ₅, Hrare⟩ := exists_rare_factor_le (Λ := Λ) (one_le_mul_of_one_le_of_one_le hd1 hC₅) hc hK
    (show 0 < η / 32 by positivity)
  obtain ⟨r₀, hr₀⟩ := pow_unbounded_of_one_lt (40 * qiwinlowA_radius d : ℝ) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨32 / (ρ * η), jd + 11 + r₀, min (min γ₁ γ₂) (min γ₃ (min γ₅ ((η / (8 * Cs)) ^ 2))),
    by positivity, by positivity, ?_⟩
  intro γ hγ hsmall M hM hR p hp hpΛ n lp l hn hl hcount hdepth hmol e' he' T hT0 hTtop hjump hmax ζ hζ hfloor
    Z a hZm hZ0 hZle hmean ha hsecond uJ
  simp only [le_min_iff] at hsmall
  obtain ⟨⟨h₁, h₂⟩, h₃, h₅, h₆⟩ := hsmall
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 ≤ p := by linarith only [hp]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = lp + 2 + jd + 4 := ⟨_, rfl⟩
  have hml : m ≤ l - 5 := by push_cast at hl; omega
  have hlm : lp ≤ m := by omega
  have hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - m).toNat := by
    have h : r₀ ≤ (l - 5 - m).toNat := by push_cast at hl; omega
    exact_mod_cast hr₀.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h)
  have hρm : ρ ≤ qiwinlowA_density d * (((3 : ℝ) ^ (m - lp)) ^ d)⁻¹ := by
    rw [show m - lp = (jd : ℤ) + 6 by omega, ← hρ₀]
    exact hρρ₀
  let : Fintype (qiwinlowA_points l m 0 uJ) := (qiwinlowA_points_finite hml 0 uJ).fintype
  have hcard := card_points_ge hd hml hbig hρm uJ
  let : Nonempty (qiwinlowA_points l m 0 uJ) := Fintype.card_pos_iff.1 (by
    exact_mod_cast (show (0 : ℝ) < ρ * ((3 : ℝ) ^ (l - lp)) ^ d by positivity).trans_le hcard)
  have hτ : 0 < T.toReal := ENNReal.toReal_pos hT0 hTtop
  have hB₂ := prob_local_average_lt_half_le (by omega) M hM.2.2 hlm uJ hZm hZ0 hmean (zero_lt_one.trans_le hC₅) hτ ha
    hsecond hη (X := 32 / η) (by positivity) (by field_simp; exact le_rfl)
    (le_trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hcount hρ.le)) hcard)
  have hN (j : qiwinlowA_points l m 0 uJ) := Hcover γ hγ h₂ M hM hR ⌈H⌉₊ (Nat.le_ceil H) n lp m l hn hm hml uJ j.1
    j.2 p hp1 ζ hζ (fun ω ↦ ENNReal.ofReal (Z (dcScale lp m j.1) ω)) (hZm _).ennreal_ofReal
  choose N hNm hNgood hNbad using hN
  have hB₃ := prob_discarded_average_le (fun j ↦ aemeasurable_of_sigmaLE M (hZm (dcScale lp m j.1))) (fun j ↦ hZ0 _)
    hNm hd1 hC₅ hp0.le hτ ha (fun j ↦ hmean _) (fun j ↦ hsecond _)
    (Hslope γ hγ h₃ M hM hR lp m l hlm hml hbig (by omega) hdepth hmol ζ hζ hfloor uJ) (by positivity)
    (show Cs * Real.sqrt γ ≤ η / 8 by
      have h := Real.sqrt_le_iff.2 ⟨(by positivity : 0 ≤ η / (8 * Cs)), h₆⟩
      rw [le_div_iff₀ (by positivity)] at h
      linarith only [h])
    (by positivity) (Hrare γ hγ h₅ p hpΛ) hNbad
  have hB₄ := qiwinlowB_maximal_sum_tail M Cδ hp0.le (by omega : n + 2 ≤ lp + 2) (top := l + 2)
    (Hflat γ hγ h₁ M hM hR p hp hpΛ n (lp + 2) (l + 2) (by omega) (by omega) e' he' T hmax)
    (qiwinlowA_points l m 0 uJ) (fun j ↦ lowWindow (lp + 5) (dcScale lp m j.1))
    (fun j ↦ by change lp + 5 - 3 = lp + 2; omega) (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top
  refine measure_not_le_three_mul hη.le hB₂ hB₃ hB₄ fun ω ht₂ ht₃ ht₄ ↦ ?_
  exact far_readout_of_tests hd M hn hlm hml hbig uJ hρ hρ1 hρm hp (zero_lt_one.trans_le hCj) hC₄
    (by positivity : 0 ≤ Real.sqrt d * (Cr + 1) * ε) hη hη1 hTtop hεs hjump {j | ω ∈ N j}
    (fun j ↦ Z (dcScale lp m j.1) ω) _ (fun j ↦ hZ0 _ ω) ha ht₂ ht₃ ht₄ ω ζ fun j hj hF ↦
      (Real.rpow_le_rpow (hZ0 _ ω) (hZle _ ω) (by positivity)).trans (hNgood j ω hj hF)

end QuenchedIntermittency.OrderLocalWindow
