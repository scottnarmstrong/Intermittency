module

public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeSum
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Lower.Cells.Far
public import QuenchedIntermittency.Window.Lower.Net.Points
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.WindowB.Agree
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Geometry
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.LocalEvent
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Resample
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Fields
import QuenchedIntermittency.Window.Lower.Main.Local
import QuenchedIntermittency.Window.Lower.Main.Tails

/-! # The comparison at one localization point, off a discarded event

`sections/12-order.tex:509, 511` (Step 8.4): off a measurable event `N`, the root of the local cell moment at
a localization point is at most the root of the cell moment of the window plus a small multiple of the root of
the maximal observables. The mean over `N` of a variable `Z` of the local window is at most the product of its
mean and of the probability that the slope test fails, plus a term with the factor `exp (-c γ ^ (-3/4))`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Window
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- Almost surely, the shells above `k` contribute the same band to the two samples. -/
private theorem shellBand_ae_agree (M : ABKModel d) (k : ℤ) (Q : Set (Vec d)) :
    ∀ᵐ q ∂exjLaw M k Q, ∀ m L : ℤ, k ≤ m → m ≤ L → shellBand q.1 m L = shellBand q.2 m L := by
  have hg : ∀ᵐ ω ∂M.P.toMeasure, Cutoff.LowerTailGood ω := Cutoff.ae_lowerTailGood M
  have h1 := (measurable_fst (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
    (exjLaw M k Q)
  have h2 := (measurable_snd (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
    (exjLaw M k Q)
  rw [exjLaw_map_fst] at h1
  rw [exjLaw_map_snd] at h2
  filter_upwards [h1.ae hg, h2.ae hg, exjLaw_ae_gt M k Q] with q g1 g2 hgt m L hkm hm
  funext y
  rw [QuadrupoleGrowth.shellBand_apply_of_good g1 hm, QuadrupoleGrowth.shellBand_apply_of_good g2 hm]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hgt j (by have := (Finset.mem_Ioc.1 hj).1; omega)]

/-- The tails of the errors, of the shell sum and of the bad count, together. -/
private theorem exists_rare_event_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CX δ : ℝ}
    (hcstar : 0 < cstar) (hε₀ : 0 < ε₀) (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (hδ : 0 < δ) :
    ∃ c K γ₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (V : Window d), V.rot = 1 →
      ∀ (x : Vec d) (m L : ℤ), m ≤ L → V.scale ≤ L → ∀ h : ℕ,
      let R := {ω | δ < homogErrorS (1 / 128) 1 x m (recentredField M x m L ω) (sigmaBar M m)}
      M.P.toMeasure (R ∪ {ω | δ < homogErrorS (1 / 16) 1 V.centre V.scale (coeffField M.nu V.scale ω)
          (sigmaBar M V.scale)} ∪ {ω | γ ^ (-3 / 8 : ℝ) < windowShellSum γ L V ω} ∪
        {ω | ENNReal.ofReal (|Real.log γ| / (16 * CX)) <
          windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V L ω}) + M.P.toMeasure R ≤
        ENNReal.ofReal (K * Real.exp (-(c * γ ^ (-3 / 4 : ℝ)))) := by
  obtain ⟨c₁, γ₁, hc₁, hγ₁, H₁⟩ := exists_recentred_error_tail d hd hcstar hδ
  obtain ⟨γ₂, hγ₂, H₂⟩ := qiwinlowB_error_tail d hcstar hδ
  obtain ⟨c₃, hc₃, H₃⟩ := qiwinlowB_shell_tail d
  obtain ⟨γ₄, K₄, c₄, hγ₄, hK₄, hc₄, H₄⟩ := qiwinlowB_count_tail d hd hcstar hε₀ hδcnt
  have hl2 := Real.log_pos one_lt_two
  let c := min c₁ (min (Real.log 2) (min c₃ c₄))
  refine ⟨c, 3 + 1 + 2 + K₄ + 3, min γ₁ (min γ₂ (min γ₄ (Real.exp (-(16 * CX))))),
    lt_min hc₁ (lt_min hl2 (lt_min hc₃ hc₄)), by positivity,
    lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₄ (Real.exp_pos _))), ?_⟩
  intro γ hγ hle M hM hR V hV x m L hmL hVL h R
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₄, hle₅⟩ := hle
  have hγ₁' : γ ≤ 1 := hle₅.trans (Real.exp_le_one_iff.2 (by linarith only [hCX]))
  obtain ⟨q, hq⟩ : ∃ q, q = γ ^ (-3 / 4 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg hγ.le _
  have hR₁ := H₁ γ hγ hle₁ M hM hR x m L hmL
  have hR₂ := H₂ γ hγ hle₂ M hM hR V.centre V.scale
  have hR₃ := H₃ M V L
  rw [hM.1] at hR₃
  have hR₄ := H₄ γ hγ hle₄ M hM hR V hV L hVL h (|Real.log γ| / (16 * CX)) (by positivity)
  rw [← hq] at hR₁ hR₂ hR₃ ⊢
  have he {a : ℝ} (ha : c ≤ a) : Real.exp (-(a * q)) ≤ Real.exp (-(c * q)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ha hq0))
  have hc4 : c₄ * q ≤ c₄ * (|Real.log γ| / (16 * CX)) / γ := by
    have h₁ : 1 ≤ |Real.log γ| / (16 * CX) := by
      rw [one_le_div (by positivity)]
      have := (Real.log_le_iff_le_exp hγ).2 hle₅
      linarith only [this, neg_le_abs (Real.log γ)]
    have h₂ : q ≤ γ⁻¹ := by
      rw [hq, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁' (by norm_num)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (h₂.trans ?_) hc₄.le
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right h₁ hγ.le
  have e₁ := he (min_le_left c₁ _)
  have e₂ := he ((min_le_right c₁ _).trans (min_le_left _ _))
  have e₃ := he ((min_le_right c₁ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e₄ := (Real.exp_le_exp.2 (neg_le_neg hc4)).trans
    (he ((min_le_right c₁ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(c * q)) := ⟨_, rfl⟩
  rw [← hE] at e₁ e₂ e₃ e₄ ⊢
  have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have b₁ := hR₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e₁ (by norm_num : (0 : ℝ) ≤ 3)))
  have b₂ := hR₂.trans (ENNReal.ofReal_le_ofReal e₂)
  have b₃ := hR₃.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e₃ zero_le_two))
  have b₄ := hR₄.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e₄ hK₄.le))
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add b₁ b₂)) b₃)) b₄)) b₁).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The comparison at one localization point** (Step 8.4), off a discarded event `N`. -/
theorem exists_point_cover (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {jd : ℕ}
    (hjd₂ : 2 ≤ jd) (hjd : 1 + 2 * Real.sqrt d ≤ (3 : ℝ) ^ jd) {Cδ : ℝ} (hCδ : 0 < Cδ) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ θ c K γ₀ H : ℝ, 0 < θ ∧ 0 < c ∧ 0 < K ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, H ≤ h → ∀ n lp m l : ℤ, n ≤ lp → m = lp + 2 + jd + 4 → m ≤ l - 5 → ∀ uJ : Fin d → ℤ,
    ∀ z ∈ qiwinlowA_points l m 0 uJ, ∀ p : ℝ, 1 ≤ p → ∀ e : Vec d, vecNorm e = 1 →
    let z' := dcScale lp m z
    let x := latticePt lp z'
    let F := fun ω ↦ ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2)
      (lowWindow (lp + 5) z') ω
    ∀ Z : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaLE M (lp + 2) (cube x (lp + 2))] Z →
    ∃ N, MeasurableSet N ∧
      (∀ ω, ω ∉ N → F ω ≠ ⊤ →
        (lowCellMoment M.nu_pos (lp + 2) x n p (cube x lp) ω e) ^ (1 / p) ≤
          (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (cube x lp) ω e) ^ (1 / p) +
            Real.sqrt d * (Cr + 1) * ε * (F ω).toReal ^ (1 / p)) ∧
      ∫⁻ ω, N.indicator Z ω ∂M.P.toMeasure ≤
        M.P.toMeasure {ω | ENNReal.ofReal θ < slopeSum M (l + 2) m e z ω} * ∫⁻ ω, Z ω ∂M.P.toMeasure +
          (∫⁻ ω, Z ω ^ 2 ∂M.P.toMeasure) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (K * Real.exp (-(c * γ ^ (-3 / 4 : ℝ))))) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cr, hCr, Hosc⟩ := exists_local_oscillation d hd
  obtain ⟨Cs, hCs, Hs⟩ := exists_oscillation_sq_le_slopeSum d
  refine ⟨Cr, hCr, fun ε hε hε₄ ↦ ?_⟩
  obtain ⟨δ, hδ, Hosc⟩ := Hosc ε hε hε₄ jd hjd₂
  obtain ⟨ε₀, δcnt, CX, γ₁, H, hε₀, hδcnt, hCX, hγ₁, -, Hcomp⟩ :=
    qiwinlowB_local_comparison_of_oscillation hd hcstar hCδ hCr hε
  obtain ⟨c, K, γ₂, hc, hK, hγ₂, Htail⟩ := exists_rare_event_tail d hd hcstar hε₀ hδcnt hCX hδ
  refine ⟨δ ^ 2 / Cs, c, K, min γ₁ γ₂, H, by positivity, hc, hK, lt_min hγ₁ hγ₂, ?_⟩
  intro γ hγ hle M hM hR h hh n lp m l hn hm hml uJ z hz p hp e he z' x F Z hZ
  have hxm : x = latticePt m z := latticePt_dcScale (show lp ≤ m by omega) z
  have h0 : latticePt l (0 : Fin d → ℤ) = 0 := by ext j; simp [latticePt]
  have hVs : (lowWindow (lp + 5) z').scale = lp + 2 := by change lp + 5 - 3 = lp + 2; omega
  have hVc : (lowWindow (lp + 5) z').centre = x := by
    change latticePt (lp + 5 - 5) z' = _; congr 1; omega
  obtain ⟨-, -, -, -, hbig⟩ := qiwinlowA_points_spec hml hz
  rw [← hxm] at hbig
  have hU : cube x m ⊆ cube (latticePt l 0) (l + 2) := (chainA_cube_subset x (by omega)).trans hbig
  let R := {ω | δ < homogErrorS (1 / 128) 1 x m (recentredField M x m (l + 2) ω) (sigmaBar M m)}
  let V := lowWindow (lp + 5) z'
  let R₁ := R ∪ {ω | δ < homogErrorS (1 / 16) 1 V.centre V.scale (coeffField M.nu V.scale ω)
      (sigmaBar M V.scale)} ∪ {ω | γ ^ (-3 / 8 : ℝ) < windowShellSum γ (l + 2) V ω} ∪
    {ω | ENNReal.ofReal (|Real.log γ| / (16 * CX)) < windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V (l + 2) ω}
  have htail : M.P.toMeasure R₁ + M.P.toMeasure R ≤ _ :=
    Htail γ hγ (hle.trans (min_le_right _ _)) M hM hR V rfl x m (l + 2) (by omega)
      (hVs.trans_le (by omega)) h
  obtain ⟨N, hN, hTN, HN⟩ := exists_discard_cover M hM.2.2 (k := lp + 2) (Q := cube x (lp + 2 + jd))
    (cube_isDomain _ _).1.measurableSet (cube_isDomain _ _).1.measurableSet
    (distance_cube_compl hjd x (lp + 2)) hZ
    (E := {ω | ENNReal.ofReal (δ ^ 2 / Cs) < slopeSum M (l + 2) m e z ω}) (R₁ := R₁) (R₂ := R)
    (T := {ω | ¬(F ω ≠ ⊤ → (lowCellMoment M.nu_pos (lp + 2) x n p (cube x lp) ω e) ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (cube x lp) ω e) ^ (1 / p) +
        Real.sqrt d * (Cr + 1) * ε * (F ω).toReal ^ (1 / p))}) (by
      filter_upwards [shellBand_ae_agree M (lp + 2) (cube x (lp + 2 + jd)),
        exjwin_coeff_agree_of_cutoff M (lp + 2) (cube x (lp + 2 + jd))] with q hgt hag hT
      by_contra hn'
      simp only [R₁, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hn'
      obtain ⟨hslope, ⟨⟨⟨herr, hloc⟩, hshell⟩, hcount⟩, herr'⟩ := hn'
      refine hT fun hF ↦ ?_
      rw [hVs, hVc] at hloc
      refine Hcomp M hM hγ (hle.trans (min_le_left _ _)) hh hn (show lp ≤ l by omega)
        ((chainA_cube_subset x (by omega)).trans hU) q.1 hp e (fun u v hu hv hub hvb ↦ ?_)
        hshell hcount hF
      obtain ⟨u', hu', hub', huc'⟩ := qiwinlowB_affine_readout M q.2 (latticePt l 0) (l + 2) e
      have hosc : cubeOscillation (cube x m) m (fun y ↦ u'.toFun y - vecDot e y) ≤ δ := by
        have hgen : ∀ (o : Vec d), o = 0 → cube x m ⊆ cube o (l + 2) → ∀ w : H1Function (cube o (l + 2)),
            (∀ Q : Set (Vec d), Q ⊆ cube o (l + 2) → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
              matVecMul (cubeMatrix M.nu_pos (l + 2) o Q q.2) e = volumeAverageVec Q w.grad) →
            cubeOscillation (cube x m) m (fun y ↦ w.toFun y - vecDot e y) ≤ δ := by
          rintro o rfl hs w hw
          have h₁ := Hs M (l + 2) m z (hxm ▸ hs) e q.2 w hw
          rw [← hxm] at h₁
          have h₂ := h₁.trans (mul_le_mul' le_rfl hslope)
          rw [← ENNReal.ofReal_mul hCs.le, mul_div_cancel₀ _ hCs.ne'] at h₂
          exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h₂) hδ.le
        exact hgen _ h0 hU u' huc'
      have hband := hgt m (l + 2) (by omega) (by omega)
      subst hm
      have h₃ := Hosc M q.1 q.2 (latticePt l 0) x (l + 2) (lp + 2) hU hband (fun y hy ↦ hag (l + 2) y hy)
        (le_of_not_gt herr) (le_of_not_gt herr') hloc e he u' hu' hub' hosc u v hu hv hub hvb
      rwa [show lp + 2 + 2 = lp + 4 by omega] at h₃)
  refine ⟨N, hN, fun ω hω ↦ ?_, HN.trans (add_le_add le_rfl (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow htail (by norm_num))))⟩
  by_contra hc'
  exact hω (hTN hc')

end QuenchedIntermittency.OrderLocalWindow
