module

public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.RungSum
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Diff.Moments.Independent
import ScalarMultifractal.One.Diff.Moments.Weighted

/-! # The event `G_top ∩ B_0(U)` (Section 14.2, Step 6)

Source: `sections/14b-one.tex:511-515`. If the rung `0` of the cell `U` is good, the failures of the new
super-block are independent of `𝒢_0(U)`, and (e.dif0.Aw) bounds the trace of the cells which fail by a small
multiple of the weighted trace of the annulus around `U`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ} {G : BlockGrid} {d₁ : ℕ} {F : ℕ → Vec d → Set (ℤ → ShellField d)}

/-- The failures of the new super-block read the shells of scale at most `ℓ_n` near `U`. -/
private theorem measurable_cellFail (M : ABKModel d) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y)
    (hFl : ∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x))
    {n : ℕ} {L : ℤ} {N : ℕ} (hL : L = G.top n - 2) (hN : N = G.M * G.H) {z : Fin d → ℤ} {I : Set (Vec d)}
    (hI : I ∈ cubeCells z L (L - N) (by lia)) :
    Measurable[sigmaLE M (L + 2) (cube (latticePt L z) (L + 1))]
      ((cellFail F n I).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) := by
  obtain ⟨y, rfl, hy⟩ := Cells.mem_cubeCells_iff_subset.1 hI
  have h0 := Cells.latticePt_mem_cube (L - N) y
  have hNb : L - N ≤ G.buf n := by
    have h1 := G.top_succ_add_le hs1 n
    have h2 : G.top (n + 1) = G.top n - N := by rw [hN, BlockGrid.top, BlockGrid.top]; push_cast; ring
    lia
  have h2 := hFl n (latticePt (L - N) y)
  rw [show G.top n - 2 = L by lia, show G.top n - 1 = L + 1 by lia, show G.top n = L + 2 by lia, cellCentre,
    cellOf_eq_of_mem (hy h0), ← cellFail_eq hF hNb h0] at h2
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (L + 2) (cube (latticePt L z) (L + 1))
  exact (measurable_one (α := ℝ≥0∞)).indicator h2

/-- The shells of scale at most `l` near `U` are independent of `𝒢_0(U)`. -/
private theorem indep_near [NeZero d] (M : ABKModel d) (hrange : PointRangeDependence M)
    (hd₁ : separationDepth d ≤ d₁) (x : Vec d) (L : ℤ) :
    @Indep _ (sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube x (L + 2 + d₁))ᶜ)
      (sigmaLE M (L + 2) (cube x (L + 1))) (completedSigma M) (completedLaw M) := by
  refine indep_exterior M hrange (L + 2) (measurableSet_cube _ _) (measurableSet_cube _ _)
    fun y hy y' hy' ↦ ?_
  refine le_trans ?_ (IntermittentField.exmax_norm_le_vecNorm _)
  have h270 := (le_three_pow_separationDepth d).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd₁)
  have h1 := norm_sub_le_norm_sub_add_norm_sub y' y x
  rw [norm_sub_rev y' y] at h1
  have h2 := mem_cube_iff_norm_sub_lt.1 hy
  have h3 : (3 : ℝ) ^ (L + 2 + d₁) / 2 ≤ ‖y' - x‖ := not_lt.1 fun h ↦ hy' (mem_cube_iff_norm_sub_lt.2 h)
  have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have h4 : (0 : ℝ) < (3 : ℝ) ^ (L + 2) := by positivity
  have h5 : (3 : ℝ) ^ (L + 1) ≤ (3 : ℝ) ^ (L + 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h6 : (3 : ℝ) ^ (L + 2) * (270 * Real.sqrt d) ≤ (3 : ℝ) ^ (L + 2) * 3 ^ d₁ := by gcongr
  rw [zpow_add₀ three_ne_zero (L + 2), zpow_natCast] at h3
  nlinarith

private theorem constant_le {C₁ C₂ q p e s t w : ℝ} (h1 : 0 ≤ C₁ * C₂ ^ 4 * q * p * e * s ^ 12) (hw : 0 ≤ w)
    (h : t ≤ s ^ 18) : C₁ * q * p * e * (C₂ * s ^ 3) ^ 4 * t * w ≤ C₁ * C₂ ^ 4 * q * p * e * s ^ 30 * w := by
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h h1) hw
  calc _ = C₁ * C₂ ^ 4 * q * p * e * s ^ 12 * t * w := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- The bound for one cell `U`. -/
private theorem exists_firstRung_cell_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)) (a : ℝ≥0∞), G.s₁ ≤ G.M → 1 ≤ G.s₁ →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    (∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x)) →
    ∀ (n : ℕ) (L : ℤ) (N : ℕ), 1 ≤ n → L = G.top n - 2 → N = G.M * G.H →
    G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ A u : ℝ, 0 ≤ A → (∀ z ∈ cellIndex d L (-2), ∫⁻ ω, ∑ I ∈ cubeCells z L (L - N) (by lia),
        (cellFail F n I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-u))) →
    ∀ Ke : ℝ, 0 ≤ Ke →
    ∀ z ∈ cellIndex d L (-2), ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          ((goodRung M γ d₁ (latticePt L z) Ke (shellThreshold c₂ G.M) (rung (G.top n) d₁ 0)).indicator 1 ω *
          ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I *
            (cellFail F n I).indicator 1 ω)) ∂completedLaw M ≤
      ENNReal.ofReal (C * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(u / 5)) *
          (1 + Ke + shellThreshold c₂ G.M) ^ 30 * Real.exp (c₂ * shellThreshold c₂ G.M ^ 2)) *
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          ∫⁻ y in exreplAnnulus (latticePt L z) (L + 2 + d₁), (cube 0 (-2)).indicator
            (fun y ↦ coreWeight a G d₁ F n y ω) y ∂viscousMeasure M ω none ∂completedLaw M := by
  obtain ⟨γ₁, hγ₁, HA⟩ := exists_lintegral_sum_viscousMeasure_mul_le d hd hcstar hκ
  obtain ⟨γ₂, hγ₂, HZ⟩ := exists_goodRung_error_le d hd hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨C₁, hC₁, HA⟩ := HA γ hγ (hle.trans (min_le_left _ _)) c₂ hc₂
  obtain ⟨C₂, hC₂, HZ⟩ := HZ d₁ (le_trans (by unfold separationDepth; lia) hd₁)
  refine ⟨C₁ * C₂ ^ 4, by positivity, fun M hM hrot G F a hs hs1 hF hFe hFl n L N hn hL hN htop hmol hσ A u hA hAu
    Ke hKe z hz ↦ ?_⟩
  set Kh := shellThreshold c₂ G.M
  have hKh : 0 ≤ Kh := Real.sqrt_nonneg _
  set E := topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M
  have e2 : G.top n = L + 2 := by lia
  have ei : rung (G.top n) d₁ 0 = L + 2 + d₁ := by rw [rung, e2]; ring
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  set x := latticePt L z with hxz
  have hx : x ∈ cube (0 : Vec d) (-2) := latticePt_mem_of_mem ((Set.Finite.mem_toFinset _).2 hz)
  by_cases hdeep : deepMask G d₁ n x
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    rw [← @lintegral_zero _ (completedSigma M) (completedLaw M)]
    exact lintegral_congr fun ω ↦ by simp [hdeep]
  have hsig : ladderSigma M d₁ x (L + 2 + d₁) =
      sigmaGT M (L + 2) ⊔ sigmaLE M (L + 2) (cube x (L + 2 + d₁))ᶜ := by
    rw [ladderSigma, add_sub_cancel_right]
  have hYm (I) (hI : I ∈ cubeCells z L (L - N) (by lia)) := measurable_cellFail M hs1 hF hFl hL hN hI
  have hZ : ∀ ω ∈ E ∩ goodRung M γ d₁ x Ke Kh (L + 2 + d₁),
      qiresampleZ M (L + 2 + d₁ - 2) 0 (fun k : Fin (exjN d + 1) ↦ exreplCentre x (L + 2 + d₁) (exjIdx k)) ω ≤
        C₂ * (1 + Ke + Kh) ^ 3 ∧ exprojShellPsi γ (cube x (L + 2 + d₁ + 2)) (L + 2) 0 ω ≤ Kh := fun ω hω ↦ by
    refine ⟨HZ γ M hM (hle.trans (min_le_right _ _)) x _ (by lia) Ke Kh ω hω.2, ?_⟩
    have h1 := hω.2.2
    rwa [ladderShell, add_sub_cancel_right] at h1
  have hBm : MeasurableSet[ladderSigma M d₁ x (L + 2 + d₁)] (E ∩ goodRung M γ d₁ x Ke Kh (L + 2 + d₁)) :=
    @MeasurableSet.inter _ (ladderSigma M d₁ x (L + 2 + d₁)) _ _
      (measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M x (by lia)) (measurableSet_goodRung M γ x Ke Kh _)
  have hWm : Measurable[ladderSigma M d₁ x (L + 2 + d₁)] (coreWeight a G d₁ F n x) :=
    measurable_coreWeight M hs1 hFe hdeep (by lia)
  rw [hsig] at hBm hWm
  have h := HA d₁ hd₁' M hM hrot z L N (by lia) (cube_subset_unit hx (by lia)) hmol hσ _ hWm _ hBm _ Kh hZ
    (fun I ↦ (cellFail F n I).indicator 1) (fun I hI ↦ ⟨(hYm I hI).mono (sigmaLE_le_completedSigma M _ _) le_rfl,
      fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) ω⟩)
    (indep_of_indep_of_le_right (indep_near M hM.2.2 hd₁ x L) (iSup₂_le fun I hI ↦ (hYm I hI).comap_le)) A u hA
    (hAu z hz)
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (lintegral_mono fun ω ↦ ?_)))
  · rw [ei, Set.inter_indicator_one, Pi.mul_apply, Set.indicator_of_mem (show ω ∈ {_ω | deepMask G d₁ n x} from hdeep),
      Pi.one_apply]
    ring
  · have h2 : (1 + Kh) ^ 18 ≤ (1 + Ke + Kh) ^ 18 := by gcongr; linarith
    exact constant_le (by positivity) (by positivity) h2
  · rw [Set.inter_indicator_one, Pi.mul_apply]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    refine le_trans ?_ (mul_le_mul_right (coreWeight_mul_le M hs hs1 hF le_rfl hx hdeep
      (isOpen_exreplAnnulus x _).measurableSet ((exreplAnnulus_subset x _).trans
        (TwoLevel.chainA_cube_subset x (by lia))) ω) _)
    rw [mul_left_comm, mul_assoc (E.indicator 1 ω)]
    refine mul_le_mul_right ?_ _
    exact mul_le_mul_left (mul_le_of_le_one_right' (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω)) _

theorem exists_firstRung_sum_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)) (a : ℝ≥0∞), G.s₁ ≤ G.M → 1 ≤ G.s₁ →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    (∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x)) →
    ∀ (n : ℕ) (L : ℤ) (N : ℕ), 1 ≤ n → L = G.top n - 2 → N = G.M * G.H →
    G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ A u : ℝ, 0 ≤ A → (∀ z ∈ cellIndex d L (-2), ∫⁻ ω, ∑ I ∈ cubeCells z L (L - N) (by lia),
        (cellFail F n I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-u))) →
    ∀ Ke : ℝ, 0 ≤ Ke →
    ∑ z ∈ (finite_cellIndex d L (-2)).toFinset, ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        (coreWeight a G d₁ F n (latticePt L z) ω * {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          ((goodRung M γ d₁ (latticePt L z) Ke (shellThreshold c₂ G.M) (rung (G.top n) d₁ 0)).indicator 1 ω *
          ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I *
            (cellFail F n I).indicator 1 ω)) ∂completedLaw M ≤
      ENNReal.ofReal (C * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(u / 5)) *
          (1 + Ke + shellThreshold c₂ G.M) ^ 30 * Real.exp (c₂ * shellThreshold c₂ G.M ^ 2) *
            (3 : ℝ) ^ (d * (d₁ + 4))) *
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω * coreTrace M a G d₁ F n ω ∂completedLaw M := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_firstRung_cell_le d hd hcstar hκ
  refine ⟨γ₀, hγ₀, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H d₁ hd₁ hd₁' γ hγ hle c₂ hc₂
  refine ⟨C, hC, fun M hM hrot G F a hs hs1 hF hFe hFl n L N hn hL hN htop hmol hσ A u hA hAu Ke hKe ↦ ?_⟩
  have H := H M hM hrot G F a hs hs1 hF hFe hFl n L N hn hL hN htop hmol hσ A u hA hAu Ke hKe
  refine (Finset.sum_le_sum fun z hz ↦ H z ((Set.Finite.mem_toFinset _).1 hz)).trans ?_
  rw [← Finset.mul_sum, ENNReal.ofReal_mul' (q := (3 : ℝ) ^ (d * (d₁ + 4))) (by positivity),
    mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _)]
  refine mul_le_mul_right ((sum_lintegral_le _ _ _).trans ?_) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have h2 := sum_setLIntegral_annulus_le (viscousMeasure M ω none) (finite_cellIndex d L (-2)).toFinset L
    (d₁ + 2) _ ((measurable_coreWeight_point (a := a) (d₁ := d₁) hs hs1 hF n ω).indicator
      (measurableSet_cube 0 (-2)))
  rw [show L + ((d₁ + 2 : ℕ) : ℤ) = L + 2 + d₁ by push_cast; ring,
    lintegral_indicator (measurableSet_cube _ _)] at h2
  exact h2

end ScalarMultifractal.One.Diff.Core
