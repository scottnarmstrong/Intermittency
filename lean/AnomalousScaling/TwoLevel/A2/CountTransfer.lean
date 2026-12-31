module

public import AnomalousScaling.TwoLevel.A2.MarkedChain
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.TwoLevel.A2.CountProduct
import AnomalousScaling.Root.CountBC.Chains
import AnomalousScaling.TwoLevel.A1.ChainRange
import AnomalousScaling.Weighted.Leaf.Sample

/-!
# Transferring the child count to a specified root

The infimum over marked scales allows the choice associated with each
terminal root in AZ 09:460–464.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The rate-one count factor minimized over the marked sets of the window. -/
@[expose] noncomputable def twoLevel_countInf (M : ABKModel d) (CX δcnt ε₀ : ℝ)
    (h : ℕ) (W : Window d) (m : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨅ T : {T : Finset ℤ // W.scale ∈ T ∧ IsMarkedScales h T},
    rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T W m ω

/-- The count infimum is measurable for the completed model law. -/
theorem measurable_twoLevel_countInf (M : ABKModel d) (CX δcnt ε₀ : ℝ)
    (h : ℕ) (W : Window d) {m : ℤ} (hW : W.scale ≤ m) :
    Measurable[completedSigma M] (twoLevel_countInf M CX δcnt ε₀ h W m) :=
  Measurable.iInf fun T ↦ Weighted.measurable_leaf_countExp M CX δcnt ε₀ h T W m hW

/-- At each specified terminal root the child count infimum has a rate-one
expansion of bounded norm. The expansion works throughout the moment interval. -/
theorem exists_twoLevel_count_transfer (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ ε₀ δcnt CX : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hδ : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX)
    (Nstar : ℕ) {s₀ Estar Q : ℝ} {N D : ℕ}
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (hE : (Nstar : ℝ) * CX ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hD : 3 * N ≤ D) (hQ : 1 ≤ Q) {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C ≥ (1 : ℝ), ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
      ∀ c ∈ Set.Ioc (0 : ℝ) cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {J0 h3 : ℕ} {n L' L m : ℤ} (hs : IsTwoScales n h J0 Nstar h3 L' L m)
        (i : pairIndex d n L' L m) (v : Fin d → ℤ)
        (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2))
        (cV : ℤ) (T : Finset ℤ),
      let V := configWindow hs i v hv
      let rs := rStar cT cstar γ h
      IsRoot h Nstar V cV T → IsSpecifiedCutoff n h L (L' - h3) i.1.1 v cV →
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
          (twoLevel_countInf M CX δcnt ε₀ h (childWindow hs.order i) m),
        (∀ j, (E.index j).Admissible (3 * N) 1) ∧
        ∀ q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)),
          E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ ENNReal.ofReal C := by
  obtain ⟨_, _, H⟩ := exists_count_chain d hd hcstar
  obtain ⟨cRange, hcRange, H⟩ := H hκ hε₀ hδ hCX Nstar 1 (2 * Q) (by linarith only [hQ])
    hs₀ (by simpa only [Nat.cast_one, mul_one] using hE) hNs hN4 hD cT hcT Ct hCt
  obtain ⟨γS, hγS, HS⟩ := exists_parentChain_smallness hκ.1
    (show 0 < 2 * Q by linarith only [hQ]) hcRange.1
  let B : ℝ := 2 ^ (Nstar + 1) * Real.exp CX
  let F : ℝ := 2 ^ Nstar * Real.exp (CX * Nstar)
  let C := 2 * (B + 4 * Real.exp CX * F)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (zero_le_one.trans hCX))
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (mul_nonneg (zero_le_one.trans hCX) (Nat.cast_nonneg _)))
  refine ⟨C, by dsimp only [C]; nlinarith only [hB, hF, Real.one_le_exp (zero_le_one.trans hCX)],
    cRange, hcRange, ?_⟩
  intro c hc
  obtain ⟨γC, hγC, H⟩ := H c hc
  refine ⟨min γC γS, ⟨lt_min hγC.1 hγS.1, (min_le_left _ _).trans hγC.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh J0 h3 n L' L m hs i v hv cV T V rs hroot hcut
  have hc' : c ∈ Set.Ioc 0 1 := ⟨hc.1, hc.2.trans hcRange.2⟩
  obtain ⟨h4, _, hsmall, _⟩ := HS ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩ hc' h hh
  obtain ⟨b, W, T', hW0, hWb, hWc, hWr, hchain, hsplice⟩ :=
    exists_twoLevel_marked_chain hs i v hv hroot hcut
  have hWm : (W 0).scale ≤ m := by rw [hW0]; exact hs.2.1.le
  let qmax := 2 * Q * p
  have hqmax : 1 ≤ qmax := by
    dsimp only [qmax]
    exact (by norm_num : (1 : ℝ) ≤ 2 * 1 * 2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hQ two_pos.le) hr.2.2.1 (by norm_num) (by positivity))
  obtain ⟨O, P, U, hO, hP, hOn, hPn, _, hPoint, ι, hι, E, hE, hEn⟩ :=
    H ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hrot hh W hchain hWr hWm
      (a := 1) le_rfl hqmax hsmall
  let : Countable ι := hι
  have hT' : (childWindow hs.order i).scale ∈ T' := hW0 ▸ hchain.2.2.1 (0 : Fin (b + 1))
  have hTX : IsMarkedScales h T' := hchain.2.1
  have hY : ∀ᵐ ω ∂completedLaw M,
      twoLevel_countInf M CX δcnt ε₀ h (childWindow hs.order i) m ω ≤
        (1 + U ω) * (O ω + P ω *
          rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV ω) := by
    filter_upwards [hPoint] with ω hω
    have Hsplice := hsplice M.nu (sigmaBar M) CX δcnt ε₀
    rw [hWb] at Hsplice
    rw [pow_one, pow_one, hW0, hWb, hWc, Hsplice] at hω
    let W₀ := childWindow hs.order i
    let A := {S : Finset ℤ // W₀.scale ∈ S ∧ IsMarkedScales h S}
    let X (S : A) := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h S W₀ m ω
    change (⨅ S : A, X S) ≤ _
    exact (iInf_le X ⟨T', hT', hTX⟩).trans hω
  have hsplice' := hsplice M.nu (sigmaBar M) CX δcnt ε₀
  change W b = V at hWb
  rw [hWb] at hsplice'
  have hE' : ∃ E' : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι U,
      (∀ j, (E'.index j).Admissible (3 * N) 0) ∧
      ∀ r ∈ Set.Icc 1 qmax,
        E'.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (γ ^ 10) := by
    change ∃ E' : Expansion (m := completedSigma M) ι (completedLaw M) (outsideSigma M V)
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
      (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs) U, _
    rw [← hsplice', ← hWc, ← hWb, hM.1]
    exact ⟨E, hE, hEn⟩
  obtain ⟨E', hE', hEn'⟩ := hE'
  have hO' : Measurable[outsideSigma M V] O := by rw [← hWb]; exact hO
  have hP' : Measurable[outsideSigma M V] P := by rw [← hWb]; exact hP
  obtain ⟨G, hG, hGn⟩ := Expansion.exists_twoLevel_count_product
    (outsideSigma_le_completedSigma M V) hO' hP' E' hE' hY
  refine ⟨_, inferInstance, G, hG, ?_⟩
  intro q hq
  have hqt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
  have h2q : 2 * q ≤ ENNReal.ofReal qmax := by
    dsimp only [qmax]
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl hq.2
  have h2qt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2q
  have h2q1 := hq.1.trans (le_mul_of_one_le_left' one_le_two : q ≤ 2 * q)
  have h2qR : (2 * q).toReal ∈ Set.Icc 1 qmax :=
    ⟨by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono h2qt h2q1,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2q).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans hqmax))⟩
  have hUn := hEn' (2 * q).toReal h2qR
  have hprofile := congrArg (fun t ↦ radiusProfile Ct p t rs) hM.1.symm
  rw [ENNReal.ofReal_toReal h2qt, hprofile] at hUn
  have hspan (j : ℕ) (hj : j ≤ b) : (j : ℤ) * h ≤ (W 0).scale - (W j).scale := by
    induction j with
    | zero => simp
    | succ j ih =>
      have gap := hchain.2.2.2.1 ⟨j, by omega⟩
      change (h : ℤ) ≤ (W j).scale - (W (j + 1)).scale at gap
      have hp := ih (Nat.le_of_succ_le hj)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      omega
  have hb : b ≤ Nstar := by
    have hspan' := (hspan b le_rfl).trans hchain.2.2.2.2.1
    exact_mod_cast (mul_le_mul_iff_left₀ (show (0 : ℤ) < h by omega)).1 hspan'
  have hOn' : eLpNorm O (2 * q) (completedLaw M) ≤ ENNReal.ofReal B :=
    (eLpNorm_le_eLpNorm_of_exponent_le h2q).trans (hOn.trans (ENNReal.ofReal_le_ofReal (by
      dsimp only [B]
      simp only [Nat.cast_one, one_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hb 1)) (Real.exp_nonneg _))))
  have hPn' : eLpNorm P (2 * q) (completedLaw M) ≤ ENNReal.ofReal F := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le h2q).trans (hPn.trans (ENNReal.ofReal_le_ofReal ?_))
    push_cast
    simp only [one_mul]
    have hscale : 0 ≤ (W 0).scale - (W b).scale :=
      (by positivity : 0 ≤ (b : ℤ) * h).trans (hspan b le_rfl)
    have hδscale : 0 ≤ δcnt * (((W 0).scale : ℝ) - (W b).scale) :=
      mul_nonneg hδ.1.le (by exact_mod_cast hscale)
    have hbR : (b : ℝ) ≤ Nstar := by exact_mod_cast hb
    have hExp : -CX * (δcnt * (((W 0).scale : ℝ) - (W b).scale) - b) ≤ CX * Nstar := by
      have hnon := mul_nonneg (zero_le_one.trans hCX) hδscale
      have hmono := mul_le_mul_of_nonneg_left hbR (zero_le_one.trans hCX)
      linarith only [hnon, hmono]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb)
      (Real.exp_le_exp.2 hExp) (Real.exp_nonneg _) (by positivity)
  have hU1 : E'.norm CX (radiusProfile Ct p M.gamma rs) (2 * q) ≤ 1 :=
    hUn.trans (ENNReal.ofReal_le_one.2 (pow_le_one₀ hr.1.le
      (hr.2.1.trans ((min_le_left _ _).trans (hγC.2.trans (by norm_num))))))
  refine (hGn CX _ q hq.1 hqt).trans ?_
  calc
    _ ≤ (1 + 1) * (ENNReal.ofReal B + 4 * ENNReal.ofReal (Real.exp CX) * ENNReal.ofReal F) :=
      mul_le_mul' (add_le_add_right hU1 _) (add_le_add hOn' (mul_le_mul_right hPn' _))
    _ = _ := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (show 0 ≤ 4 * Real.exp CX by positivity),
        ← ENNReal.ofReal_add (show 0 ≤ B by positivity) (show 0 ≤ 4 * Real.exp CX * F by positivity),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

end AnomalousScaling.TwoLevel
