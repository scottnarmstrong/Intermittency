module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Weighted.Leaf.DriftMoment
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.Weighted.Leaf.Expansion
import AnomalousScaling.Weighted.Leaf.Geometry
import AnomalousScaling.Weighted.Leaf.Integration
import AnomalousScaling.Weighted.Leaf.Range
import AnomalousScaling.Weighted.Leaf.Rare
import AnomalousScaling.Weighted.Leaf.Sample
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Split.CountMoment
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Integration of the robust mean, for a general observable

The proof of AZ Lemma `l.wt.leaf` (`sections/08-weighted.tex:652–697`) after the pointwise
estimate. It uses the observables only through their root bound, so it also gives Lemma
`l.inc.leaf` (`sections/14-increments.tex`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Root.Algebra

private theorem leaf_scale_weighted_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 ≤ p) {χ : ℝ} {K H : ℝ≥0∞}
    {Y S : Ω → ℝ≥0∞} (hK : ENNReal.ofReal χ * K ≤ 2⁻¹)
    (h : (∫⁻ ω, Y ω ^ p * S ω ∂μ) ≤ K ^ p * H) :
    (∫⁻ ω, (ENNReal.ofReal χ * Y ω) ^ p * S ω ∂μ) ≤ (2⁻¹ : ℝ≥0∞) ^ p * H := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp, mul_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hK hp) _

/-- The integration in the proof of AZ Lemma `l.wt.leaf` (`sections/08-weighted.tex:652–697`), for
any families `A`, `S` of observables of the children and any `Rob` which obey the pointwise bound
at the samples with finite counts, and the root bound of Corollary `c.wt.root` for `S`. It fixes
the parameters of the root expansions: `s₀ = 2^{-16}`, `N_* = 1`, `a_* = 32`, `D = 4096 N + 8`. The
orders are those with `√(pγ) ≤ γ ^ β`. -/
theorem leaf_integrated_of_root_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {Csl Cex cb Hmin ε₀ δcnt CX Cdr Ctr Cδ₀ CfrR β : ℝ}
    (hCex : 1 ≤ Cex) (hcb : cb ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (hCdr : 1 ≤ Cdr) (hCtr : 1 ≤ Ctr)
    (hCδ₀ : 1 ≤ Cδ₀) {κ : ℝ} (hκ : κ ∈ Set.Ioo (2 / 3) 1) {N : ℕ}
    (hNs : splitRareExponent d CX 32 + max 1 (20 * Real.log 3 / κ) <
      N * (1 / 65536) * Real.log 3)
    (hβ : β ∈ Set.Ioc 0 (1 / 4))
    (hNβ : splitRareExponent d CX 32 * κ / Real.log 3 + 20 < β * N)
    (hNcap : splitRareExponent d CX 32 / Real.log 3 + 2 < (N : ℝ) / 4) :
    ∃ Cδ ≥ Cδ₀, ∃ Ct ≥ CfrR, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ cT ∈ Set.Ioc 0 cb,
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r b : ℕ),
    let L := residueScale n h r ((b : ℤ) + 1)
    let w := baseWindow d L
    let v := childWindow h w
    let T := (Finset.range (b + 1)).image (fun k : ℕ ↦ residueScale n h r k)
    let σ := sigmaBar M
    let θ := thetaOne cT cstar γ h
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    Hmin ≤ (h : ℝ) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧
    (∀ j, (v j).scale = residueScale n h r b ∧ n + 2 ≤ (v j).scale ∧
      IsRoot h 1 (v j) L T ∧ IsAdapted n h r b T) ∧
    (∀ j ∈ cellIndex d 0 h, (v j).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3)) ∧
    ∀ (A S : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞) (Rob : (ℤ → ShellField d) → ℝ≥0∞)
      (𝒟 R : ℝ≥0∞), (∀ j ∈ s, Measurable[completedSigma M] (A j)) →
      (∀ j ∈ s, Measurable[completedSigma M] (S j)) →
      (∀ j ∈ s, ∫⁻ ω, A j ω ∂completedLaw M ≤ 𝒟) →
      (∀ j ∈ s, ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
        (E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T (v j) L (1 / 65536)
          (rStar cT cstar γ h) ι Y),
        (∀ α, (E.index α).factors.length ≤ 4096 * N + 8 ∧ (E.index α).rate ≤ 32) →
        ∫⁻ ω, Y ω ^ p * S j ω ∂completedLaw M ≤
          (ENNReal.ofReal (Real.sqrt 8 * Ctr) * E.norm CX
            (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p * R) →
      ((∀ᵐ ω ∂completedLaw M, ∀ j ∈ s, windowCount M.nu σ δcnt ε₀ h T (v j) L ω ≠ ⊤) →
        ∀ᵐ ω ∂completedLaw M,
          let ε := ENNReal.ofReal (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹))
          let X := fun j ↦ leafDriftCoeff Cdr Cδ γ cT cstar h (v j) L ω *
            rootCountExp M.nu σ CX δcnt ε₀ h T (v j) L ω
          let Y := fun j ↦ ε + X j + childWeight M.nu γ σ cb θ h (v j) 2 ω * (1 + 2 * X j)
          Rob ω ^ (1 / p) ≤ ENNReal.ofReal (chiConstant d * Csl) *
              ((∑ j ∈ s, A j ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
            ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p * S j ω) /
              (s.card : ℝ≥0∞)) ^ (1 / p)) →
      (∫⁻ ω, Rob ω ∂completedLaw M) ^ (1 / p) ≤
        ENNReal.ofReal (chiConstant d * Csl) * 𝒟 ^ (1 / p) + 2⁻¹ * R ^ (1 / p) := by
  classical
  obtain ⟨Bs, hBs, hmoment⟩ := exists_eLpNorm_leafDriftCoeff_le d
  obtain ⟨γX, η, hγX, hη, hcount⟩ := exists_eLpNorm_windowCountExp_le d hd hcstar.1
    ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδcnt
  obtain ⟨γgeom, hγgeom, _, hgeom⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  let s₀ : ℝ := 1 / 65536
  let aStar : ℕ := 32
  have hs₀ : s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32) := by norm_num [s₀]
  let D := 4096 * N + 8
  obtain ⟨CfrB, hCfrB, hrare⟩ := exists_leaf_bad_expansion_of_rarePower d hd hcstar.1 hκ.1 hβ
    (zero_le_one.trans hCX) aStar D N (by omega) le_rfl hNs hNβ hNcap
  let Ct := max CfrR CfrB
  let χ := chiConstant d
  let B := χ * (Real.sqrt 8 * Ctr)
  have hχ : 0 ≤ χ := by unfold χ chiConstant; positivity
  have hB : 1 ≤ B := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hχ1 : 1 ≤ χ := (Real.one_le_sqrt.2 hd').trans
      (le_add_of_nonneg_left (inv_nonneg.2 (Real.sqrt_nonneg _)))
    exact one_le_mul_of_one_le_of_one_le hχ1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by norm_num)) hCtr)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let t := (8 * B)⁻¹
  have ht : 0 < t := inv_pos.2 (by positivity)
  have ht₂ : t ≤ 1 / 2 := by
    have H : (2 : ℝ) ≤ 8 * B := by linarith only [hB]
    exact (inv_anti₀ two_pos H).trans_eq (one_div 2).symm
  let Cδ := max Cδ₀ (8 * B * Cex)
  have hCδ : 1 ≤ Cδ := hCδ₀.trans (le_max_left ..)
  have hCδt : Cex * Cδ⁻¹ ≤ t := by
    apply (mul_inv_le_iff₀ (zero_lt_one.trans_le hCδ)).2
    change Cex ≤ (8 * B)⁻¹ * Cδ
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity : 0 < 8 * B)).2 (by
      rw [mul_comm Cex]
      exact le_max_right ..)
  let K := 4 * Real.exp CX * (Bs * Cdr * Cδ)
  have hK : 0 < K := by
    have := zero_lt_one.trans_le hBs
    have := zero_lt_one.trans_le hCdr
    have := zero_lt_one.trans_le hCδ
    dsimp only [K]
    positivity
  obtain ⟨γsmall, hγsmall, hsmall⟩ := exists_leaf_range_threshold_of_rarePower hκ.1 hβ.1 Hmin CX Cex
    (zero_lt_one.trans_le hCX) (zero_lt_one.trans_le hCex) ht (div_pos ht hK) hη
  obtain ⟨γB, hγB, hrare⟩ := hrare (le_max_right CfrR CfrB) hcb.1 hε₀.1
  let γ₀ := min γB (min γX (min γgeom γsmall))
  refine ⟨Cδ, le_max_left .., Ct, le_max_left .., γ₀, ⟨lt_min hγB.1 (lt_min hγX
    (lt_min hγgeom hγsmall.1)), ((min_le_right ..).trans ((min_le_right ..).trans
      (min_le_right ..))).trans hγsmall.2⟩, ?_⟩
  intro cT hcT γ p hr hp hrare' M hM hrot h hh n r b L w v T σ θ s
  have hcT₁ : cT ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcT.1, hcT.2.trans hcb.2⟩
  have hγ := hr.1
  obtain ⟨hγb, hγx, hγgeom', hγs⟩ : γ ≤ γB ∧ γ ≤ γX ∧ γ ≤ γgeom ∧ γ ≤ γsmall := by
    simpa only [γ₀, le_min_iff] using hr.2
  have hγ1 : γ ∈ Set.Ioc (0 : ℝ) (1 / 256) := ⟨hγ, hγs.trans hγsmall.2⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hi : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
  have hhgeom := hgeom γ hγ hγgeom' h hh
  obtain ⟨hh₁, hhmin, hpow, hex, hpγ, hrareSmall, hCXγ⟩ :=
    hsmall ⟨hγ, hγs⟩ hrare' hh
  have hhN : 1 ≤ h := by exact_mod_cast hh₁
  have hs (j : Fin d → ℤ) : j ∈ s ↔ j ∈ cellIndex d 0 h := Set.Finite.mem_toFinset _
  have hs₀' : s.Nonempty := by
    refine ⟨0, (hs _).2 ?_⟩
    simp only [cellIndex, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    rw [mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, mul_zero]
    have H : (0 : ℝ) < 3 ^ (h : ℤ) := zpow_pos three_pos _
    constructor <;> linarith only [H]
  have hgeom' (j : Fin d → ℤ) : (v j).scale = residueScale n h r b ∧ n + 2 ≤ (v j).scale ∧
      IsRoot h 1 (v j) L T ∧ IsAdapted n h r b T := by
    have H := leaf_child_roots (d := d) (Nstar := 1) le_rfl n (h := h) (r := r) (b := b) j
    exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1⟩
  have hΩ (j : Fin d → ℤ) (hj : j ∈ cellIndex d 0 h) : (v j).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) := by
    have H := treeWindow_child_sigma M hM.2.2 (n := n) (r := r)
      (V := w) (cV := L) le_rfl .root hhgeom hj
    exact H.2.2.1.trans H.2.2.2.1
  refine ⟨hhmin, hpow, hgeom', hΩ, ?_⟩
  intro A S Rob 𝒟 R hAm hSm hA hroot hpoint
  let X := fun j ↦ rootCountExp M.nu σ CX δcnt ε₀ h T (v j) L
  let F := fun j ↦ leafDriftCoeff Cdr Cδ γ cT cstar h (v j) L
  let ε := ENNReal.ofReal (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹))
  let Q := fun j ↦ childWeight M.nu γ σ cb θ h (v j) 2
  let Y := fun j ω ↦ ε + F j ω * X j ω + Q j ω * (1 + 2 * (F j ω * X j ω))
  let G := fun j ω ↦ (ENNReal.ofReal χ * Y j ω) ^ p * S j ω
  have hX (j : Fin d → ℤ) : (v j).scale ≤ L := (hgeom' j).2.2.1.1
  have hfinite (j : Fin d → ℤ) :
      ∀ᵐ ω ∂completedLaw M, windowCount M.nu σ δcnt ε₀ h T (v j) L ω ≠ ⊤ := by
    have H := hcount M hM hrot hγx h T (v j) (hX j) (CX := CX) (zero_le_one.trans hCX)
      1 (q := 1) le_rfl (by simpa only [Nat.cast_one, one_mul, mul_one] using hCXγ)
    simp only [pow_one, ENNReal.ofReal_one] at H
    exact leaf_windowCount_ne_top M CX δcnt ε₀ h T (v j) L (hX j) (H.trans_lt (by norm_num))
  have hpoint' := hpoint ((Filter.eventually_all_finset s).2 fun j _ ↦ hfinite j)
  have hGm (j : Fin d → ℤ) (hj : j ∈ s) : Measurable[completedSigma M] (G j) := by
    have hFm := (measurable_leafDriftCoeff M Cdr Cδ γ cT cstar h (v j) L).mono
      (outsideSigma_le_completedSigma M _) le_rfl
    have hXm := measurable_leaf_countExp M CX δcnt ε₀ h T (v j) L (hX j)
    have hQm : Measurable[completedSigma M] (Q j) := measurable_const.indicator
      ((sigmaLE_le_completedSigma M _ _) _
        (measurableSet_badEvent M M.nu_pos (fun i ↦ (Annealed.sigmaBar M i).2) cb ((hs j).1 hj)))
    exact ((((measurable_const.add (hFm.mul hXm)).add
      (hQm.mul (measurable_const.add ((hFm.mul hXm).const_mul 2)))).const_mul
      (ENNReal.ofReal χ)).pow_const p).mul (hSm j hj)
  have hG (j : Fin d → ℤ) (hj : j ∈ s) :
      (∫⁻ ω, G j ω ∂completedLaw M) ≤ (2⁻¹ : ℝ≥0∞) ^ p * R := by
    obtain ⟨ι, hι, Ebad, hEbad, hnBad⟩ := hrare ⟨hγ, hγb⟩ hp hrare' M hM hrot hcT₁
      h hh hhN w j ((hs j).1 hj) δcnt T
    let : Countable ι := hι
    let profile := radiusProfile Ct p γ (rStar cT cstar γ h)
    let q := ENNReal.ofReal (2 * p)
    have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 (by linarith only [hp])
    obtain ⟨E, hE, hEn⟩ := exists_leaf_weight_expansion (outsideSigma_le_completedSigma M (v j))
      (measurable_leafDriftCoeff M Cdr Cδ γ cT cstar h (v j) L)
      Ebad hEbad ε CX profile hq ENNReal.ofReal_ne_top
    have hq₂ : 2 * q = ENNReal.ofReal (4 * p) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hq₂] at hEn
    let B₀ := 4 * ENNReal.ofReal (Real.exp CX) * eLpNorm (F j) (ENNReal.ofReal (4 * p)) (completedLaw M)
    have hB₀ : B₀ ≤ ENNReal.ofReal t := by
      have H := hmoment hκ hγ1 hcstar hcT₁ M hM hh (zero_le_one.trans hCdr)
        (zero_le_one.trans hCδ) (show 1 ≤ 4 * p by linarith only [hp]) (v j) L
      refine (mul_le_mul_right H _).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have ht' := (le_div_iff₀ hK).1 hpγ
      rw [← mul_assoc]
      exact (mul_comm K (Real.sqrt (4 * p * γ))).le.trans ht'
    have hbad : Ebad.norm CX profile (ENNReal.ofReal (4 * p)) ≤ ENNReal.ofReal (t / 2) := by
      refine hnBad.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hrareSmall
    have hε : ε ≤ ENNReal.ofReal (2 * t) := ENNReal.ofReal_le_ofReal (by
      rw [mul_add]
      linarith only [hex, hCδt])
    have hsmallE : E.norm CX profile q ≤ ENNReal.ofReal (4 * t) := by
      refine hEn.trans ((add_le_add (add_le_add hε hB₀)
        (mul_le_mul' hbad (add_le_add_right (mul_le_mul_right hB₀ 2) 1))).trans ?_)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) ht.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [ht.le, ht₂, mul_nonneg ht.le (sub_nonneg.2 ht₂)])
    have hcap : ENNReal.ofReal χ * (ENNReal.ofReal (Real.sqrt 8 * Ctr) * E.norm CX profile q) ≤ 2⁻¹ := by
      refine (mul_le_mul_right (mul_le_mul_right hsmallE _) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hχ, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_inv_of_pos two_pos]
      congr 1
      rw [← mul_assoc χ (Real.sqrt 8 * Ctr)]
      change B * (4 * t) = 2⁻¹
      dsimp only [t]
      field_simp
      norm_num
    have hhR := hroot j hj (Y j) _ E
      (fun i ↦ ⟨(hE i).1.trans (by omega), (hE i).2.1.trans (by decide)⟩)
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact leaf_scale_weighted_moment (μ := completedLaw M) hp0.le hcap hhR
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have H := leaf_lintegral_le_of_child_averages (μ := completedLaw M) s hs₀' hp
    (ENNReal.ofReal (χ * Csl)) 𝒟 ((2⁻¹ : ℝ≥0∞) ^ p * R) Rob A G
    (fun j hj ↦ (hAm j hj).aemeasurable) (fun j hj ↦ (hGm j hj).aemeasurable) hpoint' hA hG
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hi, ← ENNReal.rpow_mul,
    show p * (1 / p) = 1 by rw [mul_comm, one_div_mul_cancel hp0.ne'], ENNReal.rpow_one] at H

/-- `leaf_integrated_of_root_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem leaf_integrated_of_root (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {Csl Cex cb Hmin ε₀ δcnt CX Cdr Ctr Cδ₀ CfrR : ℝ}
    (hCex : 1 ≤ Cex) (hcb : cb ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (hCdr : 1 ≤ Cdr) (hCtr : 1 ≤ Ctr)
    (hCδ₀ : 1 ≤ Cδ₀) {κ : ℝ} (hκ : κ ∈ Set.Ioo (2 / 3) 1) {N : ℕ}
    (hNs : splitRareExponent d CX 32 + max 1 (20 * Real.log 3 / κ) <
      N * (1 / 65536) * Real.log 3)
    (hN4 : max (splitRareExponent d CX 32 * κ / Real.log 3 + 20)
      (splitRareExponent d CX 32 / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cδ ≥ Cδ₀, ∃ Ct ≥ CfrR, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ cT ∈ Set.Ioc 0 cb,
    ∀ {c γ p : ℝ}, c ∈ Set.Ioc 0 1 → (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r b : ℕ),
    let L := residueScale n h r ((b : ℤ) + 1)
    let w := baseWindow d L
    let v := childWindow h w
    let T := (Finset.range (b + 1)).image (fun k : ℕ ↦ residueScale n h r k)
    let σ := sigmaBar M
    let θ := thetaOne cT cstar γ h
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    Hmin ≤ (h : ℝ) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧
    (∀ j, (v j).scale = residueScale n h r b ∧ n + 2 ≤ (v j).scale ∧
      IsRoot h 1 (v j) L T ∧ IsAdapted n h r b T) ∧
    (∀ j ∈ cellIndex d 0 h, (v j).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3)) ∧
    ∀ (A S : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞) (Rob : (ℤ → ShellField d) → ℝ≥0∞)
      (𝒟 R : ℝ≥0∞), (∀ j ∈ s, Measurable[completedSigma M] (A j)) →
      (∀ j ∈ s, Measurable[completedSigma M] (S j)) →
      (∀ j ∈ s, ∫⁻ ω, A j ω ∂completedLaw M ≤ 𝒟) →
      (∀ j ∈ s, ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
        (E : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T (v j) L (1 / 65536)
          (rStar cT cstar γ h) ι Y),
        (∀ α, (E.index α).factors.length ≤ 4096 * N + 8 ∧ (E.index α).rate ≤ 32) →
        ∫⁻ ω, Y ω ^ p * S j ω ∂completedLaw M ≤
          (ENNReal.ofReal (Real.sqrt 8 * Ctr) * E.norm CX
            (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p * R) →
      ((∀ᵐ ω ∂completedLaw M, ∀ j ∈ s, windowCount M.nu σ δcnt ε₀ h T (v j) L ω ≠ ⊤) →
        ∀ᵐ ω ∂completedLaw M,
          let ε := ENNReal.ofReal (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹))
          let X := fun j ↦ leafDriftCoeff Cdr Cδ γ cT cstar h (v j) L ω *
            rootCountExp M.nu σ CX δcnt ε₀ h T (v j) L ω
          let Y := fun j ↦ ε + X j + childWeight M.nu γ σ cb θ h (v j) 2 ω * (1 + 2 * X j)
          Rob ω ^ (1 / p) ≤ ENNReal.ofReal (chiConstant d * Csl) *
              ((∑ j ∈ s, A j ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
            ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p * S j ω) /
              (s.card : ℝ≥0∞)) ^ (1 / p)) →
      (∫⁻ ω, Rob ω ∂completedLaw M) ^ (1 / p) ≤
        ENNReal.ofReal (chiConstant d * Csl) * 𝒟 ^ (1 / p) + 2⁻¹ * R ^ (1 / p) := by
  obtain ⟨hNpow, hNcap⟩ := max_lt_iff.mp hN4
  obtain ⟨Cδ, hCδ, Ct, hCt, γ₀, hg, H⟩ := leaf_integrated_of_root_of_rarePower d hd hcstar
    (β := 1 / 4) hCex hcb hε₀ hδcnt hCX hCdr hCtr hCδ₀ hκ hNs ⟨by norm_num, le_rfl⟩
    (by simpa only [one_div_mul_eq_div] using hNpow) hNcap
  refine ⟨Cδ, hCδ, Ct, hCt, γ₀, hg, ?_⟩
  intro cT hcT c γ p hc hr M hM hrot h hh
  exact H cT hcT ⟨hr.1, hr.2.1⟩ hr.2.2.1 (sqrt_mul_le_quarter_power_of_range hκ.1 hr.1
    (hr.2.1.trans hg.2) (zero_le_one.trans hr.2.2.1) hc.2 hr.2.2.2 hh) M hM hrot h hh

end AnomalousScaling.Weighted
