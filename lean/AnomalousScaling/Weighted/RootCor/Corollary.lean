module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Tree.Estimate
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Weighted moments at the root

AZ Corollary `c.wt.root` (`sections/08-weighted.tex:633-646`). The decompositions of the tree are
those of Lemma `l.wt.split`, and the sizes are integrated with Lemma `l.wt.sizes`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Minkowski's inequality for countably many nonnegative functions. -/
private theorem wtRootCor_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, (∑' i, f i ω) ^ p ∂μ) ^ (1 / p) ≤ ∑' i, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : ∀ s : Finset ι, (∫⁻ ω, (∑ i ∈ s, f i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hp0]
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (ENNReal.lintegral_Lp_add_le (hf a).aemeasurable
          (s.measurable_fun_sum fun i _ ↦ hf i).aemeasurable hp).trans (add_le_add le_rfl ih)
  have hpow : ∀ ω, (∑' i, f i ω) ^ p = ⨆ s : Finset ι, (∑ i ∈ s, f i ω) ^ p := fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  have hmono : Monotone fun (s : Finset ι) ω ↦ (∑ i ∈ s, f i ω) ^ p := fun s t hst ω ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hst) hp0.le
  rw [one_div, ENNReal.rpow_inv_le_iff hp0]
  simp_rw [hpow]
  rw [lintegral_iSup_directed_of_measurable
    (fun s ↦ (s.measurable_fun_sum fun i _ ↦ hf i).pow_const p) hmono.directed_le]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  exact (hsum s).trans (ENNReal.sum_le_tsum s)

/-- At the top window `x_V = 0`, so that `Φ(x_V) = 1`. -/
private theorem phiWeight_top_eq_one {d : ℕ} {cT cstar γ csg CΦ p : ℝ} (hcT : 0 ≤ cT) {h : ℕ}
    {V : Window d} {ω : ℤ → ShellField d} :
    phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ V.scale V ω) = 1 := by
  have hθ : 0 ≤ thetaOne cT cstar γ h := by
    unfold thetaOne
    positivity
  have hx : windowShellSum γ V.scale V ω = 0 := by
    rw [windowShellSum, Finset.Ioc_self, Finset.sum_empty]
  rw [hx, phiWeight, psiWeight, ite_eq_right hθ.not_gt,
    max_eq_right (by nlinarith only [sq_nonneg (thetaOne cT cstar γ h)]), mul_zero,
    Real.exp_zero, add_zero]

/-- The integration of an expansion `Y ≤ ∑ F_α Y_α` against a weight `S`: if `F_α` is
`m`-measurable, `E[Y_α^p S | m] ≤ A_α^p M Ξ_α` and `E Ξ_α² ≤ 8`, then
`E[Y^p S] ≤ (√8 ∑ A_α ‖F_α‖_{2p})^p M`. -/
private theorem wtRootCor_integrate {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] (hm : m ≤ m₀) {p : ℝ} (hp : 1 ≤ p) (M : ℝ≥0∞)
    {Y S : Ω → ℝ≥0∞} {F G Ξ : ι → Ω → ℝ≥0∞} {A : ι → ℝ≥0∞} (hS : Measurable S)
    (hF : ∀ α, Measurable[m] (F α)) (hG : ∀ α, Measurable (G α))
    (hΞ : ∀ α, Measurable[m] (Ξ α)) (hY : ∀ᵐ ω ∂μ, Y ω ≤ ∑' α, F α ω * G α ω)
    (hcond : ∀ α, ∀ᵐ ω ∂μ, condLExp m μ (fun η ↦ G α η ^ p * S η) ω ≤ A α ^ p * M * Ξ α ω)
    (h8 : ∀ α, ∫⁻ ω, Ξ α ω ^ (2 : ℝ) ∂μ ≤ 8) :
    ∫⁻ ω, Y ω ^ p * S ω ∂μ ≤
      (ENNReal.ofReal (Real.sqrt 8) *
        ∑' α, A α * eLpNorm (F α) (ENNReal.ofReal (2 * p)) μ) ^ p * M := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := mul_pos two_pos hp0
  have hFm : ∀ α, Measurable (F α) := fun α ↦ (hF α).mono hm le_rfl
  have h8' : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 8) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_ofNat]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt 8) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_sqrt.2 (by norm_num))
  -- one term of the expansion
  have hterm : ∀ α, ∫⁻ ω, (F α ω * G α ω) ^ p * S ω ∂μ ≤
      (ENNReal.ofReal (Real.sqrt 8) *
        (A α * eLpNorm (F α) (ENNReal.ofReal (2 * p)) μ)) ^ p * M := fun α ↦ by
    set N := eLpNorm (F α) (ENNReal.ofReal (2 * p)) μ with hN
    have hFp : Measurable[m] fun ω ↦ F α ω ^ p := (hF α).pow_const p
    have hΞm : Measurable (Ξ α) := (hΞ α).mono hm le_rfl
    have hGS : AEMeasurable (fun ω ↦ G α ω ^ p * S ω) μ :=
      (((hG α).pow_const p).mul hS).aemeasurable
    have hN2 : (∫⁻ ω, (F α ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = N ^ p := by
      have e : N = (∫⁻ ω, F α ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) := by
        rw [hN, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using h2p)
          ENNReal.ofReal_ne_top (hFm α).aestronglyMeasurable, ENNReal.toReal_ofReal h2p.le]
        simp only [enorm_eq_self]
      rw [e, ← ENNReal.rpow_mul, show 1 / (2 * p) * p = 1 / 2 by field_simp]
      simp only [← ENNReal.rpow_mul, mul_comm p]
    have hCS : ∫⁻ ω, F α ω ^ p * Ξ α ω ∂μ ≤ ENNReal.ofReal (Real.sqrt 8) ^ p * N ^ p := by
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        ((hFm α).pow_const p).aemeasurable hΞm.aemeasurable).trans ?_
      rw [hN2, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      refine (ENNReal.rpow_le_rpow (h8 α) (by norm_num)).trans ?_
      rw [h8']
      exact ENNReal.le_rpow_self_of_one_le h1 hp
    calc ∫⁻ ω, (F α ω * G α ω) ^ p * S ω ∂μ
        = ∫⁻ ω, F α ω ^ p * (G α ω ^ p * S ω) ∂μ :=
          lintegral_congr fun ω ↦ by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
      _ = ∫⁻ ω, F α ω ^ p * condLExp m μ (fun η ↦ G α η ^ p * S η) ω ∂μ := by
          rw [← lintegral_condLExp hm μ fun ω ↦ F α ω ^ p * (G α ω ^ p * S ω)]
          exact lintegral_congr_ae (wtCondLExp_mul_of_measurable hm hFp hGS)
      _ ≤ ∫⁻ ω, A α ^ p * M * (F α ω ^ p * Ξ α ω) ∂μ :=
          lintegral_mono_ae <| (hcond α).mono fun ω h ↦
            (mul_le_mul' le_rfl h).trans_eq (mul_left_comm _ _ _)
      _ = A α ^ p * M * ∫⁻ ω, F α ω ^ p * Ξ α ω ∂μ :=
          lintegral_const_mul _ (((hFm α).pow_const p).mul hΞm)
      _ ≤ A α ^ p * M * (ENNReal.ofReal (Real.sqrt 8) ^ p * N ^ p) := mul_le_mul' le_rfl hCS
      _ = _ := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          ring
  -- Minkowski in `L^p` of the measure `S dμ`
  have hdens : ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g ω ∂μ.withDensity S = ∫⁻ ω, g ω * S ω ∂μ := fun g hg ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ hS hg]
    simp only [Pi.mul_apply, mul_comm]
  have hf : ∀ α, Measurable fun ω ↦ F α ω * G α ω := fun α ↦ (hFm α).mul (hG α)
  have hmink := wtRootCor_tsum_le (μ.withDensity S) hp hf
  rw [hdens _ ((Measurable.tsum hf).pow_const p)] at hmink
  simp only [hdens _ ((hf _).pow_const p)] at hmink
  refine (lintegral_mono_ae <| hY.mono fun ω h ↦
    mul_le_mul' (ENNReal.rpow_le_rpow h hp0.le) le_rfl).trans ?_
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x ↦ by
    rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
  have hM : (M ^ (1 / p)) ^ p = M := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  conv_rhs => rw [← hM, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right]
  refine hmink.trans (ENNReal.tsum_le_tsum fun α ↦ ?_)
  refine (ENNReal.rpow_le_rpow (hterm α) (one_div_nonneg.2 hp0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), hroot]

/-- **Corollary `c.wt.root`** (weighted moments at the root, `08:633-646`), from Proposition
`p.wt.tree`, at the orders with `√(pγ) ≤ γ ^ β`. -/
theorem wtRoot_of_rarePower :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → Estar * κ / Real.log 3 + 20 < β * N →
  Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
      (rStar cT cstar γ h) ι Y),
    (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
    ∫⁻ ω, Y ω ^ p * maximalObservable (sigmaBar M) Cδ n e' p V
        (coeffField M.nu (residueScale n h r b) ω) ∂completedLaw M ≤
      (ENNReal.ofReal (Real.sqrt 8 * Ctr) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p *
        robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, -, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, htree⟩ :=
    p_wt_tree_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs₀ hCX hδ hε₀ Nstar aStar D N hNstar hND Estar hcap hNs β hβ hNβ hNcap
  obtain ⟨CfrZ, γZ, -, hγZ, hsizes⟩ := exists_weighted_conditional_sizes_of_rarePower d hd hcstar.1 hκ.1 hβ.1
    hs₀ (ε₀ := ε₀) ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hCX) D aStar
  obtain ⟨CfrT, hCfrT, htree⟩ := htree hκ hs₀ hCX hδ hε₀ Nstar aStar D N hNstar hND hcap hNs
    hβ hNβ hNcap
  refine ⟨max CfrT CfrZ, le_max_of_le_left hCfrT, ?_⟩
  intro Cδ cT Ct hCδ hcT hCt
  have hCtZ : CfrZ ≤ Ct := (le_max_right _ _).trans hCt
  obtain ⟨C', b', hC', hb', γT, hγT, htree⟩ :=
    htree (Cδ := Cδ) (cT := cT) (Ct := Ct) hCδ hcT ((le_max_left _ _).trans hCt)
  refine ⟨min γT γZ, ⟨lt_min hγT.1 hγZ.1, (min_le_left _ _).trans hγT.2⟩, ?_⟩
  intro γ p hrange hp hpow M hM hrot h hh n r hr e' he' b V hV cV T hroot hT Y ι _ E hE
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨ς, -, -, F, hF, htree⟩ :=
    htree ⟨hrange.1, hrange.2.trans (min_le_left _ _)⟩ hp hpow M hM hrot h hh n r hr e' he' b V hV cV V.scale T hroot hT le_rfl
  have htree := htree V .root b hV
  have hcut : treeCutoff h V cV V = cV := ite_eq_left rfl
  have hcutV : V.scale ≤ treeCutoff h V cV V := hcut.symm ▸ hroot.1
  have hsizes := hsizes ⟨hrange.1, hrange.2.trans (min_le_right _ _)⟩ hp hpow M hM hrot
    (cT := cT) (Ct := Ct) hcT.1 hCtZ h hh T V (treeCutoff h V cV V) hcutV
  have hnV : n + 2 ≤ V.scale := by
    rw [hV]
    unfold residueScale
    have : (0 : ℤ) ≤ (b : ℤ) * (h : ℤ) := by positivity
    omega
  -- `S^♭_V = S*_V(a_{m_b})`
  have hflat : ∀ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p V.scale V ω =
      maximalObservable (sigmaBar M) Cδ n e' p V
        (coeffField M.nu (residueScale n h r b) ω) := fun ω ↦ by
    rw [flatObservable, Finset.Icc_self, Finset.sup_singleton, hV]
  have hS : @Measurable _ _ (completedSigma M) _
      fun ω ↦ flatObservable (sigmaBar M) Cδ M.nu n e' p V.scale V ω :=
    measurable_flatObservable (mΩ := completedSigma M) M.nu_pos (sigmaBar M) Cδ e' hnV hp0.le
      fun L _ x _ i j ↦ ((measurable_apply_entry x i j).comp
        (measurable_coeffField M.nu L)).mono (pi_le_completedSigma M) le_rfl
  simp only [← hflat]
  have key := wtRootCor_integrate (m := outsideSigma M V) (m₀ := completedSigma M)
    (μ := completedLaw M) (outsideSigma_le_completedSigma M V) hp
    (robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1))
    (Y := Y) (F := E.coeff)
    (G := fun α ↦ (E.index α).eval
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V (treeCutoff h V cV V))
      (rootError M.nu M.gamma (sigmaBar M) V (treeCutoff h V cV V) s₀ (rStar cT cstar γ h)))
    (A := fun α ↦ ENNReal.ofReal Ctr *
      (E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    (Ξ := fun α ↦
      windowSize (completedLaw M) (outsideSigma M V) p
        ((E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
        ((E.index α).eval
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V (treeCutoff h V cV V))
          (rootError M.nu M.gamma (sigmaBar M) V (treeCutoff h V cV V) s₀
            (rStar cT cstar γ h)))
        (if V.scale = bottomScale n h r b then ∅
          else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset)
        fun z ↦ childSize (completedLaw M) (outsideSigma M V) p CX
          (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal ς)
          ((E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
          (childWeightBound d γ h) (F V z (E.index α)))
    hS E.measurable_coeff
    (fun α ↦ (measurable_pureFactor M M.nu_pos M.gamma
      (fun l ↦ _root_.Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T V
      hcutV s₀ _ (E.index α)).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl)
    (fun α ↦ measurable_windowSize _ _ _ _ _ fun z _ ↦
      measurable_childSize _ inf_le_left _ _ _ _ _ _ _)
    (by rw [hcut]; exact E.dominates)
    (fun α ↦ (htree (E.index α) (hE α).1 (hE α).2).mono fun ω hω ↦ by
      rw [phiWeight_top_eq_one hcT.1.le, ENNReal.ofReal_one, mul_one] at hω
      exact hω)
    (fun α ↦ by
      -- the decompositions at `V`, whose cutoff is `c_V`
      have hbound : ∀ z ∈ (if V.scale = bottomScale n h r b then ∅
          else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset),
          V.scale ≠ bottomScale n h r b ∧ z ∈ cellIndex d 0 h := fun z hz ↦ by
        split_ifs at hz with hbot
        · simp at hz
        · exact ⟨hbot, (Set.Finite.mem_toFinset _).1 hz⟩
      exact (hsizes (E.index α) (hE α).1 (hE α).2 (ENNReal.ofReal ς) (childWeightBound d γ h) _
        (fun z ↦ z)
        (fun z k ↦ F V z (E.index α) k)
        (fun z hz k ↦ (hF V .root (hbound z hz).1 z (hbound z hz).2 _ (hE α).1 (hE α).2 k).1)
        (fun z hz k ↦
          (hF V .root (hbound z hz).1 z (hbound z hz).2 _ (hE α).1 (hE α).2 k).2)).1)
  refine key.trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc, Expansion.norm,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal Ctr)]
  simp only [mul_assoc]

/-- `wtRoot_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem wtRoot_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
      (rStar cT cstar γ h) ι Y),
    (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
    ∫⁻ ω, Y ω ^ p * maximalObservable (sigmaBar M) Cδ n e' p V
        (coeffField M.nu (residueScale n h r b) ω) ∂completedLaw M ≤
      (ENNReal.ofReal (Real.sqrt 8 * Ctr) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p *
        robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hδ₀, H⟩ := wtRoot_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hδ₀,
    fun hκ _ _ _ _ hs hX hδ hε _ _ _ _ hN hND _ hE hNs hN4 ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε _ _ _ _ hN hND hE hNs (β := 1 / 4)
    ⟨by norm_num, le_rfl⟩ (by simpa only [one_div_mul_eq_div] using (max_lt_iff.1 hN4).1)
    (max_lt_iff.1 hN4).2
  exact ⟨Cfr, hCfr, fun hCδ hcT hCt ↦ exists_pressureRange_of_rarePower hκ.1 (H hCδ hcT hCt)⟩

/-- The order-two specialization. -/
theorem wtRoot_of_if (htree : AnomalousScaling.Interfaces.wtTreeStmt) : AnomalousScaling.Interfaces.wtRootStmt := by
  have := htree
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hδ₀, H⟩ := wtRoot_of_one_le d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hδ₀, ?_⟩
  intro s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  refine ⟨Cfr, hCfr, fun hδ hcT hCt ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H hδ hcT hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H c hc
  exact ⟨γ₀, hg, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
