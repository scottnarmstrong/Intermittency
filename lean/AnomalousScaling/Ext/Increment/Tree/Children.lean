module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Interfaces.WeightedChildren
import AnomalousScaling.Ext.Increment.Tree.Level
import AnomalousScaling.Ext.Increment.Tree.Pair
import AnomalousScaling.Ext.Increment.Tree.Robust
import AnomalousScaling.Ext.Increment.Tree.Root
import AnomalousScaling.Weighted.Children.Minkowski
import AnomalousScaling.Weighted.Children.PiExpansion
import AnomalousScaling.Weighted.Children.Steps
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Split.BandWeight
import AnomalousScaling.Weighted.Split.CountMoment
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Insertion at the children, for observables

The last assertion of AZ Lemma `l.inc.tree` (`sections/14-increments.tex`): the proof of
Proposition p.wt.children (`sections/08-weighted.tex:717-735`) for an observable of windows. One
step of the recursion at `V`, then the bound at each child regarded as the root of its own tree.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- **The last assertion of AZ Lemma `l.inc.tree`**: for `b ≥ 1` and `Y` as in Proposition
p.wt.children, `E[Y^p S'*_V] ≤ (C M)^p 𝖬'_{b-2}`, with the constant `K = 3^{C_b} C_b` in `𝖬'`. -/
theorem observable_children :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∃ Cδ₀ ≥ (1 : ℝ), ∀ {Cb : ℝ}, 1 ≤ Cb → ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
  ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) r, r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ (b : ℕ), 1 ≤ b → ∀ (V : Window d), V.scale = residueScale n h r b →
    let rs := rStar cT cstar γ h
  ∀ (csharp : ℤ), V.scale ≤ csharp → csharp ≤ V.scale + ((Nstar : ℤ) - 1) * h →
  ∀ (Mb : ℝ), 0 ≤ Mb →
  ∀ (T : Finset ℤ), IsMarkedScales h T → IsAdapted n h r (b - 1) T →
  ∀ Y : (ℤ → ShellField d) → ℝ≥0∞,
    (∀ z' ∈ cellIndex d 0 h, ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T (childWindow h V z')
        csharp s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar ∧ (E.index α).factors.length + 3 * N ≤ D) ∧
        E.norm CX (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal (8 * p)) ≤
          ENNReal.ofReal Mb) →
    ∫⁻ ω, Y ω ^ p * obsMaximal O (sigmaBar M) Cδ V (coeffField M.nu V.scale ω)
        ∂completedLaw M ≤
      ENNReal.ofReal (C * Mb) ^ p *
        obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 2) := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Ctr, hCtr, cbT, hcbT, Cδ₀, hCδ₀, Hchild⟩ := observable_child_root d hd hcstar
  obtain ⟨Csl, hCsl, Cex, hCex, cbR, hcbR, Hrec⟩ := exists_observable_oneLevel d hd hcstar.1
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  refine ⟨min cbT cbR, ⟨lt_min hcbT.1 hcbR.1, (min_le_left ..).trans hcbT.2⟩, Cδ₀, hCδ₀,
    fun {Cb} hCb Cδ hCδ' cT hcT ↦ ?_⟩
  have hCδ := hCδ₀.trans hCδ'
  have hcTT : cT ∈ Set.Ioc 0 cbT := ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  have hcTR : cT ∈ Set.Ioc 0 cbR := ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩
  have hcT1 : cT ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcT.1, hcTT.2.trans hcbT.2⟩
  intro ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨splitRareExponent d CX aStar, fun Estar N D hE hNs hN4 hD ↦ ?_⟩
  obtain ⟨CfrC, -, Hchild⟩ := Hchild hCb hκ hs₀ hCX hδ hε Nstar aStar D N hNstar (by omega) hE
    hNs hN4
  refine ⟨max CfrC 1, le_max_right .., fun Ct hCt ↦ ?_⟩
  have hCtC : CfrC ≤ Ct := (le_max_left ..).trans hCt
  have hCt1 : 1 ≤ Ct := (le_max_right ..).trans hCt
  obtain ⟨cC, hcC, Hchild⟩ := Hchild (Cδ := Cδ) hCδ' hcTT hCtC
  have hE₂ : (2 + (d : ℝ)) * Real.log 3 ≤ Estar := by
    refine le_trans (le_add_of_nonneg_right ?_) hE
    have := zero_le_one.trans hCX
    positivity
  obtain ⟨cP, hcP, HPi⟩ := exists_wtChildren_badPolynomial_expansion_of_one_le d hd hcstar hκ hs₀ hcT1 hCt1
    hcbR.1 hNstar D hE₂ hNs hN4
  obtain ⟨γB, hγB, Hband⟩ := exists_eLpNorm_childBandWeight_le_of_one_le d hcstar.1 hκ.1 hcT.1
  obtain ⟨γH, hγH, _, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  obtain ⟨γh, hγh, -, Hh⟩ := Range.exists_block_length_threshold hκ.1 (max Cex 1)
    (a := 1) one_pos 1 (c' := 1 / 2) (by norm_num)
  have hCsl0 : 0 ≤ Csl := zero_le_one.trans hCsl
  have hCex0 : 0 ≤ Cex := zero_le_one.trans hCex
  have hCtr0 : 0 ≤ Ctr := zero_le_one.trans hCtr
  let A : ℝ := Csl * chiConstant d + 3 * Cex + 2
  have hA0 : 0 ≤ A := add_nonneg (add_nonneg (mul_nonneg hCsl0 hχ)
    (mul_nonneg (by norm_num) hCex0)) zero_le_two
  let C₁ : ℝ := A * (9 * Ctr)
  refine ⟨max 1 C₁, min cC cP, le_max_left .., ⟨lt_min hcC.1 hcP.1, (min_le_left ..).trans hcC.2⟩,
    fun c hc ↦ ?_⟩
  obtain ⟨γC, hγC, Hchild⟩ := Hchild c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  obtain ⟨γP, hγP, HPi⟩ := HPi c ⟨hc.1, hc.2.trans (min_le_right ..)⟩
  have hc1 : c ≤ 1 := hc.2.trans ((min_le_left ..).trans hcC.2)
  let γ₀ : ℝ := min γC (min γP (min γB (min γh γH)))
  have hγ₀C : γ₀ ≤ γC := min_le_left ..
  refine ⟨γ₀, ⟨lt_min hγC.1 (lt_min hγP.1 (lt_min hγB.1 (lt_min hγh hγH))),
    hγ₀C.trans hγC.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase b hb V hV' rs csharp hc₁ hc₂
    Mb hMb T hT hadapt Y hY
  have hgamma : M.gamma = γ := hM.1
  subst hgamma
  have hγ : 0 < M.gamma := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrange : ∀ g, γ₀ ≤ g → (M.gamma, p) ∈ pressureRange κ c g :=
    fun g hg ↦ ⟨hγ, hr.2.1.trans hg, hr.2.2⟩
  have hγle : γ₀ ≤ γP ∧ γ₀ ≤ γB ∧ γ₀ ≤ γh ∧ γ₀ ≤ γH := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [γ₀, min_le_iff, le_refl, true_or, or_true]
  have hγ256 : M.gamma ≤ 1 / 256 := hr.2.1.trans (hγ₀C.trans hγC.2)
  obtain ⟨hhlarge, hhsmall⟩ := Hh M.gamma hγ (hr.2.1.trans hγle.2.2.1) h hh
  have hgeom := hheight M.gamma hγ (hr.2.1.trans hγle.2.2.2) h hh
  have hCexh : Cex ≤ (h : ℝ) := (le_max_left ..).trans hhlarge
  have hh1 : (1 : ℝ) ≤ h := (le_max_right ..).trans hhlarge
  rw [Real.rpow_one, Real.rpow_one] at hhsmall
  have hn : n + 2 ≤ V.scale - h := by
    have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (h : ℤ) ≤ (b : ℤ) * h := le_mul_of_one_le_left (Int.natCast_nonneg _) h1
    rw [hV', residueScale]
    omega
  have hchildScale : V.scale - (h : ℤ) = residueScale n h r ((b - 1 : ℕ) : ℤ) := by
    rw [hV', residueScale, residueScale, Nat.cast_sub hb]
    push_cast
    ring
  have hchildT : V.scale - (h : ℤ) ∈ T := by
    rw [hchildScale]
    rcases Nat.eq_zero_or_pos (b - 1) with h0 | h0
    · rw [h0]
      exact hadapt.2 h0
    · exact hadapt.1 (b - 1) h0 le_rfl
  have hfin := finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)
  have hne : hfin.toFinset.Nonempty := by
    refine ⟨0, hfin.mem_toFinset.2 ?_⟩
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (h : ℤ) := zpow_pos three_pos _
    simp only [cellIndex, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero, Pi.smul_apply,
      smul_eq_mul, mul_zero, mem_openCubeSet_originCube_iff]
    exact fun _ ↦ ⟨mul_neg_of_neg_of_pos (by norm_num) h3, mul_pos (by norm_num) h3⟩
  have hroot : ∀ z' : Fin d → ℤ, IsRoot h Nstar (childWindow h V z') csharp T := fun z' ↦ by
    refine ⟨?_, ?_, hchildT, hT⟩
    · change V.scale - (h : ℤ) ≤ csharp
      omega
    · change csharp ≤ V.scale - (h : ℤ) + (Nstar : ℤ) * h
      rw [sub_one_mul] at hc₂
      omega
  -- the expansions at the children
  choose ι hι E hE hEn using fun z' : cellIndex d 0 h ↦ hY z' z'.2
  have : Finite (cellIndex d 0 h) := hfin.to_subtype
  have hZfm : ∀ (z' : cellIndex d 0 h) (α : ι z'), Measurable[completedSigma M]
      (((E z').index α).eval
        (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (childWindow h V z') csharp)
        (rootError M.nu M.gamma (sigmaBar M) (childWindow h V z') csharp s₀ rs)) := fun z' α ↦
    (measurable_pureFactor M M.nu_pos M.gamma (σbar := sigmaBar M)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T (childWindow h V z')
      (hroot z').1 s₀ rs ((E z').index α)).mono (sigmaLE_le_completedSigma M _ _) le_rfl
  -- a measurable majorant of `Y` with the same expansions
  obtain ⟨Yh, hYhm, hYle, hYh⟩ := wtChildren_majorant (J := cellIndex d 0 h)
    (m := completedSigma M) (μ := completedLaw M)
    (fun z' ↦ outsideSigma_le_completedSigma M (childWindow h V z')) (ι := ι) E hZfm
  -- the main assertion
  let σ : ℤ → ℝ := sigmaBar M
  let θ : ℝ := thetaOne cT cstar M.gamma h
  let Mm := obsRobustMax M O M.gamma θ (3 ^ Cb * Cb) n h r p ((b : ℤ) - 2)
  let Kc : ℝ≥0∞ := 9 * (ENNReal.ofReal Ctr * Mm ^ (1 / p)) * ENNReal.ofReal Mb
  have hnv : ∀ z' : Fin d → ℤ, n + 2 ≤ (childWindow h V z').scale := fun _ ↦ hn
  have hmeas : ∀ (l : ℤ) (x : Vec d) (i j : Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ coeffField M.nu l ω x i j := fun l x i j ↦
    (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)
  have hB : ∀ z' : Fin d → ℤ, ∃ B : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] B ∧
      (∀ ω, obsFlat O σ Cδ M.nu V.scale (childWindow h V z') ω ≤ B ω) ∧
      ∀ (Y' : (ℤ → ShellField d) → ℝ≥0∞) (κ' : Type) [Countable κ']
        (F : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T (childWindow h V z') csharp s₀
          (rStar cT cstar M.gamma h) κ' Y'),
        (∀ α, (F.index α).factors.length ≤ D ∧ (F.index α).rate ≤ aStar) →
        F.norm CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h)) (ENNReal.ofReal (4 * p)) ≤
          ENNReal.ofReal Mb →
        ∫⁻ ω, Y' ω ^ p * B ω ∂completedLaw M ≤ Kc ^ p := fun z' ↦ by
    obtain ⟨B, hBm, hB, H⟩ := Hchild (hrange γC hγ₀C) M hM hrot h hh n r hrh O hO hbase (b - 1)
      (childWindow h V z') hchildScale csharp T (hroot z')
      ⟨fun a ha1 ha ↦ hadapt.1 a ha1 ha, hadapt.2⟩ V.scale (sub_le_self _ (Int.natCast_nonneg h))
    refine ⟨B, hBm, hB, fun Y' κ' _ F hF hFn ↦ ?_⟩
    have h1 := H Y' κ' F hF
    rw [show ((b - 1 : ℕ) : ℤ) - 1 = (b : ℤ) - 2 by omega] at h1
    exact h1.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hFn) hp0.le)
  choose Bf hBm hBf hKchild using hB
  let Af : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun z' ↦
    obsFlatAffine O M.nu V.scale (childWindow h V z')
  let Zb : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun z' ω ↦
    ENNReal.ofReal (badConstant d h) *
      {ω | θ / 2 < windowShellSum M.gamma V.scale (childWindow h V z') ω}.indicator
        (fun _ ↦ 1) ω
  let Pf : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun z' ω ↦
    ENNReal.ofReal (badPolynomial M.nu σ cbR N h (childWindow h V z') ω)
  have hZbout : ∀ z', Measurable[outsideSigma M (childWindow h V z')] (Zb z') := fun z' ↦ by
    have h1 := measurable_windowShellSum_outsideSigma M M.gamma V.scale (childWindow h V z')
    let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M (childWindow h V z')
    exact (measurable_const.indicator (measurableSet_lt measurable_const h1)).const_mul _
  have hPfm : ∀ z' ∈ hfin.toFinset, Measurable[completedSigma M] (Pf z') := fun z' hz' ↦ by
    have h1 := measurable_badPolynomial M M.nu_pos (σbar := σ)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) cbR N (h := h) (w := V) (hfin.mem_toFinset.1 hz')
    exact (h1.mono (sigmaLE_le_completedSigma M _ _) le_rfl).ennreal_ofReal
  have hpow : (((h : ℝ) + 1) * M.gamma ^ 10) ≤ 1 := by
    have h1 : M.gamma ^ 10 ≤ M.gamma :=
      pow_le_of_le_one hγ.le (hγ256.trans (by norm_num)) (by norm_num)
    have h2 : ((h : ℝ) + 1) * M.gamma ^ 10 ≤ (2 * h) * M.gamma :=
      mul_le_mul (by linarith only [hh1]) h1 (pow_nonneg hγ.le _) (by positivity)
    linarith only [h2, hhsmall]
  -- the three integrals at each child
  have hthree : ∀ z' ∈ hfin.toFinset,
      ∫⁻ ω, Yh ω ^ p * Bf z' ω ∂completedLaw M ≤ Kc ^ p ∧
      ∫⁻ ω, (Zb z' ω * Yh ω) ^ p * Bf z' ω ∂completedLaw M ≤ Kc ^ p ∧
      ∫⁻ ω, (Yh ω * Pf z' ω) ^ p * Bf z' ω ∂completedLaw M ≤ Kc ^ p := by
    intro z' hz'
    let w : cellIndex d 0 h := ⟨z', hfin.mem_toFinset.1 hz'⟩
    have := hι w
    let F : RootExpansion M M.nu M.gamma σ CX δcnt ε₀ h T (childWindow h V z') csharp s₀
        (rStar cT cstar M.gamma h) (ι w) Yh :=
      ⟨(E w).coeff, (E w).measurable_coeff, (E w).index, Filter.Eventually.of_forall (hYh w)⟩
    have hF8 : F.norm CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
        (ENNReal.ofReal (8 * p)) ≤ ENNReal.ofReal Mb := hEn w
    obtain ⟨κ', _, G, hG, hGn⟩ := HPi (hrange γP hγle.1) M hM hrot h hh (childWindow h V z')
      csharp T (hroot z') CX δcnt ε₀
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hGn1 := (hGn (8 * p) ⟨by linarith only [hp],
      mul_le_mul_of_nonneg_right (by linarith only [hD0]) hp0.le⟩).trans
      (ENNReal.ofReal_le_one.2 hpow)
    have hZn : eLpNorm (Zb z') (ENNReal.ofReal (8 * p)) (completedLaw M) ≤ 1 := by
      have h1 := Hband hc1 (hrange γB hγle.2.1) M hM h hh (childWindow h V z') cbR
      have e1 : (childWindow h V z').scale + (h : ℤ) = V.scale := sub_add_cancel _ _
      simp only [childWeight, Matrix.cons_val_one, Matrix.cons_val_zero, childWeightBound,
        e1] at h1
      have h2 : eLpNorm (Zb z') (ENNReal.ofReal (8 * p)) (completedLaw M) ≤
          ENNReal.ofReal (badConstant d h) * ENNReal.ofReal (M.gamma / badConstant d h) := by
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
          ((hZbout z').mono (outsideSigma_le_completedSigma M _) le_rfl).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (mul_le_mul' le_rfl h1)
        simp only [enorm_eq_self, Zb, θ]
        exact le_rfl
      refine h2.trans ?_
      rw [← ENNReal.ofReal_mul (badConstant_pos _ _).le,
        mul_div_cancel₀ _ (badConstant_pos _ _).ne']
      exact ENNReal.ofReal_le_one.2 (hγ256.trans (by norm_num))
    exact wtChildren_three_of_one_le (outsideSigma_le_completedSigma M _) F G hp
      (fun α ↦ ⟨(hE w α).2, (hE w α).1.2.1⟩) (fun α ↦ (hE w α).1.2.2) hF8 hG hGn1
      (hZbout z') hZn (hKchild z')
  -- one step of the recursion at `V`
  let Gf := obsFlat O σ Cδ M.nu V.scale V
  have hYG : ∫⁻ ω, Yh ω ^ p * Gf ω ∂completedLaw M ≤
      ((ENNReal.ofReal Csl * ENNReal.ofReal (chiConstant d) + ENNReal.ofReal (3 * Cex) + 2) *
        Kc) ^ p := by
    refine wtChildren_lintegral_recursion_le (μ := completedLaw M) hfin.toFinset hne hp hYhm
      (A := Af) (B := Bf) (Z := Zb) (P := Pf) (fun z' _ ↦ ?_) (fun z' _ ↦ ?_)
      (fun z' _ ↦ (hZbout z').mono (outsideSigma_le_completedSigma M _) le_rfl) hPfm
      (fun ω ↦ ?_) (fun z' _ ω ↦ ?_) (fun z' hz' ↦ (hthree z' hz').1)
      (fun z' hz' ↦ (hthree z' hz').2.1) fun z' hz' ↦ (hthree z' hz').2.2
    · exact (hO.measurable_obsFlatAffine (mΩ := MeasurableSpace.pi) M.nu_pos (hnv z')
        fun l _ x _ i j ↦ hmeas l x i j).mono (pi_le_completedSigma M) le_rfl
    · exact hBm z'
    · have hrec := Hrec hκ ⟨hγ, hγ256⟩ hp M hM hCδ hcTR hh hCexh hgeom hO
        (top := V.scale) V hn le_rfl ω
      dsimp only at hrec
      refine hrec.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
        (Finset.sum_le_sum fun z' _ ↦ mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp0.le) (hBf z' ω)) _)
        (one_div_pos.2 hp0).le))
      have h1 := wtChildren_recursionWeight_le M.nu σ (γ := M.gamma) (cstar := cstar) hcT.1.le
        hcbR.1 hCex0 hCδ N (h := h) (by exact_mod_cast hh1) V (childWindow h V z') ω
      exact h1
    · refine Finset.sup_le fun l hl' ↦ ?_
      exact (hO.obsAffine_le_obsMaximal hp0 (hnv z') σ Cδ _).trans (mul_le_mul' le_rfl
        ((Finset.le_sup (f := fun l ↦ obsMaximal O σ Cδ (childWindow h V z')
          (coeffField M.nu l ω)) hl').trans (hBf z' ω)))
  have hG : ∀ ω, obsMaximal O σ Cδ V (coeffField M.nu V.scale ω) = Gf ω := fun ω ↦ by
    change _ = obsFlat O σ Cδ M.nu V.scale V ω
    rw [obsFlat, Finset.Icc_self, Finset.sup_singleton]
  simp only [σ] at hG
  simp only [hG]
  refine (lintegral_mono_ae (hYle.mono fun ω hω ↦
    mul_le_mul' (ENNReal.rpow_le_rpow hω hp0.le) le_rfl)).trans (hYG.trans ?_)
  have hAe : ENNReal.ofReal Csl * ENNReal.ofReal (chiConstant d) + ENNReal.ofReal (3 * Cex) + 2 =
      ENNReal.ofReal A := by
    change _ = ENNReal.ofReal (Csl * chiConstant d + 3 * Cex + 2)
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hCsl0 hχ) (mul_nonneg (by norm_num) hCex0))
      zero_le_two, ENNReal.ofReal_add (mul_nonneg hCsl0 hχ) (mul_nonneg (by norm_num) hCex0),
      ENNReal.ofReal_mul hCsl0, ENNReal.ofReal_ofNat]
  have hR : (Mm ^ (1 / p)) ^ p = Mm := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  rw [hAe]
  calc (ENNReal.ofReal A * Kc) ^ p
      = (ENNReal.ofReal (C₁ * Mb) * Mm ^ (1 / p)) ^ p := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA0,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        congr 1
        dsimp only [Kc]
        ring
    _ = ENNReal.ofReal (C₁ * Mb) ^ p * Mm := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hR]
    _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right ..) hMb)) hp0.le) _

end AnomalousScaling.Weighted
