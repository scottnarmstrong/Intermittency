module

public import AnomalousScaling.Weighted.Base.Conditional
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Weighted.Base.LocalError
import AnomalousScaling.Weighted.Base.Maximal
import AnomalousScaling.Weighted.Base.SolutionHolder
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# The bottom-window bound

AZ Lemma `l.wt.base` (08:338–343). The flat observable is finite almost
surely, its square is integrable, and its conditional second moment obeys
the stated polynomial bound in the upper-shell sum. The same event and the same
envelope give the interior Hölder bound of Lemma `l.inc.base` (14:38) for all normalized pairs of a
rotated window at once.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root Cutoff

private theorem base_smallness {C B cstar csep : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hcstar : 0 < cstar) (hcsep : 0 < csep) :
    ∃ b > (0 : ℝ), ∀ (γ : ℝ) (h : ℕ), 0 < γ → 2 ≤ h → |Real.log γ| ≤ 2 * h →
      γ * (h : ℝ) ^ 3 ≤ b →
      γ ≤ C⁻¹ * cstar ^ (10 : ℕ) ∧
      γ * |Real.log γ| ^ (2 : ℕ) ≤ (1 / 32 : ℝ) ^ (3 / 2 : ℝ) * cstar ^ (2 : ℕ) * (csep / h) ∧
      4 * B ≤ baseThreshold cstar γ (csep / h) := by
  let D := (1 / 32 : ℝ) * csep * Real.sqrt cstar
  let P := (1 / 32 : ℝ) ^ (3 / 2 : ℝ) * cstar ^ (2 : ℕ) * csep
  have hD : 0 < D := by dsimp only [D]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  let b := min (C⁻¹ * cstar ^ (10 : ℕ)) (min (P / 4) ((D / (4 * B)) ^ 2))
  refine ⟨b, lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  intro γ h hγ hh hlog hsmall
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh₀ : 0 < (h : ℝ) := zero_lt_one.trans_le hh1
  have hγ₂ : γ * (h : ℝ) ^ 2 ≤ b := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh1 (show 2 ≤ 3 by omega)) hγ.le).trans hsmall
  have hγ₁ : γ ≤ b := (le_mul_of_one_le_right hγ.le (one_le_pow₀ hh1)).trans hsmall
  refine ⟨hγ₁.trans (min_le_left _ _), ?_, ?_⟩
  · have hlog' := pow_le_pow_left₀ (abs_nonneg _) hlog 2
    have hs := mul_le_mul_of_nonneg_left hlog' (mul_nonneg hγ.le hh₀.le)
    have hb : γ * (h : ℝ) ^ 3 ≤ P / 4 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [← mul_div_assoc, le_div_iff₀ hh₀]
    change γ * |Real.log γ| ^ 2 * (h : ℝ) ≤ P
    nlinarith only [hs, hb]
  · have hsq : (Real.sqrt γ * (h : ℝ)) ^ 2 ≤ (D / (4 * B)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ.le]
      exact hγ₂.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hroot := le_of_sq_le_sq hsq (by positivity : 0 ≤ D / (4 * B))
    have ht : 4 * B * (Real.sqrt γ * (h : ℝ)) ≤ D :=
      (le_div_iff₀' (by positivity : 0 < 4 * B)).1 hroot
    have ht' := (le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hγ) hh₀)).2 ht
    convert ht' using 1
    unfold baseThreshold
    dsimp only [D]
    ring

private theorem cutoffSubAverage_skew {d : ℕ} (η : CutoffSample d) (z : Vec d) (L i : ℤ) :
    matTranspose (volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y)) =
      -volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y) := by
  refine matTranspose_volumeAverageMat_of_skew (cube_isDomain z i).1.measurableSet fun y _ ↦ ?_
  have hcut (j : ℤ) : cutoffSum j η.1 = ⇑(cutoff j η) := by rw [cutoffSum, dite_eq_left η.property]
  rw [hcut L, hcut i]
  simp only [matTranspose, Matrix.transpose_sub, cutoff_skew]
  abel

private theorem latticeCubeSet_mono_scale {d : ℕ} {m k l : ℤ} (hk : k ≤ l) :
    latticeCubeSet d m k ⊆ latticeCubeSet d m l := by
  intro v hv
  change triadicLatticePoint m v ∈ openCubeSet (originCube d k) at hv
  change triadicLatticePoint m v ∈ openCubeSet (originCube d l)
  rw [mem_openCubeSet_originCube_iff] at hv ⊢
  have hp : (3 : ℝ) ^ k ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) hk
  exact fun i ↦ ⟨by linarith only [(hv i).1, hp], by linarith only [(hv i).2, hp]⟩

/-- The probability-one bounds on local errors can be read on a common event
for all lattice centers and local scales needed by the iteration. -/
private theorem ae_base_lattice {d : ℕ} {μ : Measure (ShellSeq d)} {l k : ℤ} (hk : k ≤ l)
    {P : ℤ → Vec d → ShellSeq d → Prop}
    (hP : ∀ i ≤ l, ∀ z ∈ openCubeSet (originCube d l), ∀ᵐ ω ∂μ, P i z ω) :
    ∀ᵐ ω ∂μ, ∀ j ≤ l - 1, ∀ v ∈ latticeCubeSet d (j - 1) k,
      ∀ i ∈ Finset.Icc j (l - 1), P i (triadicLatticePoint (j - 1) v) ω := by
  refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun hj ↦ ae_all_iff.2 fun v ↦
    ae_all_iff.2 fun hv ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun hi ↦ ?_
  exact hP i ((Finset.mem_Icc.1 hi).2.trans (by omega)) _ (latticeCubeSet_mono_scale hk hv)

/-- The sample of a window: one event of probability one carries the local errors at all
lattice centres of the window, and every variable below the `p`th power of the envelope
`A exp(A(𝗁_w + Z))` has the conditional second moment of Step 5. -/
private theorem exists_base_sample (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ E > (0 : ℝ), ∀ csep ∈ Set.Ioc (0 : ℝ) 1, ∀ A ≥ (1 : ℝ),
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ (κ : ℝ), 2 / 3 < κ →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ c → ∀ (p : ℝ), 1 ≤ p →
      let h := (blockLength κ γ).toNat
      p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ (cT : ℝ), 0 < cT → cT ≤ 1 → ∀ (top : ℤ) (w : Window d), w.scale ≤ top →
      2 ≤ h ∧ ∃ depth Z : ShellSeq d → ℕ,
        let X := fun ω ↦ (A * Real.exp (A * ((depth ω : ℝ) + Z ω))) ^ p
        (∀ᵐ ω ∂M.P.toMeasure,
          let η := windowSample M w ω
          η.1 = envPull (w.rot : Mat d) w.centre ω ∧
          BaseScalesGood M w.scale (csep / h) η (Z ω) ∧
          ∀ j ≤ w.scale - 1, ∀ v ∈ latticeCubeSet d (j - 1) w.scale,
            ∀ i ∈ Finset.Icc j (w.scale - 1), i ≤ w.scale - (depth ω : ℤ) →
              η ∈ baseLocalGood M w.scale (csep / h) i (triadicLatticePoint (j - 1) v) →
              ∀ L ∈ Finset.Icc w.scale top,
                homogErrorS (1 / 32) 1 (triadicLatticePoint (j - 1) v) i
                  (fun x ↦ coeffField M.nu L η.1 x -
                    volumeAverageMat (cube (triadicLatticePoint (j - 1) v) i)
                      (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y))
                  (sigmaBar M i) ≤ E * (csep / h)) ∧
        @AEStronglyMeasurable _ ℝ _ (completedSigma M) _ X (completedLaw M) ∧
        ∀ S : ShellSeq d → ℝ, @AEStronglyMeasurable _ ℝ _ (completedSigma M) _ S (completedLaw M) →
          (∀ᵐ ω ∂completedLaw M, 0 ≤ S ω ∧ S ω ≤ X ω) →
          Integrable (fun ω ↦ S ω ^ 2) (completedLaw M) ∧
          ∀ᵐ ω ∂completedLaw M,
            Real.sqrt ((completedLaw M)[(fun ω ↦ S ω ^ 2) | outsideSigma M w] ω) ≤
              C ^ p * (1 + windowShellSum γ top w ω / thetaOne cT cstar γ h) ^ (C * p) := by
  obtain ⟨E, hE, B, hB, herror⟩ := exists_baseLocalError_le d
  refine ⟨E, hE, fun csep hcsep A hA ↦ ?_⟩
  obtain ⟨b, hb, hsmall⟩ := base_smallness hE hB hcstar.1 hcsep.1
  obtain ⟨cZ, hcZ, hZ⟩ := windowMinScale_ae d cstar hcstar.1 csep hcsep.1 hcsep.2
  obtain ⟨cI, C, hcI, hC, hI⟩ :=
    windowBase_integrable_sq_condExp_sqrt_le d cstar hcstar.1 csep hcsep.1 hcsep.2 A hA
  obtain ⟨cF, _, hcF, _, hF⟩ :=
    windowBase_condExp_le d cstar hcstar.1 csep hcsep.1 hcsep.2 A hA
  let c := min (1 / 256) (min b (min cZ (min cI cF)))
  refine ⟨C, hC, c, by dsimp only [c]; positivity, ?_⟩
  intro κ hκ γ M hM hrot hγ p hp h hp' cT hcT hcT' top w htop
  obtain ⟨hγeq, hcstareq, hrange⟩ := hM
  obtain ⟨hcmax, hc_b, hc_z, hc_i, hc_f⟩ : c ≤ 1 / 256 ∧ c ≤ b ∧ c ≤ cZ ∧ c ≤ cI ∧ c ≤ cF := by
    have h0 : c ≤ min (1 / 256) (min b (min cZ (min cI cF))) := le_rfl
    simpa only [le_min_iff] using h0
  have hγ₀' : 0 < γ := hγeq ▸ M.shellPrefix.gamma_pos
  have hγmax : γ ≤ 1 / 256 := hγ.trans hcmax
  have hhcast : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ := by
    dsimp only [h, blockLength]
    exact Int.toNat_of_nonneg (Int.ceil_nonneg (by
      exact mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  have hh : 2 ≤ h := (show 2 ≤ 4 by decide).trans (Range.four_le_block_length hγ₀' hγmax hκ hhcast)
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hγsmall : γ * (h : ℝ) ^ 3 ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < γ * (h : ℝ) ^ 3)).1 (hp.trans hp')
    simpa only [one_mul] using h
  have hlog := Range.abs_log_le_inv_mul_block_length hγ₀' (hγmax.trans (by norm_num)) hκ hhcast
  obtain ⟨hgate, hcap, htail⟩ := hsmall γ h hγ₀' hh (hlog.1.trans hlog.2) (hγsmall.trans hc_b)
  let δ := csep / (h : ℝ)
  let t := baseThreshold cstar γ δ
  have hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hcsep.1 hh₀, (div_le_iff₀ hh₀).2 (by linarith only [hcsep.2, show (2 : ℝ) ≤ h by exact_mod_cast hh])⟩
  let depth := fun ω ↦ windowDepth γ t (windowShellSum γ top w ω)
  let Z := windowMinScale M w δ
  have hErr := herror M hrot (by simpa only [hγeq, hcstareq] using hgate)
    (by simpa only [hγeq] using hγmax) δ hδ (by simpa only [hγeq, hcstareq] using hcap)
    (by simpa only [hγeq, hcstareq] using htail) w top htop
  simp only [hγeq, hcstareq] at hErr
  have hErr' := ae_base_lattice le_rfl hErr
  have hZ' := hZ M hcstareq hrot h hh (by simpa only [hγeq] using hγsmall.trans hc_z) w
  have hpc {x : ℝ} (hx : c ≤ x) : p ≤ x / (M.gamma * (h : ℝ) ^ 3) := by
    rw [hγeq]
    exact hp'.trans (div_le_div_of_nonneg_right hx (by positivity))
  refine ⟨hh, depth, Z, ?_, ?_, fun S hS hle ↦ ?_⟩
  · filter_upwards [hErr', hZ', windowSample_ae M w] with ω hω hωZ hωenv
    exact ⟨hωenv, hωZ, hω⟩
  · have hF' := (hF M hcstareq hrot hrange h hh cT hcT hcT' p hp (hpc hc_f) w top).1
    refine ((hF'.aestronglyMeasurable.aemeasurable.pow_const (1 / 2 : ℝ)).congr
      (ae_of_all _ fun ω ↦ ?_)).aestronglyMeasurable
    dsimp only [depth, Z, t, δ]
    rw [hγeq, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · simpa only [hγeq, hcstareq] using
      hI M hcstareq hrot hrange h hh cT hcT hcT' p hp (hpc hc_i) w top
        S hS (by simpa only [hγeq, hcstareq] using hle)

/-- Lemma `l.wt.base` (08:338–343), with finiteness of the square stated
explicitly. The proof applies to every window in the indicated scale
interval, in particular to the windows of the tree in the lemma. -/
theorem exists_bottomWindow_conditionalSecondMoment_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ (κ : ℝ), 2 / 3 < κ → κ < 1 →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ c → ∀ (p : ℝ), 1 ≤ p →
      let h := (blockLength κ γ).toNat
      p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (cT : ℝ), 0 < cT → cT ≤ 1 →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      ∀ (n top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 2 →
      let S := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      (∀ᵐ ω ∂completedLaw M, S ω ≠ ∞) ∧
      Integrable (fun ω ↦ (S ω).toReal ^ 2) (completedLaw M) ∧
      ∀ᵐ ω ∂completedLaw M,
        Real.sqrt ((completedLaw M)[(fun ω ↦ (S ω).toReal ^ 2) | outsideSigma M w] ω) ≤
          C ^ p * (1 + windowShellSum γ top w ω / thetaOne cT cstar γ h) ^ (C * p) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨E, hE, H⟩ := exists_base_sample d cstar hcstar
  obtain ⟨γ₀, hγ₀, csep, hcsep, A, hA, hmax⟩ := exists_baseMaximalObservable_le d hcstar.1 hE
  obtain ⟨C, hC, c, hc, H⟩ := H csep hcsep A hA
  refine ⟨C, hC, min γ₀ c, lt_min hγ₀ hc, ?_⟩
  intro κ hκ _ γ M hM hrot hγ p hp h hp' Cδ hCδ cT hcT hcT' e' he n top w hn htop hgap S
  have hγ₀' : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hh, depth, Z, hae, -, hI⟩ := H κ hκ γ M hM hrot (hγ.trans (min_le_right _ _)) p hp
    (hp'.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
    cT hcT hcT' top w htop
  have hS : ∀ᵐ ω ∂M.P.toMeasure, S ω ≤ ENNReal.ofReal
      ((A * Real.exp (A * ((depth ω : ℝ) + Z ω))) ^ p) := by
    filter_upwards [hae] with ω ⟨hωenv, hωZ, hω⟩
    let η := windowSample M w ω
    refine Finset.sup_le fun L hL ↦ ?_
    change maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu L ω) ≤ _
    rw [maximalObservable_rigidPull _ _ _ _ hn, rigidPull_coeffField w.rot.2, ← hωenv]
    exact hmax γ M hM (hγ.trans (min_le_left _ _))
      h hh Cδ hCδ hn hgap η (depth ω) (Z ω) hωZ (coeffField M.nu L η.1)
      (coeffField_isUniformlyElliptic M.nu_pos L η.1 (cube_isDomain _ _).2.1)
      (fun z i ↦ volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y))
      (fun z i ↦ cutoffSubAverage_skew η z L i)
      (fun j hj v hv i hi hidepth hloc ↦
        hω j hj v (latticeCubeSet_mono_scale (by omega) hv) i hi hidepth hloc L hL)
      e' he.le p (by linarith only [hp])
  have hS' : ∀ᵐ ω ∂completedLaw M, S ω ≤ ENNReal.ofReal
      ((A * Real.exp (A * ((depth ω : ℝ) + Z ω))) ^ p) := ae_iff.2 (ae_iff.1 hS)
  refine ⟨hS'.mono fun ω hω ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω, ?_⟩
  have hSm : Measurable S := measurable_flatObservable M.nu_pos _ _ e' hn (by linarith only [hp])
    (fun L _ x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu L))
  refine hI (fun ω ↦ (S ω).toReal)
    (hSm.ennreal_toReal.mono (pi_le_completedSigma M) le_rfl).aestronglyMeasurable ?_
  filter_upwards [hS'] with ω hω
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
  rwa [ENNReal.toReal_ofReal (by positivity)] at H

/-- **Lemma `l.inc.base`** (14:38), in the coordinates of the window: one random constant `X` bounds
the `C^{0,1-1/h}` seminorms on `R(x + □_{l-1})` of all normalized admissible pairs, for all cutoffs
up to the top, and `X^p` has the conditional second moment of Lemma `l.wt.base`. There is no
restriction on the scale of the window. -/
theorem exists_window_holder_conditionalSecondMoment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ (κ : ℝ), 2 / 3 < κ →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ c → ∀ (p : ℝ), 1 ≤ p →
      let h := (blockLength κ γ).toNat
      p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (cT : ℝ), 0 < cT → cT ≤ 1 →
      ∀ (top : ℤ) (w : Window d), w.scale ≤ top →
      ∃ X : ShellSeq d → ℝ, (∀ ω, 1 ≤ X ω) ∧
        @AEStronglyMeasurable _ ℝ _ (completedSigma M) _ (fun ω ↦ X ω ^ p) (completedLaw M) ∧
        (∀ S : ShellSeq d → ℝ,
          @AEStronglyMeasurable _ ℝ _ (completedSigma M) _ S (completedLaw M) →
          (∀ᵐ ω ∂completedLaw M, 0 ≤ S ω ∧ S ω ≤ X ω ^ p) →
          Integrable (fun ω ↦ S ω ^ 2) (completedLaw M) ∧
          ∀ᵐ ω ∂completedLaw M,
            Real.sqrt ((completedLaw M)[(fun ω ↦ S ω ^ 2) | outsideSigma M w] ω) ≤
              C ^ p * (1 + windowShellSum γ top w ω / thetaOne cT cstar γ h) ^ (C * p)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ L ∈ Finset.Icc w.scale top,
          ∀ (u : H1Function w.carrier) (g : Vec d → Vec d),
            IsAdmissiblePair w (coeffField M.nu L ω) u g →
            normalizedSize (sigmaBar M) Cδ w.scale w.carrier u.toFun g ≤ 1 →
            ∃ f : Vec d → ℝ,
              f =ᵐ[volume.restrict (cube (0 : Vec d) (w.scale - 1))]
                (fun x ↦ u.toFun (matVecMul (w.rot : Mat d) (x + w.centre))) ∧
              HolderSeminormBoundOn (cube (0 : Vec d) (w.scale - 1)) (1 - (h : ℝ)⁻¹)
                (X ω * (3 : ℝ) ^ ((h : ℝ)⁻¹ * w.scale)) f := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨E, hE, H⟩ := exists_base_sample d cstar hcstar
  obtain ⟨γ₀, hγ₀, csep, hcsep, A, hA, hhold⟩ :=
    exists_baseSolution_holder_on_interior_cube d hcstar.1 hE
  obtain ⟨C, hC, c, hc, H⟩ := H csep hcsep A hA
  refine ⟨C, hC, min γ₀ c, lt_min hγ₀ hc, ?_⟩
  intro κ hκ γ M hM hrot hγ p hp h hp' Cδ hCδ cT hcT hcT' top w htop
  have hγ₀' : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hh, depth, Z, hae, hXm, hI⟩ := H κ hκ γ M hM hrot (hγ.trans (min_le_right _ _)) p hp
    (hp'.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
    cT hcT hcT' top w htop
  refine ⟨fun ω ↦ A * Real.exp (A * ((depth ω : ℝ) + Z ω)), fun ω ↦
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity)), hXm, hI, ?_⟩
  filter_upwards [hae] with ω ⟨hωenv, hωZ, hω⟩ L hL u g hu hN
  let η := windowSample M w ω
  have hV : cube (0 : Vec d) w.scale =
      (fun z ↦ matVecMul (w.rot : Mat d) (z + w.centre)) ⁻¹' w.carrier :=
    (carrier_baseWindow w.scale).symm.trans (carrier_baseWindow_eq_preimage w)
  obtain ⟨u', hval, -, hg', hsol', hN'⟩ :=
    exists_pair_rigidPull w.rot.2 hV (sigmaBar M) Cδ w.scale hu.1 hu.2
  rw [rigidPull_coeffField w.rot.2, ← hωenv] at hsol'
  obtain ⟨f, hf, hhf⟩ := hhold γ M hM (hγ.trans (min_le_left _ _)) h hh Cδ hCδ
    (k := w.scale - 1) (by omega) le_rfl η (depth ω) (Z ω) hωZ (coeffField M.nu L η.1)
    (coeffField_isUniformlyElliptic M.nu_pos L η.1 (cube_isDomain _ _).2.1)
    (fun z i ↦ volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y))
    (fun z i ↦ cutoffSubAverage_skew η z L i)
    (fun j hj v hv i hi hidepth hloc ↦
      hω j hj v (latticeCubeSet_mono_scale (by omega) hv) i hi hidepth hloc L hL)
    _ hg' u' hsol' (hN'.trans hN)
  exact ⟨f, hf.trans (Filter.EventuallyEq.of_eq hval), hhf⟩

/-- The order-two specialization. -/
theorem exists_bottomWindow_conditionalSecondMoment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ (κ : ℝ), 2 / 3 < κ → κ < 1 →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ c → ∀ (p : ℝ), 2 ≤ p →
      let h := (blockLength κ γ).toNat
      p ≤ c / (γ * (h : ℝ) ^ 3) →
      ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (cT : ℝ), 0 < cT → cT ≤ 1 →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      ∀ (n top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 2 →
      let S := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      (∀ᵐ ω ∂completedLaw M, S ω ≠ ∞) ∧
      Integrable (fun ω ↦ (S ω).toReal ^ 2) (completedLaw M) ∧
      ∀ᵐ ω ∂completedLaw M,
        Real.sqrt ((completedLaw M)[(fun ω ↦ (S ω).toReal ^ 2) | outsideSigma M w] ω) ≤
          C ^ p * (1 + windowShellSum γ top w ω / thetaOne cT cstar γ h) ^ (C * p) := by
  obtain ⟨C, hC, c, hc, h⟩ :=
    exists_bottomWindow_conditionalSecondMoment_of_one_le d hd cstar hcstar
  exact ⟨C, hC, c, hc, fun κ hκ hκ' γ M hM hrot hγ p hp ↦
    h κ hκ hκ' γ M hM hrot hγ p (one_le_two.trans hp)⟩

end AnomalousScaling.Weighted
