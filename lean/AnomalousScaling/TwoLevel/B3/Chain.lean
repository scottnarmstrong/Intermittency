module

public import AnomalousScaling.Block.Defect12.Chain
public import AnomalousScaling.TwoLevel.B3.Forcing
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy

/-!
# The slope of a difference along a chain of cubes

AZ proof of Theorem `t.two.level`(b), Step 3 (`sections/09-two-levels.tex:528-546`). Lemma
`l.two.chain`(c) is applied on cubes of a domain cube `D`, with `F = u₀ - ℓ₀ - ψ₀`; its bound
`d_Q` is `AnomalousScaling.Block.blkDefectR`. The first part of Lemma `l.two.chain`(a) then sums along
concentric cubes. If `F ∈ H¹₀(D)` the harmonic function on `D` vanishes, and the chain starts at
`D` by volume comparison.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
  (normalizedL2On_sub_volumeAverage_le isDivFormWeakSolutionOn_restrict)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc)
open AnomalousScaling.Block (blkDefectR blkDefectR_nonneg)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The two equations of Lemma `l.two.chain`(c) on a domain cube `D = x + □_M`. -/
@[expose] def IsChainData (s ν σ : ℝ) (x : Vec d) (M : ℤ) (a : CoeffField d)
    (ℓ u ψ : H1Function (cube x M)) (G₁ G₂ : Vec d → Vec d) : Prop :=
  IsUniformlyElliptic (cube x M) a ∧
    (∀ᵐ p ∂volume.restrict (cube x M), symmPart (a p) = ν • (1 : Mat d)) ∧
    (∃ e : Vec d, ℓ.grad =ᵐ[volume.restrict (cube x M)] fun _ ↦ e) ∧
    IsFracField s (cube x M) G₁ ∧ MemVectorL2 (cube x M) G₂ ∧
    IsDivFormWeakSolutionOn a (cube x M) u G₁ ∧
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x M) ψ (G₁ - G₂)

/-- Lemma `l.two.chain`(c) on a cube `Q = y + □_i` of the domain: a harmonic function within
`C d_Q` of `u₀ - ℓ₀ - ψ₀`, which vanishes if the latter is in `H¹₀(Q)`. -/
private theorem twoB3_exists_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν σ : ℝ), 0 < ν → 0 < σ → ∀ (x : Vec d) (M : ℤ) (a : CoeffField d)
      (ℓ u ψ : H1Function (cube x M)) (G₁ G₂ : Vec d → Vec d),
      IsChainData s ν σ x M a ℓ u ψ G₁ G₂ →
      ∀ (y : Vec d) (i : ℤ), cube y i ⊆ cube x M →
        let F : Vec d → ℝ := fun p ↦ u.toFun p - ℓ.toFun p - ψ.toFun p
        ∃ H : H1Function (cube y i), IsWeaklyHarmonicOn (cube y i) H ∧
          ((∃ w : H10Function (cube y i),
            w.toH1Function.toFun =ᵐ[volume.restrict (cube y i)] F) → H = 0) ∧
          (3 : ℝ) ^ (-i) * normalizedL2On (cube y i) (fun p ↦ F p - H.toFun p) ≤
            C * blkDefectR s σ ν y i a u.grad G₁ G₂ := by
  obtain ⟨C, hC, hsplit⟩ := exists_chain_harmonic_split d hd hs hs8
  refine ⟨C, hC, fun ν σ hν hσ x M a ℓ u ψ G₁ G₂ ⟨ha, hsymm, ⟨e, he⟩, hG₁, hG₂, hu, hψ⟩
    y i hsub ↦ ?_⟩
  intro F
  have hopen : IsOpen (cube y i) := (compare_cube_domain y i).1.isOpen
  have hrestr := Measure.restrict_mono (μ := volume) hsub le_rfl
  have hfrac : fracSeminorm s (cube y i) G₁ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hG₁.2)
      (AnomalousScaling.FirstOrder.foFracSeminorm_subset_le hsub (volume_cube_pos x M).ne'
        (volume_cube_lt_top x M).ne s G₁)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.div_ne_top (volume_cube_lt_top x M).ne (volume_cube_pos y i).ne')
  obtain ⟨H, hharm, hzero, hbound⟩ := hsplit y i a (compare_isUniformlyElliptic_mono ha hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hsymm) σ hσ (ℓ.restrict hopen hsub)
    ⟨e, ae_restrict_of_ae_restrict_of_subset hsub he⟩ G₁ G₂ (hG₁.1.mono_measure hrestr)
    hfrac (hG₂.mono_measure hrestr) (u.restrict hopen hsub) (ψ.restrict hopen hsub)
    (isDivFormWeakSolutionOn_restrict hopen hsub hu)
    (isDivFormWeakSolutionOn_restrict hopen hsub hψ)
  exact ⟨H, hharm, hzero, hbound.trans_eq (congrArg _ (AnomalousScaling.Block.blkDefectR_eq _ _ _ _ _ _ _ _ _).symm)⟩

/-- The first part of Lemma `l.two.chain`(a) with the bounds of (c) on the cubes `y + □_l`,
`l₀ < l ≤ l₁`, of a domain cube. The data `G₂` may depend on the cube. -/
theorem exists_slope_chain_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν σ : ℝ), 0 < ν → 0 < σ → ∀ (x : Vec d) (M : ℤ) (a : CoeffField d)
      (ℓ u ψ : H1Function (cube x M)) (G₁ : Vec d → Vec d) (G₂ : ℤ → Vec d → Vec d)
      (y : Vec d) (l₀ l₁ : ℤ), l₀ < l₁ → cube y l₁ ⊆ cube x M →
      (∀ l ∈ Finset.Ioc l₀ l₁, IsChainData s ν σ x M a ℓ u ψ G₁ (G₂ l)) →
      let F : Vec d → ℝ := fun p ↦ u.toFun p - ℓ.toFun p - ψ.toFun p
      ∀ (h₀ : MemLp F 2 (volume.restrict (cube y l₀)))
        (h₁ : MemLp F 2 (volume.restrict (cube y l₁))),
        affineExcessScaled l₀ (cube y l₀) F +
            vecNorm (affineSlope (cube y l₀) (isBox_cube y l₀).affineDomain (h₀.toLp F) -
              affineSlope (cube y l₁) (isBox_cube y l₁).affineDomain (h₁.toLp F)) ≤
          C * (affineExcessScaled l₁ (cube y l₁) F +
            ∑ l ∈ Finset.Ioc l₀ l₁, blkDefectR s σ ν y l a u.grad G₁ (G₂ l)) := by
  obtain ⟨Cs, hCs, hstep⟩ := twoB3_exists_step d hd hs hs8
  obtain ⟨Cc, hCc, hchain⟩ := exists_cube_chain_bound_real d
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc
  refine ⟨Cc * (1 + Cs), mul_pos (zero_lt_one.trans_le hCc) (by linarith only [hCs]),
    fun ν σ hν hσ x M a ℓ u ψ G₁ G₂ y l₀ l₁ hlt hsub hdata ↦ ?_⟩
  intro F h₀ h₁
  set r : ℤ → ℝ := fun l ↦ blkDefectR s σ ν y l a u.grad G₁ (G₂ l) with hr
  have hnest : ∀ l ≤ l₁, cube y l ⊆ cube x M := fun l hl ↦
    (chainA_cube_subset y hl).trans hsub
  have hFD : MemLp F 2 (volume.restrict (cube x M)) := (u.memL2.sub ℓ.memL2).sub ψ.memL2
  have hv : ∀ l : ℤ, ∃ v : Vec d → ℝ, l ∈ Finset.Ioc l₀ l₁ →
      InnerProductSpace.HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube y l) ∧
      MemLp (fun p ↦ F p - v p) 2 (volume.restrict (cube y l)) ∧
      (3 : ℝ) ^ (-l) * normalizedL2On (cube y l) (fun p ↦ F p - v p) ≤ Cs * r l := by
    intro l
    by_cases hl : l ∈ Finset.Ioc l₀ l₁
    swap
    · exact ⟨0, fun h ↦ (hl h).elim⟩
    have hl' := (Finset.mem_Ioc.1 hl).2
    have hopen : IsOpen (cube y l) := (compare_cube_domain y l).1.isOpen
    obtain ⟨H, hharm, -, hbound⟩ := hstep ν σ hν hσ x M a ℓ u ψ G₁ (G₂ l) (hdata l hl) y l
      (hnest l hl')
    obtain ⟨v, hvharm, hvae⟩ :=
      Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.exists_harmonicRepresentative_full
        hopen hharm
    have hae : (fun p ↦ F p - H.toFun p) =ᵐ[volume.restrict (cube y l)] fun p ↦ F p - v p := by
      filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem hopen.measurableSet] with p hp hpm
      rw [hp, Set.indicator_of_mem hpm]
    have hFl := hFD.mono_measure (Measure.restrict_mono (hnest l hl') le_rfl)
    refine ⟨v, fun _ ↦ ⟨hvharm, (hFl.sub H.memL2).ae_eq hae, ?_⟩⟩
    have hnorm : normalizedL2On (cube y l) (fun p ↦ F p - v p) =
        normalizedL2On (cube y l) (fun p ↦ F p - H.toFun p) := by
      unfold normalizedL2On volumeAverage
      congr 2
      exact integral_congr_ae (hae.mono fun p hp ↦ congrArg (· ^ 2) hp.symm)
    rw [hnorm]
    exact hbound
  choose v hv using hv
  have h := hchain y l₀ l₁ hlt F h₁ v (fun l hl ↦ (hv l hl).1) fun l hl ↦ (hv l hl).2.1
  have hE : ∀ l : ℤ, 0 ≤ affineExcessScaled l (cube y l) F := fun l ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hbot : affineExcessScaled l₀ (cube y l₀) F ≤
      ∑ l ∈ Finset.Icc l₀ l₁, affineExcessScaled l (cube y l) F :=
    Finset.single_le_sum (f := fun l ↦ affineExcessScaled l (cube y l) F)
      (fun l _ ↦ hE l) (Finset.left_mem_Icc.2 hlt.le)
  refine (add_le_add hbot le_rfl).trans (h.trans ?_)
  have hr0 : 0 ≤ ∑ l ∈ Finset.Ioc l₀ l₁, r l :=
    Finset.sum_nonneg fun l _ ↦ blkDefectR_nonneg hs hσ.le _ _ _ _ _ _ _
  have hsum := Finset.sum_le_sum fun l hl ↦ (hv l hl).2.2
  rw [← Finset.mul_sum] at hsum
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCc0
  have h1 := mul_nonneg hCs.le (hE l₁)
  linarith only [hsum, hr0, h1]

/-- The chain from a domain cube `D = x + □_M` on which `F = u₀ - ℓ₀ - ψ₀ ∈ H¹₀(D)`: the excess
and the slope of `F` on `y + □_{l₀}` are bounded by `d_D` and the `d_Q` of the cubes
`y + □_l`, `l₀ < l < M`. -/
theorem exists_zeroTrace_chain_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν σ : ℝ), 0 < ν → 0 < σ → ∀ (x : Vec d) (M : ℤ) (a : CoeffField d)
      (ℓ u ψ : H1Function (cube x M)) (G₁ G₂ : Vec d → Vec d) (y : Vec d) (l₀ : ℤ),
      l₀ < M - 1 → cube y (M - 1) ⊆ cube x M → IsChainData s ν σ x M a ℓ u ψ G₁ G₂ →
      let F : Vec d → ℝ := fun p ↦ u.toFun p - ℓ.toFun p - ψ.toFun p
      (∃ w : H10Function (cube x M), w.toH1Function.toFun =ᵐ[volume.restrict (cube x M)] F) →
      ∀ h₀ : MemLp F 2 (volume.restrict (cube y l₀)),
        affineExcessScaled l₀ (cube y l₀) F +
            vecNorm (affineSlope (cube y l₀) (isBox_cube y l₀).affineDomain (h₀.toLp F)) ≤
          C * (blkDefectR s σ ν x M a u.grad G₁ G₂ +
            ∑ l ∈ Finset.Ioc l₀ (M - 1), blkDefectR s σ ν y l a u.grad G₁ G₂) := by
  obtain ⟨Cs, hCs, hstep⟩ := twoB3_exists_step d hd hs hs8
  obtain ⟨Cc, hCc, hchain⟩ := exists_slope_chain_bound d hd hs hs8
  set P : ℝ := 3 * Real.sqrt (3 ^ d) with hP
  have hP0 : 0 ≤ P := by positivity
  set A : ℝ := (Cc + 15) * (P * Cs) + Cc with hA
  have hA0 : 0 < A := by
    have : 0 ≤ (Cc + 15) * (P * Cs) :=
      mul_nonneg (by linarith only [hCc]) (mul_nonneg hP0 hCs.le)
    linarith only [hA, this, hCc]
  refine ⟨A, hA0, fun ν σ hν hσ x M a ℓ u ψ G₁ G₂ y l₀ hlt hsub hdata ↦ ?_⟩
  intro F hF₀ h₀
  set rD := blkDefectR s σ ν x M a u.grad G₁ G₂ with hrD
  set R := ∑ l ∈ Finset.Ioc l₀ (M - 1), blkDefectR s σ ν y l a u.grad G₁ G₂ with hR
  have hrD0 : 0 ≤ rD := blkDefectR_nonneg hs hσ.le _ _ _ _ _ _ _
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun l _ ↦ blkDefectR_nonneg hs hσ.le _ _ _ _ _ _ _
  have hFD : MemLp F 2 (volume.restrict (cube x M)) := (u.memL2.sub ℓ.memL2).sub ψ.memL2
  have htop : MemLp F 2 (volume.restrict (cube y (M - 1))) :=
    hFD.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- the domain cube: the harmonic function vanishes
  have hD : (3 : ℝ) ^ (-M) * normalizedL2On (cube x M) F ≤ Cs * rD := by
    obtain ⟨H, -, hzero, hbound⟩ := hstep ν σ hν hσ x M a ℓ u ψ G₁ G₂ hdata x M subset_rfl
    have hH := hzero hF₀
    subst hH
    simpa only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] using hbound
  -- volume comparison to `y + □_{M-1}`
  have hfin : IsFiniteMeasure (volume.restrict (cube y (M - 1))) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  have hvD := (compare_cube_domain x M).2.2.2
  have hvQ := (compare_cube_domain y (M - 1)).2.2.2
  have hD0 : 0 < (volume (cube x M)).toReal := hvD ▸ pow_pos (zpow_pos three_pos _) _
  have hQ0 : 0 < (volume (cube y (M - 1))).toReal := hvQ ▸ pow_pos (zpow_pos three_pos _) _
  have hratio : (volume (cube x M)).toReal / (volume (cube y (M - 1))).toReal = 3 ^ d := by
    have h : (3 : ℝ) ^ M = 3 ^ (M - 1) * 3 := by
      rw [← zpow_add_one₀ (three_ne_zero' ℝ), sub_add_cancel]
    rw [hvD, hvQ, h, mul_pow, mul_div_cancel_left₀]
    exact (pow_pos (zpow_pos three_pos _) _).ne'
  have hosc : cubeOscillation (cube y (M - 1)) (M - 1) F ≤ P * (Cs * rD) := by
    have h1 : normalizedL2On (cube y (M - 1))
        (fun p ↦ F p - volumeAverage (cube y (M - 1)) F) ≤ normalizedL2On (cube y (M - 1)) F := by
      refine (normalizedL2On_sub_volumeAverage_le
        (compare_cube_domain y (M - 1)).1.isOpen.measurableSet hQ0 (volume_cube_lt_top _ _).ne
        (htop.integrable one_le_two) htop.integrable_sq 0).trans_eq ?_
      simp only [sub_zero]
    have h2 := normalizedL2On_le_of_subset (f := F) hsub hD0 hQ0 hFD.integrable_sq
    rw [hratio] at h2
    have h3m : (3 : ℝ) ^ (-(M - 1)) = 3 * 3 ^ (-M) := by
      rw [show -(M - 1) = -M + 1 by ring, zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
    rw [cubeOscillation, h3m]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hD hP0)
    rw [hP]
    ring
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (isBox_cube y (M - 1)).affineDomain htop
  have hpyth := (two_pyth (isBox_cube y (M - 1)) htop hc).1
  rw [← vecNorm_sq_eq_vecNormSq] at hpyth
  set E := affineExcessScaled (M - 1) (cube y (M - 1)) F with hE
  set g := affineSlope (cube y (M - 1)) (isBox_cube y (M - 1)).affineDomain (htop.toLp F) with hg
  set Mt := cubeOscillation (cube y (M - 1)) (M - 1) F with hMt
  have hE0 : 0 ≤ E := mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  have hMt0 : 0 ≤ Mt := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hgM : vecNorm g ≤ 14 * Mt := by
    refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
    nlinarith only [hpyth, sq_nonneg E, sq_nonneg Mt]
  have hEM : E ≤ Mt := by
    refine (sq_le_sq₀ hE0 hMt0).1 ?_
    nlinarith only [hpyth, sq_nonneg (vecNorm g)]
  have h := hchain ν σ hν hσ x M a ℓ u ψ G₁ (fun _ ↦ G₂) y l₀ (M - 1) hlt hsub
    (fun _ _ ↦ hdata) h₀ htop
  rw [← hE, ← hg, ← hR] at h
  set g₀ := affineSlope (cube y l₀) (isBox_cube y l₀).affineDomain (h₀.toLp F) with hg₀
  have htri : vecNorm g₀ ≤ vecNorm (g₀ - g) + vecNorm g := by
    have h := chain_vecNorm_add_le (g₀ - g) g
    rwa [sub_add_cancel] at h
  have hCc0 : 0 ≤ Cc := hCc.le
  have h1 := mul_le_mul_of_nonneg_left (hEM.trans hosc)
    (add_nonneg hCc0 (by norm_num : (0 : ℝ) ≤ 15))
  have h2 := mul_le_mul_of_nonneg_left hosc (by norm_num : (0 : ℝ) ≤ 14)
  have h3 : 0 ≤ Cc * rD := mul_nonneg hCc0 hrD0
  have h4 : 0 ≤ (Cc + 15) * (P * Cs) * R :=
    mul_nonneg (mul_nonneg (by linarith only [hCc0]) (mul_nonneg hP0 hCs.le)) hR0
  have h5 : 0 ≤ P * (Cs * rD) := mul_nonneg hP0 (mul_nonneg hCs.le hrD0)
  have hCcE : Cc * E ≤ Cc * (P * (Cs * rD)) :=
    mul_le_mul_of_nonneg_left (hEM.trans hosc) hCc0
  rw [hA]
  linarith only [h, htri, hgM, h2, hCcE, h3, h4, h5]

end AnomalousScaling.TwoLevel
