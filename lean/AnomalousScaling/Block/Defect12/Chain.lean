module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Block.Defect12.Harmonic
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderPoincare

/-!
# The chain from the outer cube to the central cell

AZ Lemma `l.blk.defect`, Step 2 (`sections/10-block.tex:75-111`). For `V = x + □_m`,
`u = ℓ + f` solving `-∇·a∇u = ∇·G₁`, and `ψ` solving `-σΔψ = ∇·(G₁ - G₂)`, both with zero trace
corrections, `w = f - ψ` is compared on the cubes `y + □_i`, `n + 1 ≤ i ≤ m - 1`, with harmonic
functions. The result is (e.blk.chain) and the bound
`|(∇w)_{y+□_n}| ≤ C 𝒮`, with `𝒮` as in (e.blk.S). Here `L₀ = n + 2`.

The bounds for the solution of the `σΔ` problem with forcing `G₂` on the bottom cube are those
of `l.two.chain`(c) (`AnomalousScaling/TwoLevel/ChainC/HarmonicSplit.lean`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section4.Provider.ExcessDecay
  (abs_volumeAverage_le_normalizedL2On normalizedL2On_sub_volumeAverage_le
    isDivFormWeakSolutionOn_restrict)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc isAffineMinimizer_congr_ae)
open scoped ENNReal

namespace AnomalousScaling.Block

variable {d : ℕ}

/-- `r_i` of (e.blk.r) (`10:85`), on the cube `y + □_i`: `Du = ∇u`, `G₁ = 𝐆(u)`,
`G₂ = 𝐆(f)`, and `σ = σ̄_{L₀}`. -/
@[expose] noncomputable def blkDefectR [NeZero d] (s σ ν : ℝ) (y : Vec d) (i : ℤ)
    (a : CoeffField d) (Du G₁ G₂ : Vec d → Vec d) : ℝ :=
  homogErrorS (1 / 16) 1 y i a σ * AnomalousScaling.FirstOrder.foEnergy σ ν (cube y i) Du +
    homogErrorS (s / 8) 1 y i a σ * (1 + homogErrorS (s / 8) 1 y i a σ) *
      AnomalousScaling.FirstOrder.foForcing σ s y i G₁ +
    σ⁻¹ * normalizedL2On (cube y i) (fun p ↦ vecNorm (G₂ p))

theorem blkDefectR_nonneg [NeZero d] {s σ : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (ν : ℝ) (y : Vec d)
    (i : ℤ) (a : CoeffField d) (Du G₁ G₂ : Vec d → Vec d) :
    0 ≤ blkDefectR s σ ν y i a Du G₁ G₂ := by
  have h1 := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) 1 y i a σ
  have h2 := homogErrorS_nonneg (d := d) (s := s / 8) (by positivity) 1 y i a σ
  exact add_nonneg (add_nonneg (mul_nonneg h1 (AnomalousScaling.FirstOrder.foEnergy_nonneg _ _ _ _))
    (mul_nonneg (mul_nonneg h2 (by linarith only [h2]))
      (AnomalousScaling.FirstOrder.foForcing_nonneg hσ _ _ _ _)))
    (mul_nonneg (inv_nonneg.2 hσ) (normalizedL2On_nonneg _ _))

theorem blkDefectR_eq [NeZero d] (s σ ν : ℝ) (y : Vec d) (i : ℤ) (a : CoeffField d)
    (Du G₁ G₂ : Vec d → Vec d) :
    blkDefectR s σ ν y i a Du G₁ G₂ =
      homogErrorS (1 / 16) 1 y i a σ * (Real.sqrt σ)⁻¹ *
          (Real.sqrt ν * Real.sqrt (volumeAverage (cube y i) fun q ↦ vecNormSq (Du q))) +
        homogErrorS (s / 8) 1 y i a σ * (1 + homogErrorS (s / 8) 1 y i a σ) * σ⁻¹ *
          ((3 : ℝ) ^ (s * (i : ℝ)) * (fracSeminorm s (cube y i) G₁).toReal) +
        σ⁻¹ * normalizedL2On (cube y i) (fun q ↦ vecNorm (G₂ q)) := by
  have h : normalizedL2On (cube y i) (fun q ↦ vecNorm (Du q)) =
      Real.sqrt (volumeAverage (cube y i) fun q ↦ vecNormSq (Du q)) := by
    unfold normalizedL2On
    simp only [vecNorm_sq_eq_vecNormSq]
  simp only [blkDefectR, AnomalousScaling.FirstOrder.foEnergy, AnomalousScaling.FirstOrder.foForcing, h]
  ring

private theorem blk_volume_cube [NeZero d] (y : Vec d) (k : ℤ) :
    (volume (cube y k)).toReal = ((3 : ℝ) ^ k) ^ d ∧ 0 < (volume (cube y k)).toReal ∧
      volume (cube y k) ≠ ⊤ := by
  have h := AnomalousScaling.compare_cube_domain y k
  exact ⟨h.2.2.2, h.2.2.2 ▸ pow_pos (zpow_pos three_pos _) _, h.2.2.1⟩

private theorem blk_ratio_cube [NeZero d] (y y' : Vec d) (k : ℤ) :
    (volume (cube y (k + 1))).toReal / (volume (cube y' k)).toReal = 3 ^ d := by
  rw [(blk_volume_cube y _).1, (blk_volume_cube y' _).1, zpow_add_one₀ (three_ne_zero' ℝ),
    mul_pow, mul_div_cancel_left₀]
  exact (pow_pos (zpow_pos three_pos _) _).ne'

/-- **Step 2 of Lemma `l.blk.defect`** (`10:75-111`): (e.blk.chain) and
`|(∇w)_{y+□_n}| ≤ C (χ_V + φ_V + ∑_{i=n+1}^{m-1} r_i)`, where `w = f - ψ`. -/
theorem blk_exists_chain_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (n m : ℤ), n + 3 ≤ m → cube y (m - 1) ⊆ cube x m →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube x m) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x m), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ ℓ : H1Function (cube x m),
        (∃ e : Vec d, ℓ.grad =ᵐ[volume.restrict (cube x m)] fun _ ↦ e) →
      ∀ G₁ G₂ : Vec d → Vec d, MemVectorL2 (cube x m) G₁ → fracSeminorm s (cube x m) G₁ ≠ ∞ →
        MemVectorL2 (cube x m) G₂ →
      ∀ f ψ : H10Function (cube x m),
        IsDivFormWeakSolutionOn a (cube x m) (ℓ + f.toH1Function) G₁ →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x m) ψ.toH1Function (G₁ - G₂) →
        let w : Vec d → ℝ := fun p ↦ f.toH1Function.toFun p - ψ.toH1Function.toFun p
        let r : ℤ → ℝ := fun i ↦ blkDefectR s σ ν y i a (ℓ + f.toH1Function).grad G₁ G₂
        (∀ (c₀ c₁ : ℝ) (g₀ g₁ : Vec d), IsAffineMinimizer (cube y (n + 1)) w c₀ g₀ →
            IsAffineMinimizer (cube y (m - 1)) w c₁ g₁ →
            ∑ i ∈ Finset.Icc (n + 1) (m - 1), affineExcessScaled i (cube y i) w +
                vecNorm (g₀ - g₁) ≤
              C * (affineExcessScaled (m - 1) (cube y (m - 1)) w +
                ∑ i ∈ Finset.Ioc (n + 1) (m - 1), r i)) ∧
          vecNorm (volumeAverageVec (cube y n)
              (fun p ↦ f.toH1Function.grad p - ψ.toH1Function.grad p)) ≤
            C * ((3 : ℝ) ^ (-m) * normalizedL2On (cube x m) f.toH1Function.toFun +
              (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) ψ.toH1Function.toFun +
              ∑ i ∈ Finset.Icc (n + 1) (m - 1), r i) := by
  obtain ⟨Cs, hCs, hsplit⟩ := AnomalousScaling.TwoLevel.exists_chain_harmonic_split d hd hs hs8
  obtain ⟨Cc, hCc, hchain⟩ := AnomalousScaling.TwoLevel.exists_cube_chain_bound_real d
  obtain ⟨Cm, hCm, hcompare⟩ := exists_compare_laplacian d hd hs hs8
  set K : ℝ := schauderDirichletPoincareConst d * d with hKdef
  have hK : 0 ≤ K := mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _)
  obtain ⟨Ch, hCh, hharmonic⟩ := blk_exists_harmonic_cell_slope d
  obtain ⟨Ct, hCt, htest⟩ := blk_exists_indicator_test d
  set A : ℝ := Cc * (1 + Cs) with hA
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc
  have hA0 : 0 ≤ A := mul_nonneg hCc0 (by linarith only [hCs])
  set P : ℝ := 3 * Real.sqrt (3 ^ d) with hP
  have hP0 : 0 ≤ P := by positivity
  set B₀ : ℝ := (A + 14) * P + A with hB₀
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by linarith only [hA0]) hP0) hA0
  set B : ℝ := (d : ℝ) * (Ch * (B₀ + Cm + K) + Ct * Cm + Real.sqrt (3 ^ d)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg
    (mul_nonneg hCh.le (by linarith only [hB₀0, hCm, hK])) (mul_nonneg hCt.le hCm.le))
    (Real.sqrt_nonneg _))
  refine ⟨A + B + 1, by linarith only [hA0, hB0], ?_⟩
  intro x y n m hnm hsub a ha ν hν hsymm σ hσ ℓ hℓ G₁ G₂ hG₁ hfrac hG₂ f ψ hu hψ w r
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ blkDefectR_nonneg hs hσ.le _ _ _ _ _ _ _
  have hnest : ∀ i ≤ m - 1, cube y i ⊆ cube x m := fun i hi ↦
    (AnomalousScaling.TwoLevel.chainA_cube_subset y hi).trans hsub
  have hopen : ∀ (z : Vec d) (k : ℤ), IsOpen (cube z k) := fun z k ↦
    (AnomalousScaling.compare_cube_domain z k).1.isOpen
  have hfin : ∀ (z : Vec d) (k : ℤ), IsFiniteMeasure (volumeMeasureOn (cube z k)) := fun z k ↦
    isFiniteMeasure_restrict.2 (AnomalousScaling.compare_cube_domain z k).2.2.1
  have hW := blk_volume_cube x m
  have hwm : MemLp w 2 (volume.restrict (cube x m)) :=
    f.toH1Function.memL2.sub ψ.toH1Function.memL2
  have hw : ∀ i ≤ m - 1, MemLp w 2 (volume.restrict (cube y i)) := fun i hi ↦
    hwm.mono_measure (Measure.restrict_mono (hnest i hi) le_rfl)
  have hfrac' : ∀ i ≤ m - 1, fracSeminorm s (cube y i) G₁ ≠ ∞ := by
    intro i hi
    have hv0 : ∀ (z : Vec d) (k : ℤ), volume (cube z k) ≠ 0 := fun z k h ↦ by
      have := (blk_volume_cube z k).2.1
      rw [h] at this
      exact lt_irrefl _ this
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hfrac)
      (AnomalousScaling.FirstOrder.foFracSeminorm_subset_le (hnest i hi) (hv0 x m) hW.2.2 s G₁)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.div_ne_top hW.2.2 (hv0 y i))
  -- the harmonic functions of the cubes `V_i`, `n + 2 ≤ i ≤ m - 1`
  have hv : ∀ i : ℤ, ∃ v : Vec d → ℝ, i ∈ Finset.Ioc (n + 1) (m - 1) →
      InnerProductSpace.HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube y i) ∧
      MemLp (fun p ↦ w p - v p) 2 (volume.restrict (cube y i)) ∧
      (3 : ℝ) ^ (-i) * normalizedL2On (cube y i) (fun p ↦ w p - v p) ≤ Cs * r i := by
    intro i
    by_cases hi : i ∈ Finset.Ioc (n + 1) (m - 1)
    swap
    · exact ⟨0, fun h ↦ (hi h).elim⟩
    have hi' := (Finset.mem_Ioc.1 hi).2
    have hVW := hnest i hi'
    have := hfin y i
    obtain ⟨e, he⟩ := hℓ
    have hrestr := Measure.restrict_mono (μ := volume) hVW le_rfl
    obtain ⟨H, hharm, -, hbound⟩ := hsplit y i a (AnomalousScaling.compare_isUniformlyElliptic_mono ha hVW) ν hν
      (ae_restrict_of_ae_restrict_of_subset hVW hsymm) σ hσ (ℓ.restrict (hopen y i) hVW)
      ⟨e, ae_restrict_of_ae_restrict_of_subset hVW he⟩ G₁ G₂ (hG₁.mono_measure hrestr)
      (hfrac' i hi') (hG₂.mono_measure hrestr)
      ((ℓ + f.toH1Function).restrict (hopen y i) hVW) (ψ.toH1Function.restrict (hopen y i) hVW)
      (isDivFormWeakSolutionOn_restrict (hopen y i) hVW hu)
      (isDivFormWeakSolutionOn_restrict (hopen y i) hVW hψ)
    obtain ⟨v, hvharm, hvae⟩ :=
      Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.exists_harmonicRepresentative_full
        (hopen y i) hharm
    have hae : (fun p ↦ w p - H.toFun p) =ᵐ[volume.restrict (cube y i)] fun p ↦ w p - v p := by
      filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem (hopen y i).measurableSet]
        with p hp hpm
      rw [hp, Set.indicator_of_mem hpm]
    refine ⟨v, fun _ ↦ ⟨hvharm, ((hw i hi').sub H.memL2).ae_eq hae, ?_⟩⟩
    have hnorm : normalizedL2On (cube y i) (fun p ↦ w p - v p) =
        normalizedL2On (cube y i) (fun p ↦ (ℓ + f.toH1Function).toFun p - ℓ.toFun p -
          ψ.toH1Function.toFun p - H.toFun p) := by
      unfold normalizedL2On volumeAverage
      congr 2
      refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
      change (w p - v p) ^ 2 = (_ - H.toFun p) ^ 2
      change _ = (w p - v p) at hp
      rw [← hp, H1Function.add_toFun]
      simp only [w, add_sub_cancel_left]
    rw [hnorm]
    exact hbound.trans_eq (congrArg _ (blkDefectR_eq _ _ _ _ _ _ _ _ _).symm)
  choose v hv using hv
  have hlt : n + 1 < m - 1 := by omega
  have htop : m - 1 ≤ m - 1 := le_rfl
  have hch := hchain y (n + 1) (m - 1) hlt w (hw _ htop) v (fun i hi ↦ (hv i hi).1)
    (fun i hi ↦ (hv i hi).2.1)
  have hslope : ∀ (i : ℤ) (hi : MemLp w 2 (volume.restrict (cube y i))) (c : ℝ) (g : Vec d),
      IsAffineMinimizer (cube y i) w c g →
        affineSlope (cube y i) (AnomalousScaling.TwoLevel.isBox_cube y i).affineDomain (hi.toLp w) = g :=
    fun i hi c g h ↦
      ((AnomalousScaling.eq_affineSlope_iff _ _ _ _).2
        ⟨c, (isAffineMinimizer_congr_ae hi.coeFn_toLp c g).2 h⟩).symm
  have hex : ∀ (i : ℤ) (hi : MemLp w 2 (volume.restrict (cube y i))),
      ∃ (c : ℝ) (g : Vec d), IsAffineMinimizer (cube y i) w c g := by
    intro i hi
    obtain ⟨c, hc⟩ := AnomalousScaling.TwoLevel.affineMinimizer_toLp
      (AnomalousScaling.TwoLevel.isBox_cube y i).affineDomain hi
    exact ⟨c, _, hc⟩
  have hchainR : ∀ (c₀ c₁ : ℝ) (g₀ g₁ : Vec d), IsAffineMinimizer (cube y (n + 1)) w c₀ g₀ →
      IsAffineMinimizer (cube y (m - 1)) w c₁ g₁ →
      ∑ i ∈ Finset.Icc (n + 1) (m - 1), affineExcessScaled i (cube y i) w + vecNorm (g₀ - g₁) ≤
        A * (affineExcessScaled (m - 1) (cube y (m - 1)) w +
          ∑ i ∈ Finset.Ioc (n + 1) (m - 1), r i) := by
    intro c₀ c₁ g₀ g₁ h₀ h₁
    rw [hslope (n + 1) _ c₀ g₀ h₀, hslope (m - 1) _ c₁ g₁ h₁] at hch
    have hE : 0 ≤ affineExcessScaled (m - 1) (cube y (m - 1)) w :=
      mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
    have hR : 0 ≤ ∑ i ∈ Finset.Ioc (n + 1) (m - 1), r i := Finset.sum_nonneg fun i _ ↦ hr0 i
    refine hch.trans ?_
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCc0
    have h := Finset.sum_le_sum fun i hi ↦ (hv i hi).2.2
    rw [← Finset.mul_sum] at h
    nlinarith only [h, hE, hR, hCs]
  refine ⟨fun c₀ c₁ g₀ g₁ h₀ h₁ ↦ (hchainR c₀ c₁ g₀ g₁ h₀ h₁).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hB0]) (add_nonneg
      (mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _))
      (Finset.sum_nonneg fun i _ ↦ hr0 i))), ?_⟩
  set χ : ℝ := (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) f.toH1Function.toFun with hχ
  set φ : ℝ := (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) ψ.toH1Function.toFun with hφ
  set R : ℝ := ∑ i ∈ Finset.Icc (n + 1) (m - 1), r i with hR
  have hχ0 : 0 ≤ χ := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hφ0 : 0 ≤ φ := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hr0 i
  have hbot : n + 1 ≤ m - 1 := hlt.le
  have hr1 : r (n + 1) ≤ R :=
    Finset.single_le_sum (fun i _ ↦ hr0 i) (Finset.left_mem_Icc.2 hbot)
  have hRoc : ∑ i ∈ Finset.Ioc (n + 1) (m - 1), r i ≤ R :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ioc_subset_Icc_self fun i _ _ ↦ hr0 i
  set T : ℝ := χ + φ + R with hT
  have hT0 : 0 ≤ T := add_nonneg (add_nonneg hχ0 hφ0) hR0
  have hRT : R ≤ T := by linarith only [hT, hχ0, hφ0]
  -- the oscillation on the top cube
  set Mt : ℝ := cubeOscillation (cube y (m - 1)) (m - 1) w with hMt
  have hMtle : Mt ≤ P * T := by
    have := hfin y (m - 1)
    have hQ := blk_volume_cube y (m - 1)
    have h1 : normalizedL2On (cube y (m - 1)) (fun p ↦ w p - volumeAverage (cube y (m - 1)) w) ≤
        normalizedL2On (cube y (m - 1)) w := by
      refine (normalizedL2On_sub_volumeAverage_le (hopen _ _).measurableSet hQ.2.1 hQ.2.2
        ((hw _ htop).integrable (by norm_num)) (hw _ htop).integrable_sq 0).trans_eq ?_
      simp only [sub_zero]
    have h2 := normalizedL2On_le_of_subset (f := w) hsub hW.2.1 hQ.2.1 hwm.integrable_sq
    have hratio : (volume (cube x m)).toReal / (volume (cube y (m - 1))).toReal = 3 ^ d := by
      have h := blk_ratio_cube x y (m - 1)
      rwa [sub_add_cancel] at h
    rw [hratio] at h2
    have h3 : normalizedL2On (cube x m) w ≤ normalizedL2On (cube x m) f.toH1Function.toFun +
        normalizedL2On (cube x m) ψ.toH1Function.toFun := by
      have h := normalizedL2On_add_le f.toH1Function.memL2 ψ.toH1Function.memL2.neg
      simp only [Pi.neg_apply, ← sub_eq_add_neg] at h
      exact h.trans_eq (congrArg _ (normalizedL2On_neg _ _))
    have h3m : (3 : ℝ) ^ (-(m - 1)) = 3 * 3 ^ (-m) := by
      rw [show -(m - 1) = -m + 1 by ring, zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
    have h4 : Mt ≤ P * (χ + φ) := by
      rw [hMt, cubeOscillation, h3m, hP, hχ, hφ, ← mul_add]
      refine (mul_le_mul_of_nonneg_left (h1.trans (h2.trans
        (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))) (by positivity)).trans_eq (by ring)
    exact h4.trans (mul_le_mul_of_nonneg_left (by linarith only [hT, hR0]) hP0)
  have hMt0 : 0 ≤ Mt := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  -- the oscillation on the bottom cube
  have hMb : cubeOscillation (cube y (n + 1)) (n + 1) w ≤ B₀ * T := by
    obtain ⟨c₀, g₀, h₀⟩ := hex (n + 1) (hw _ hbot)
    obtain ⟨c₁, g₁, h₁⟩ := hex (m - 1) (hw _ htop)
    have hpb := (AnomalousScaling.TwoLevel.two_pyth (AnomalousScaling.TwoLevel.isBox_cube y (n + 1)) (hw _ hbot) h₀).2
    have hpt := (AnomalousScaling.TwoLevel.two_pyth (AnomalousScaling.TwoLevel.isBox_cube y (m - 1)) (hw _ htop) h₁).1
    rw [← hMt, ← vecNorm_sq_eq_vecNormSq] at hpt
    rw [← vecNorm_sq_eq_vecNormSq] at hpb
    have hE0 : ∀ i : ℤ, 0 ≤ affineExcessScaled i (cube y i) w := fun i ↦
      mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
    have hg₁ : vecNorm g₁ ≤ 14 * Mt := by
      refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
      nlinarith only [hpt, sq_nonneg (affineExcessScaled (m - 1) (cube y (m - 1)) w),
        sq_nonneg Mt]
    have hEt : affineExcessScaled (m - 1) (cube y (m - 1)) w ≤ Mt := by
      refine (sq_le_sq₀ (hE0 _) hMt0).1 ?_
      nlinarith only [hpt, sq_nonneg (vecNorm g₁)]
    have hMb' : cubeOscillation (cube y (n + 1)) (n + 1) w ≤
        affineExcessScaled (n + 1) (cube y (n + 1)) w + vecNorm g₀ := by
      refine (sq_le_sq₀ (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))
        (add_nonneg (hE0 _) (vecNorm_nonneg _))).1 ?_
      change cubeOscillation (cube y (n + 1)) (n + 1) w ^ 2 ≤ _
      nlinarith only [hpb, mul_nonneg (hE0 (n + 1)) (vecNorm_nonneg g₀), sq_nonneg (vecNorm g₀)]
    have htri : vecNorm g₀ ≤ vecNorm (g₀ - g₁) + vecNorm g₁ := by
      have h := AnomalousScaling.TwoLevel.chain_vecNorm_add_le (g₀ - g₁) g₁
      rwa [sub_add_cancel] at h
    have hEb : affineExcessScaled (n + 1) (cube y (n + 1)) w ≤
        ∑ i ∈ Finset.Icc (n + 1) (m - 1), affineExcessScaled i (cube y i) w :=
      Finset.single_le_sum (f := fun i ↦ affineExcessScaled i (cube y i) w)
        (fun i _ ↦ hE0 i) (Finset.left_mem_Icc.2 hbot)
    have hc := hchainR c₀ c₁ g₀ g₁ h₀ h₁
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (add_le_add (hEt.trans hMtle)
      (hRoc.trans hRT)) hA0)
    have h14 := mul_le_mul_of_nonneg_left hMtle (add_nonneg hA0 (by norm_num : (0 : ℝ) ≤ 14))
    have hAMt := mul_le_mul_of_nonneg_left hMtle hA0
    rw [hB₀]
    linarith only [hMb', htri, hEb, hg₁, hc', hMtle]
  -- the bottom cube: `u♭`, `Z` and the harmonic function `H`
  have hVW := hnest (n + 1) hbot
  have := hfin y (n + 1)
  have hrestr := Measure.restrict_mono (μ := volume) hVW le_rfl
  obtain ⟨hdom, hne, -, -⟩ := AnomalousScaling.compare_cube_domain y (n + 1)
  set u := (ℓ + f.toH1Function).restrict (hopen y (n + 1)) hVW with hudef
  set l := ℓ.restrict (hopen y (n + 1)) hVW with hldef
  set p := ψ.toH1Function.restrict (hopen y (n + 1)) hVW with hpdef
  have hug : MemVectorL2 (cube y (n + 1)) (σ • u.grad) := u.grad_memVectorL2.const_smul σ
  have hG₁' : MemVectorL2 (cube y (n + 1)) G₁ := hG₁.mono_measure hrestr
  have hG₂' : MemVectorL2 (cube y (n + 1)) G₂ := hG₂.mono_measure hrestr
  have hsum : MemVectorL2 (cube y (n + 1)) (G₁ + σ • u.grad) := hG₁'.add hug
  obtain ⟨z, hz⟩ := compare_exists_dirichlet hdom hne
    (const_isUniformlyElliptic hσ (cube y (n + 1))) hsum
  obtain ⟨Z, hZ⟩ := compare_exists_dirichlet hdom hne
    (const_isUniformlyElliptic hσ (cube y (n + 1))) hG₂'
  set ub := u + z.toH1Function with hubdef
  set H := ub - l - p - Z.toH1Function with hHdef
  have hweq : ∀ (g : Vec d → Vec d) (q : H1Function (cube y (n + 1))),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y (n + 1)) q g →
        ∀ t : H10Function (cube y (n + 1)),
          σ * ∫ p in cube y (n + 1), vecDot (q.grad p) (t.toH1Function.grad p) =
            -∫ p in cube y (n + 1), vecDot (g p) (t.toH1Function.grad p) := by
    intro g q h t
    rw [← h t, ← integral_const_mul]
    simp only [matVecMul_scalarMatrix, vecDot_smul_left]
  have hubw : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y (n + 1)) ub G₁ := by
    intro t
    have h1 := hweq _ _ hz t
    rw [integral_vecDot_add_split (H := G₁ + σ • u.grad) hG₁' hug (fun _ ↦ rfl) t] at h1
    simp only [matVecMul_scalarMatrix, vecDot_smul_left, integral_const_mul]
    rw [integral_vecDot_add_split (H := ub.grad) u.grad_memVectorL2
      z.toH1Function.grad_memVectorL2 (fun _ ↦ rfl) t, mul_add, h1]
    simp only [Pi.smul_apply, vecDot_smul_left, integral_const_mul]
    ring
  have hHharm : IsWeaklyHarmonicOn (cube y (n + 1)) H := by
    intro t
    have h1 := hweq _ _ hubw t
    have h2 := hweq _ p (isDivFormWeakSolutionOn_restrict (hopen y (n + 1)) hVW hψ) t
    have h3 := hweq _ _ hZ t
    obtain ⟨e, he⟩ := hℓ
    have h4 : ∫ q in cube y (n + 1), vecDot (l.grad q) (t.toH1Function.grad q) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_vecDot_const_h10_eq_zero e t)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVW he] with q hq
      change vecDot (ℓ.grad q) _ = _
      rw [hq]
    have hG : MemVectorL2 (cube y (n + 1)) (G₁ - G₂) := hG₁'.sub hG₂'
    rw [integral_vecDot_add_split (H := G₁) hG hG₂'
      (fun q ↦ (sub_add_cancel (G₁ q) (G₂ q)).symm) t] at h1
    have hsplitH : ∫ q in cube y (n + 1), vecDot (ub.grad q) (t.toH1Function.grad q) =
        (∫ q in cube y (n + 1), vecDot (H.grad q) (t.toH1Function.grad q)) +
          (∫ q in cube y (n + 1), vecDot (l.grad q) (t.toH1Function.grad q)) +
          (∫ q in cube y (n + 1), vecDot (p.grad q) (t.toH1Function.grad q)) +
          ∫ q in cube y (n + 1), vecDot (Z.toH1Function.grad q) (t.toH1Function.grad q) := by
      rw [← integral_vecDot_add_split (H := (H + l).grad) H.grad_memVectorL2 l.grad_memVectorL2
          (fun _ ↦ rfl) t,
        ← integral_vecDot_add_split (H := (H + l + p).grad) (H + l).grad_memVectorL2
          p.grad_memVectorL2 (fun _ ↦ rfl) t,
        ← integral_vecDot_add_split (H := (H + l + p + Z.toH1Function).grad)
          (H + l + p).grad_memVectorL2 Z.toH1Function.grad_memVectorL2 (fun _ ↦ rfl) t]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [hHdef, H1Function.add_grad, H1Function.sub_grad]
      congr 1
      abel
    rw [hsplitH, h4] at h1
    have h0 : σ * ∫ q in cube y (n + 1), vecDot (H.grad q) (t.toH1Function.grad q) = 0 := by
      linear_combination h1 - h2 - h3
    exact (mul_eq_zero.1 h0).resolve_left hσ.ne'
  -- comparison of `u` with `u♭`
  have hdiff : ∃ t : H10Function (cube y (n + 1)), t.toH1Function.toFun
      =ᵐ[volume.restrict (cube y (n + 1))] fun q ↦ u.toFun q - ub.toFun q := by
    refine ⟨-z, Filter.Eventually.of_forall fun q ↦ ?_⟩
    change (-z.toH1Function).toFun q = _
    simp only [hubdef, H1Function.neg_toFun, H1Function.add_toFun]
    ring
  have hcmp := hcompare 1 (one_mem _) y (n + 1) a
  rw [compare_rotCube_one y (n + 1)] at hcmp
  obtain ⟨hl2, hpair⟩ := hcmp (AnomalousScaling.compare_isUniformlyElliptic_mono ha hVW) ν hν
    (ae_restrict_of_ae_restrict_of_subset hVW hsymm) σ hσ G₁ hG₁' (hfrac' _ hbot) u ub
    (isDivFormWeakSolutionOn_restrict (hopen y (n + 1)) hVW hu) hubw hdiff _ rfl
  set Bc : ℝ := Cm * (homogErrorS (1 / 16) 1 y (n + 1) a σ * (Real.sqrt σ)⁻¹ *
        (Real.sqrt ν * Real.sqrt (volumeAverage (cube y (n + 1))
          fun q ↦ vecNormSq (u.grad q))) +
      homogErrorS (s / 8) 1 y (n + 1) a σ * (1 + homogErrorS (s / 8) 1 y (n + 1) a σ) * σ⁻¹ *
        ((3 : ℝ) ^ (s * ((n + 1 : ℤ) : ℝ)) * (fracSeminorm s (cube y (n + 1)) G₁).toReal))
    with hBc
  set qb : ℝ := σ⁻¹ * normalizedL2On (cube y (n + 1)) (fun q ↦ vecNorm (G₂ q)) with hqb
  have hqb0 : 0 ≤ qb := mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _)
  have hE1 := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) 1 y (n + 1) a σ
  have hE2 := homogErrorS_nonneg (d := d) (s := s / 8) (by positivity) 1 y (n + 1) a σ
  have hBc0 : 0 ≤ Bc := by
    have h1 : 0 ≤ 1 + homogErrorS (s / 8) 1 y (n + 1) a σ := by linarith only [hE2]
    positivity
  have hrbot : Bc ≤ Cm * R ∧ qb ≤ R := by
    have hr : r (n + 1) = homogErrorS (1 / 16) 1 y (n + 1) a σ * (Real.sqrt σ)⁻¹ *
          (Real.sqrt ν * Real.sqrt (volumeAverage (cube y (n + 1))
            fun q ↦ vecNormSq (u.grad q))) +
        homogErrorS (s / 8) 1 y (n + 1) a σ * (1 + homogErrorS (s / 8) 1 y (n + 1) a σ) * σ⁻¹ *
          ((3 : ℝ) ^ (s * ((n + 1 : ℤ) : ℝ)) * (fracSeminorm s (cube y (n + 1)) G₁).toReal) +
        qb := by
      exact blkDefectR_eq _ _ _ _ _ _ _ _ _
    have hrest : 0 ≤ homogErrorS (1 / 16) 1 y (n + 1) a σ * (Real.sqrt σ)⁻¹ *
          (Real.sqrt ν * Real.sqrt (volumeAverage (cube y (n + 1))
            fun q ↦ vecNormSq (u.grad q))) +
        homogErrorS (s / 8) 1 y (n + 1) a σ * (1 + homogErrorS (s / 8) 1 y (n + 1) a σ) * σ⁻¹ *
          ((3 : ℝ) ^ (s * ((n + 1 : ℤ) : ℝ)) * (fracSeminorm s (cube y (n + 1)) G₁).toReal) :=
      nonneg_of_mul_nonneg_right (hBc ▸ hBc0) hCm
    refine ⟨mul_le_mul_of_nonneg_left ?_ hCm.le, ?_⟩
    · linarith only [hr, hr1, hqb0]
    · linarith only [hr, hr1, hrest]
  have hZg := AnomalousScaling.TwoLevel.dirichlet_grad_bound hσ hG₂' Z hZ
  have hZv := (AnomalousScaling.TwoLevel.cube_dirichlet_value_bound Z).trans (mul_le_mul_of_nonneg_left hZg hK)
  have hBcT : Bc ≤ Cm * T := hrbot.1.trans (mul_le_mul_of_nonneg_left hRT hCm.le)
  have hqbT : qb ≤ T := hrbot.2.trans hRT
  -- the oscillation of `H`
  have hMH : cubeOscillation (cube y (n + 1)) (n + 1) H.toFun ≤ (B₀ + Cm + K) * T := by
    have hQ := blk_volume_cube y (n + 1)
    have hwb := hw (n + 1) hbot
    set c := volumeAverage (cube y (n + 1)) w with hc
    have h1 := normalizedL2On_sub_volumeAverage_le (hopen _ _).measurableSet hQ.2.1 hQ.2.2
      (H.memL2.integrable (by norm_num)) H.memL2.integrable_sq c
    have hzm : MemLp z.toH1Function.toFun 2 (volume.restrict (cube y (n + 1))) :=
      z.toH1Function.memL2
    have hZm : MemLp Z.toH1Function.toFun 2 (volume.restrict (cube y (n + 1))) :=
      Z.toH1Function.memL2
    have hwc : MemLp (fun q ↦ w q - c) 2 (volume.restrict (cube y (n + 1))) :=
      hwb.sub (memLp_const c)
    have heq : (fun q ↦ H.toFun q - c) =
        fun q ↦ (w q - c) + (z.toH1Function.toFun q + -Z.toH1Function.toFun q) := by
      funext q
      have h1 : H.toFun q = u.toFun q + z.toH1Function.toFun q - l.toFun q - p.toFun q -
          Z.toH1Function.toFun q := by
        simp only [hHdef, hubdef, H1Function.sub_toFun, H1Function.add_toFun]
      have h2 : u.toFun q = ℓ.toFun q + f.toH1Function.toFun q := by
        change (ℓ + f.toH1Function).toFun q = _
        rw [H1Function.add_toFun]
      have h3 : l.toFun q = ℓ.toFun q := rfl
      have h4 : p.toFun q = ψ.toH1Function.toFun q := rfl
      simp only [h1, h2, h3, h4, w]
      ring
    have hzZ : MemLp (fun q ↦ z.toH1Function.toFun q + -Z.toH1Function.toFun q) 2
        (volume.restrict (cube y (n + 1))) := hzm.add hZm.neg
    have h2 : normalizedL2On (cube y (n + 1)) (fun q ↦ H.toFun q - c) ≤
        normalizedL2On (cube y (n + 1)) (fun q ↦ w q - c) +
          (normalizedL2On (cube y (n + 1)) z.toH1Function.toFun +
            normalizedL2On (cube y (n + 1)) Z.toH1Function.toFun) := by
      rw [heq]
      exact (normalizedL2On_add_le hwc hzZ).trans (add_le_add le_rfl
        ((normalizedL2On_add_le hzm hZm.neg).trans_eq
          (congrArg _ (normalizedL2On_neg _ _))))
    have hz2 : (3 : ℝ) ^ (-(n + 1)) * normalizedL2On (cube y (n + 1)) z.toH1Function.toFun ≤
        Bc := by
      refine le_of_eq_of_le ?_ hl2
      have h : (fun q ↦ u.toFun q - ub.toFun q) = fun q ↦ -z.toH1Function.toFun q := by
        funext q
        simp only [hubdef, H1Function.add_toFun]
        ring
      rw [h, normalizedL2On_neg]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (zpow_nonneg (zero_le_three (α := ℝ)) (-(n + 1)))
    rw [mul_add, mul_add] at h3
    refine h3.trans ?_
    change cubeOscillation (cube y (n + 1)) (n + 1) w + _ ≤ _
    have hZv' := hZv.trans (mul_le_mul_of_nonneg_left hqbT hK)
    linarith only [hMb, hz2.trans hBcT, hZv']
  -- the cell
  have hcell : cube y n ⊆ cube y (n + 1) := AnomalousScaling.TwoLevel.chainA_cube_subset y (by omega)
  have hS := blk_volume_cube y n
  have hSm := (hopen y n).measurableSet
  have := hfin y n
  have hint : ∀ (q : H1Function (cube y (n + 1))) (k : Fin d),
      IntegrableOn (fun t ↦ q.grad t k) (cube y n) := fun q k ↦
    ((q.gradMemL2 k).mono_measure (Measure.restrict_mono hcell le_rfl)).integrable (by norm_num)
  have hzcell : ∀ k, |volumeAverage (cube y n) (fun q ↦ z.toH1Function.grad q k)| ≤ Ct * Bc := by
    intro k
    have he : vecNorm (basisVec k : Vec d) ≤ 1 := by
      refine (sq_le_sq₀ (vecNorm_nonneg _) zero_le_one).1 (le_of_eq ?_)
      rw [vecNorm_sq_eq_vecNormSq, one_pow]
      simp [vecNormSq, vecDot, basisVec_apply]
    obtain ⟨htm, htf, htn⟩ := htest y n (basisVec k) he
    have h := hpair _ htm htf
    have hdot : ∀ q, vecDot (u.grad q - ub.grad q)
        (((cube y n).indicator (fun _ ↦ (3 : ℝ) ^ d) q - 1) • basisVec k) =
        z.toH1Function.grad q k -
          (cube y n).indicator (fun t ↦ (3 : ℝ) ^ d * z.toH1Function.grad t k) q := by
      intro q
      have h1 : u.grad q - ub.grad q = -z.toH1Function.grad q := by
        simp only [hubdef, H1Function.add_grad]
        abel
      rw [h1, vecDot_smul_right, vecDot_neg_left, vecDot_basisVec_right]
      by_cases hq : q ∈ cube y n
      · simp only [Set.indicator_of_mem hq]; ring
      · simp only [Set.indicator_of_notMem hq]; ring
    have hzero : ∫ q in cube y (n + 1), z.toH1Function.grad q k = 0 := by
      have h := integral_vecDot_const_h10_eq_zero (basisVec k) z
      simpa only [vecDot_basisVec_left] using h
    have hzk : IntegrableOn (fun q ↦ z.toH1Function.grad q k) (cube y (n + 1)) :=
      (z.toH1Function.gradMemL2 k).integrable (by norm_num)
    have havg : volumeAverage (cube y (n + 1)) (fun q ↦ vecDot (u.grad q - ub.grad q)
        (((cube y n).indicator (fun _ ↦ (3 : ℝ) ^ d) q - 1) • basisVec k)) =
        -volumeAverage (cube y n) (fun q ↦ z.toH1Function.grad q k) := by
      simp only [volumeAverage, hdot]
      rw [integral_sub hzk ((hzk.const_mul _).indicator hSm), hzero,
        setIntegral_indicator hSm, Set.inter_eq_right.2 hcell, integral_const_mul]
      have hvol : (volume (cube y (n + 1))).toReal = 3 ^ d * (volume (cube y n)).toReal := by
        rw [← blk_ratio_cube y y n, div_mul_cancel₀ _ hS.2.1.ne']
      rw [hvol, mul_inv]
      have h3 : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero _ three_ne_zero
      field_simp
      ring
    rw [havg, abs_neg] at h
    refine h.trans ((mul_le_mul_of_nonneg_left htn
      (mul_nonneg hBc0 (Real.rpow_nonneg zero_le_three _))).trans_eq ?_)
    have h1 : (3 : ℝ) ^ (((n + 1 : ℤ) : ℝ) / 4) * 3 ^ (-(((n + 1 : ℤ) : ℝ) / 4)) = 1 := by
      rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
    linear_combination Bc * Ct * h1
  have hZcell : ∀ k, |volumeAverage (cube y n) (fun q ↦ Z.toH1Function.grad q k)| ≤
      Real.sqrt (3 ^ d) * T := by
    intro k
    have hQ := blk_volume_cube y (n + 1)
    have hZk := Z.toH1Function.gradMemL2 k
    have hZkS := hZk.mono_measure (Measure.restrict_mono hcell le_rfl)
    have h1 := abs_volumeAverage_le_normalizedL2On hSm hS.2.1 (hint Z.toH1Function k)
      hZkS.integrable_sq
    have h2 := normalizedL2On_le_of_subset hcell hQ.2.1 hS.2.1 hZk.integrable_sq
    rw [blk_ratio_cube] at h2
    have hm : MemLp (fun q ↦ vecNorm (Z.toH1Function.grad q)) 2
        (volume.restrict (cube y (n + 1))) :=
      (memHilbertVectorL2_hilbertifyVecField Z.toH1Function.grad_memVectorL2).norm
    have h3 : normalizedL2On (cube y (n + 1)) (fun q ↦ Z.toH1Function.grad q k) ≤
        normalizedL2On (cube y (n + 1)) (fun q ↦ vecNorm (Z.toH1Function.grad q)) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono hZk.integrable_sq
        hm.integrable_sq fun q ↦ ?_) (inv_nonneg.2 ENNReal.toReal_nonneg))
      exact sq_le_sq' (neg_le_of_abs_le (AnomalousScaling.compare_abs_le_vecNorm _ _))
        ((le_abs_self _).trans (AnomalousScaling.compare_abs_le_vecNorm _ _))
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans (hZg.trans hqbT))
      (Real.sqrt_nonneg _)))
  have hHcell := (hharmonic y n H hHharm).trans (mul_le_mul_of_nonneg_left hMH hCh.le)
  have hcomp : ∀ k, |volumeAverageVec (cube y n)
      (fun q ↦ f.toH1Function.grad q - ψ.toH1Function.grad q) k| ≤
      Ch * ((B₀ + Cm + K) * T) + Ct * (Cm * T) + Real.sqrt (3 ^ d) * T := by
    intro k
    have heq : (fun q ↦ (f.toH1Function.grad q - ψ.toH1Function.grad q) k) =
        fun q ↦ H.grad q k - z.toH1Function.grad q k + Z.toH1Function.grad q k := by
      funext q
      have hg : H.grad q = f.toH1Function.grad q - ψ.toH1Function.grad q +
          z.toH1Function.grad q - Z.toH1Function.grad q := by
        have h1 : H.grad q = u.grad q + z.toH1Function.grad q - l.grad q - p.grad q -
            Z.toH1Function.grad q := by
          simp only [hHdef, hubdef, H1Function.sub_grad, H1Function.add_grad]
        have h2 : u.grad q = ℓ.grad q + f.toH1Function.grad q := by
          change (ℓ + f.toH1Function).grad q = _
          rw [H1Function.add_grad]
        have h3 : l.grad q = ℓ.grad q := rfl
        have h4 : p.grad q = ψ.toH1Function.grad q := rfl
        rw [h1, h2, h3, h4]
        abel
      simp only [hg, Pi.sub_apply, Pi.add_apply]
      ring
    have havg : volumeAverageVec (cube y n)
        (fun q ↦ f.toH1Function.grad q - ψ.toH1Function.grad q) k =
        volumeAverageVec (cube y n) H.grad k -
          volumeAverage (cube y n) (fun q ↦ z.toH1Function.grad q k) +
          volumeAverage (cube y n) (fun q ↦ Z.toH1Function.grad q k) := by
      change volumeAverage (cube y n)
        (fun q ↦ (f.toH1Function.grad q - ψ.toH1Function.grad q) k) =
        volumeAverage (cube y n) (fun q ↦ H.grad q k) - _ + _
      have hsub : IntegrableOn (fun q ↦ H.grad q k - z.toH1Function.grad q k) (cube y n) :=
        (hint H k).sub (hint _ k)
      rw [heq]
      simp only [volumeAverage]
      rw [integral_add hsub (hint _ k), integral_sub (hint H k) (hint _ k)]
      ring
    rw [havg]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((AnomalousScaling.compare_abs_le_vecNorm _ _).trans hHcell) ((hzcell k).trans
        (mul_le_mul_of_nonneg_left hBcT hCt.le)))) (hZcell k))
  refine (blk_vecNorm_le_of_forall_abs_le hcomp).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show B ≤ A + B + 1 by linarith only [hA0]) hT0)
  rw [hB]
  ring

end AnomalousScaling.Block
