module

import AnomalousScaling.Weighted.Moments.Cells
import AnomalousScaling.Weighted.Moments.Bounds
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.normalization
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Weighted.Basic.Pullback
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.TwoLevel.Window.Objects
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Core
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.Common.Range.Arithmetic
public import AnomalousScaling.Prelim.RegAB.Triple

/-!
# Joint weighted moments of the coarse slope envelope

AZ Lemma 11.2 constructs a common envelope for the conditional slope bounds.
Applying Theorem 8.2(b) and (c) in its last step gives moments of the same
envelope against both the maximal observable and the cell moment.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

/-- **The coarse slope envelope against a general weight**, AZ, Lemma 14.7. The envelope `Z` of
Lemma 11.2, constructed from Theorem 9.2(b), satisfies `E[Z^{2p} W] ≤ C^{2p} E[W]` for every weight
`W` of the shells up to `L'` whose moments against an expansion at the root of the grandchild are
bounded by `Cw` times the norm of the expansion. The number `c₀` does not depend on `Cw`. The parent
is translated by `3^n w`. -/
theorem so_slopes_of_weights (a : ℝ) (ha : 1 ≤ a) (hB : AnomalousScaling.Interfaces.TwoLevelBFrom a) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      Prelim.IsRegularityTriple d cstar ε₀ δcnt CX →
    ∀ s₀ : ℝ, 0 < s₀ → s₀ < min (1 / 32) ((128 * ((j + 3 * J + 3 : ℕ) : ℝ))⁻¹ / 8) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, ∀ Ct : ℝ, Ct₀ ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ Cw : ℝ, 1 ≤ Cw → ∃ C : ℝ, 1 ≤ C ∧ Cw ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ) (L' L m : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m),
      L' = residueScale n (blockLength κ M.gamma) r a →
      L' + J * blockLength κ M.gamma ≤ L →
    ∀ (i : pairIndex d n L' L m) (w : Fin d → ℤ),
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M L' Set.univ] Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
            (fun η ↦ ENNReal.ofReal
              (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      ∀ W : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaLE M L' Set.univ] W →
        (∀ V : Window d, V.scale = L' → V.rot = 1 → V.centre = latticePt n i.1.2 →
          ∀ T : Finset ℤ, IsAdapted n (blockLength κ M.gamma).toNat r a T →
          IsRoot (blockLength κ M.gamma).toNat (j + 3 * J + 3) V L T →
          ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
            (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ (blockLength κ M.gamma).toNat
              T V L s₀ (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat) ι Y),
            (∀ α, (E.index α).Admissible D 32) →
            ∫⁻ ω, Y ω ^ p * W ω ∂completedLaw M ≤
              (ENNReal.ofReal Cw * E.norm CX (radiusProfile Ct p M.gamma
                (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat))
                  (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p * ∫⁻ ω, W ω ∂completedLaw M) →
        ∫⁻ ω, Z ω ^ (2 * p) * W (envPull 1 (latticePt n w) ω) ∂completedLaw M ≤
          ENNReal.ofReal (C ^ (2 * p)) * ∫⁻ ω, W ω ∂completedLaw M := by
  intro d _ hd cstar κ hcstar hκ
  have hκ0 : 0 < κ := lt_trans (by norm_num) hκ.1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨Chom, hChom, hB1⟩ := hB d hd cstar κ hcstar hκ
  set cH := (2 * Chom * Real.log 3)⁻¹ with hcHdef
  have hcH : 0 < cH :=
    inv_pos.2 (mul_pos (mul_pos two_pos (lt_of_lt_of_le (by norm_num) hChom)) hlog3)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (1 / (4 * (κ * cH)))
  refine ⟨J₁, fun J j J₀ hJ _ hJ0 cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs₀ hs₀lt ↦ ?_⟩
  have hJκ : 1 / 4 < (J : ℝ) * κ * cH := by
    have h := (div_lt_iff₀ (mul_pos four_pos (mul_pos hκ0 hcH))).1
      (hJ₁.trans_le (Nat.cast_le.2 hJ))
    nlinarith only [h]
  set Nstar := j + 3 * J + 3 with hNstar
  set sf : ℝ := (128 * (Nstar : ℝ))⁻¹ with hsfdef
  have hsf : 0 < sf := by
    have : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
    positivity
  obtain ⟨EB, hB2⟩ := hB1 Chom le_rfl cT hcT ε₀ δcnt CX hε hδ
    hCX hreg J₀ Nstar 32 sf s₀ le_rfl hsf le_rfl hs₀ hs₀lt
  refine ⟨max EB 0, fun Estar N D hE hN1 hN2 hD ↦ ?_⟩
  have hN0 : 1 ≤ N := by
    have h₀ : 0 ≤ Estar / Real.log 3 := div_nonneg ((le_max_right _ _).trans hE) hlog3.le
    have h₁ := (le_max_right (Estar * κ / Real.log 3 + 20) _).trans_lt hN2
    exact_mod_cast (show (1 : ℝ) ≤ N by linarith only [h₀, h₁])
  obtain ⟨CtB, -, hB3⟩ := hB2 Estar N D ((le_max_left _ _).trans hE) hN1 hN2 hD
  refine ⟨CtB, fun Ct hCt ↦ ?_⟩
  obtain ⟨CB, cB, hCB, hcB, hB4⟩ := hB3 Ct hCt
  refine ⟨cB, hcB, fun Cw hCw1 ↦ ?_⟩
  have hCBw : 1 ≤ CB * Cw := one_le_mul_of_one_le_of_one_le hCB hCw1
  have hC : 1 ≤ 5 * CB * Cw := by nlinarith only [hCBw]
  refine ⟨5 * CB * Cw, hC, le_mul_of_one_le_left (zero_le_one.trans hCw1)
    (by linarith only [hCB]), fun c hc ↦ ?_⟩
  obtain ⟨gB, hgB, hB5⟩ := hB4 c hc
  obtain ⟨gt, hgt, Ht⟩ := so_threshold (C := CB) hκ.1 (J0 := J₀) hJκ
  refine ⟨min gB gt, ⟨lt_min hgB.1 hgt.1, (min_le_left _ _).trans hgB.2⟩,
    fun γ p hp M hM hrot n r a L' L m hs hL' hJL i w ↦ ?_⟩
  have hγ : 0 < γ := hp.1
  have hγB : γ ≤ gB := hp.2.1.trans (min_le_left _ _)
  have hγt : γ ≤ gt := hp.2.1.trans (min_le_right _ _)
  have hp1 : 1 ≤ p := ha.trans hp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hMγ : M.gamma = γ := hM.1
  let h : ℕ := (blockLength κ M.gamma).toNat
  have hbl : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hκ0.le (abs_nonneg _)))
  have hblγ : (h : ℤ) = blockLength κ γ := hbl.trans (by rw [hMγ])
  obtain ⟨hh1, e1, e2, e3, e4⟩ := Ht γ hγ hγt h hblγ
  have hγ1 : γ ≤ 1 := (hγt.trans hgt.2).trans (by norm_num)
  have hpγ : p ≤ γ ^ (-(1 / 2) : ℝ) := by
    have h1 := hp.2.2.2
    rw [show ((blockLength κ γ : ℤ) : ℝ) = (h : ℝ) by rw [← hblγ, Int.cast_natCast]] at h1
    refine h1.trans ((mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ.le
      (Nat.cast_nonneg _)) _) (hc.2.trans hcB.2)).trans ?_)
    exact Real.rpow_le_rpow_of_nonpos hγ (le_mul_of_one_le_right hγ.le hh1) (by norm_num)
  -- the configuration and its root window
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n (L' - ((0 : ℕ) : ℤ) - 2) (L' - 2) := by
    rw [sub_self]
    exact ⟨fun _ ↦ dvd_zero _, so_zero_mem_cellIndex n _⟩
  set V := configWindow hs i i.1.2 hv with hVdef
  have hcr : L' - ((0 : ℕ) : ℤ) = L' := by rw [Nat.cast_zero, sub_zero]
  have hVsc : V.scale = L' := hcr
  have hVres : V.scale = residueScale n (blockLength κ M.gamma) r a := hVsc.trans hL'
  have hJ0N : (J₀ : ℤ) * h ≤ (Nstar : ℤ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)
  have hgap : L - L' ≤ (J₀ : ℤ) * h := by
    have h1 := hs.2.2.2.2.2.1
    exact_mod_cast h1
  set T : Finset ℤ := (Finset.range (a + 1)).image fun a' : ℕ ↦ residueScale n h r a' with hT
  have hmem : ∀ a' ≤ a, residueScale n h r a' ∈ T := fun a' ha' ↦
    Finset.mem_image.2 ⟨a', Finset.mem_range.2 (by omega), rfl⟩
  have hadapt : IsAdapted n h r a T := ⟨fun a' _ ha' ↦ hmem a' ha', fun _ ↦ hmem 0 (Nat.zero_le _)⟩
  have hroot : IsRoot h Nstar V L T := by
    refine ⟨hVsc.trans_le hs.order.2.1, ?_, ?_, ?_⟩
    · rw [hVsc]
      linarith only [hgap, hJ0N]
    · rw [hVres]
      exact (congrArg (fun x ↦ residueScale n x r a ∈ T) hbl).mp (hmem a le_rfl)
    · intro s hs' t ht hst
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs'
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
      have he : residueScale n h r x - residueScale n h r y = ((x : ℤ) - y) * h := by
        simp only [residueScale]
        ring
      have hxy : (x : ℤ) - y ≠ 0 := fun h0 ↦ hst (by rw [sub_eq_zero.1 h0])
      rw [he, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Int.one_le_abs hxy)
  -- Theorem `t.two.level`(b)
  obtain ⟨⟨Θ, Bm, hΘ, hBm, hlin⟩, hqlin, K, G, Y, bnd, Y₂, -, hG, hY, hsum, hY₂, hrem⟩ :=
    hB5 γ p ⟨hγ, hγB, hp.2.2⟩ M hM hrot n 0 L' L m hs i i.1.2 hv
  rw [hcr] at hlin hqlin hG hrem hY₂
  have hspec := isSpecifiedCutoff_child hs i.2 hv
  have hYr := fun b ↦ hY b L T hroot (Or.inl hspec)
  have hY₂r := hY₂ L T hroot (Or.inl hspec)
  -- the linear slope
  obtain ⟨X, hXm, hXi, hXae, hXn⟩ := so_linearSlope M hs.order.2.1 hs.order.2.2
    (fun k ↦ (hΘ k).1.aestronglyMeasurable) (fun k k' ↦ (hBm k k').1.aestronglyMeasurable) hlin
  set qs : ℝ := 16 * ((D : ℝ) + 3) with hqs
  have hqs0 : 0 ≤ qs * p := by positivity
  have hin : ENNReal.ofReal (qs * p) ≤ ENNReal.ofReal (8 * (qs * p)) ∧
      ENNReal.ofReal (8 * (qs * p)) ≤ ENNReal.ofReal (2 ^ 14 * N * qs * p) := by
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith only [hqs0]), ENNReal.ofReal_le_ofReal ?_⟩
    have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN0
    rw [mul_assoc (2 ^ 14 * (N : ℝ))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hN']) hqs0
  have hYm := fun b ↦ so_measurable_completed M (hYr b).1
  have hY₂m := so_measurable_completed M hY₂r.1
  set b₂ := ENNReal.ofReal (CB * Real.sqrt (p * γ) *
    ((1 + ((L - L' : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - L' : ℤ) : ℝ))) +
      h * Real.sqrt γ) + CB * p * γ) with hb₂
  set Z := soZ (mΩ := completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) γ p Y Y₂
    with hZdef
  have hZm : Measurable[sigmaLE M L' Set.univ] Z :=
    so_measurable_soZ (mΩ := completedSigma M) γ p Y Y₂
  -- (e.so.cond)
  set S : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs.order i ω)) with hSdef
  have hSm : Measurable[completedSigma M] S := by
    have h := so_measurable_windowSlope M hM hrot hs.order i 0
    have he : (fun ω ↦ matrixOperatorNorm (windowSlope M hs.order 1 0 i ω)) =
        fun ω ↦ matrixOperatorNorm (coarseSlope M hs.order i ω) := funext fun ω ↦ by
      have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      rw [windowSlope, so_envPull_one_zero, h1, Matrix.one_mul, Matrix.mul_one]
    rw [he] at h
    exact h.ennreal_ofReal
  have hGm : ∀ b, Measurable[completedSigma M] (G b) := fun b ↦
    (hG b).1.mono (completion_le_completedSigma M
      (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl
  have hSle : S ≤ᵐ[completedLaw M] fun ω ↦ X ω + ∑ b, G b ω * Y b ω + Y₂ ω := by
    filter_upwards [so_ae_completedLaw M hrem, so_ae_completedLaw M hXae] with ω h1 h2
    have h3 := so_ofReal_opNorm_le h1
    rw [add_assoc, ← h2]
    refine (ENNReal.ofReal_le_ofReal
      (matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub _
        (twoLinearSlope M hs.order L' i ω))).trans ?_
    rw [ENNReal.ofReal_add (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)]
    exact add_le_add le_rfl h3
  have hXn' : ∀ q : ℝ, 1 ≤ q → q ≤ p → eLpNorm X (ENNReal.ofReal (4 * q)) (completedLaw M) ≤
      ENNReal.ofReal (CB * Real.sqrt (4 * q * γ)) := fun q hq hqp ↦ by
    rw [hXn _ (by linarith only [hq])]
    refine hqlin _ (by linarith only [hq]) ?_
    have hγγ : γ ^ (-(1 / 2) : ℝ) * γ = γ ^ (1 / 2 : ℝ) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one γ]
      rw [← Real.rpow_add hγ]
      norm_num
    have h1 : q * γ ≤ γ ^ (1 / 2 : ℝ) :=
      hγγ ▸ mul_le_mul_of_nonneg_right (hqp.trans hpγ) hγ.le
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg (α := ℝ) h) 4)
    linarith only [h2, e1]
  have hcond : ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
      @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q) S ω ≤
        ENNReal.ofReal (5 * CB * Cw * Real.sqrt (q * γ)) * Z ω := fun q hq hqp ↦ by
    have h := so_cond_le (mΩ := completedSigma M) (μ := completedLaw M)
      (sigmaLE_le_completedSigma M L' Set.univ) hγ hCB (S := S) (X₀ := X) (Y₂ := Y₂)
      (W := G) (Y := Y) hXm hXi hGm (fun b ↦ so_indep_sigmaIoc M L' m (hG b).1.comap_le)
      hYm hY₂m hXn'
      (fun b q hq _ ↦ (hG b).2 _ (by linarith only [hq])) hSle hq hqp
    refine h.mono fun ω hω ↦ hω.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))) le_rfl)
    nlinarith only [mul_le_mul_of_nonneg_left hCw1 (zero_le_one.trans hCB), hCB]
  have hweight {W : (ℤ → ShellField d) → ℝ≥0∞} (hWm : Measurable[sigmaLE M L' Set.univ] W)
      (hYw : ∀ b, ∫⁻ ω, W ω * Y b ω ^ (8 * p) ∂completedLaw M ≤
        (ENNReal.ofReal Cw * bnd b ^ 8) ^ p * ∫⁻ ω, W ω ∂completedLaw M)
      (hY₂w : ∫⁻ ω, W ω * Y₂ ω ^ (8 * p) ∂completedLaw M ≤
        (ENNReal.ofReal Cw * b₂ ^ 8) ^ p * ∫⁻ ω, W ω ∂completedLaw M) :
      ∫⁻ ω, W ω * Z ω ^ (2 * p) ∂completedLaw M ≤
        ENNReal.ofReal ((5 * CB * Cw) ^ (2 * p)) * ∫⁻ ω, W ω ∂completedLaw M := by
    have hw := so_weight_le (mΩ := completedSigma M) (μ := completedLaw M)
      (sigmaLE_le_completedSigma M L' Set.univ) (γ := γ) hp1 hWm hYm hY₂m
      (ENNReal.one_le_ofReal.2 hCw1) hYw hY₂w
    refine hw.trans (mul_le_mul' ?_ le_rfl)
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hC) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [hb₂]
    have hg : (J : ℝ) * h ≤ ((L - L' : ℤ) : ℝ) := by
      have h1 : (J : ℤ) * h ≤ L - L' := by
        rw [hbl]
        linarith only [hJL]
      exact_mod_cast h1
    have hg' : ((L - L' : ℤ) : ℝ) ≤ (J₀ : ℝ) * h := by exact_mod_cast hgap
    have hCB0 : 0 ≤ CB := zero_le_one.trans hCB
    have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw1
    obtain ⟨n1, n2⟩ := so_norm_arith hγ hp0.le hpγ hCB0 hcH.le
      (AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1 hblγ) hh1 hg hg' e2 e3 e4
    have h1 := hsum.trans (ENNReal.ofReal_le_ofReal n1)
    refine (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl h1)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul hCw0, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hCw0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hCw0 hCB0)]
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left n2 hCw0))).trans ?_
    rw [← ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg hCw0 hCB0))
      (mul_nonneg hCw0 (mul_nonneg (by norm_num) hCB0))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hCBw])
  -- the parent replaced by the window centred at `3^n w`
  have hmp := so_measurePreserving_completed M hrot (latticePt n w)
  have htranslate {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : Measurable[completedSigma M] f) :=
    @MeasurePreserving.lintegral_comp _ _ (completedSigma M) (completedSigma M)
      (completedLaw M) (completedLaw M) _ hmp f hf
  refine ⟨fun ω ↦ Z (envPull 1 (latticePt n w) ω),
    @Measurable.comp _ _ _ (sigmaLE M L' Set.univ) (sigmaLE M L' Set.univ) _ _ _ hZm
      (so_measurable_sigmaLE M hrot L' _),
    fun ω ↦ so_one_le_soZ (mΩ := completedSigma M) _ _ _ _ _, fun q hq hqp ↦ ?_, fun W hWm hW ↦ ?_⟩
  · have he : (fun η ↦ ENNReal.ofReal
          (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) =
        fun η ↦ S (envPull 1 (latticePt n w) η) := funext fun η ↦ by
      have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      rw [windowSlope, h1, Matrix.one_mul, Matrix.mul_one]
    rw [he]
    filter_upwards [so_condLExp_translate M hrot L' (latticePt n w)
      (f := fun ω ↦ S ω ^ (4 * q)) (hSm.pow_const _),
      so_ae_translate M hrot (latticePt n w) (hcond q hq hqp)] with ω h1 h2
    exact (congrArg (· ^ (1 / (4 * q))) h1).trans_le h2
  · have hmom {Y' : (ℤ → ShellField d) → ℝ≥0∞} {b : ℝ≥0∞} {B' : ℝ≥0∞ → ℝ≥0∞}
        (hY' : IsAdmissibleAtRoot M CX δcnt ε₀ h T V L s₀ (rStar cT cstar M.gamma h) Ct p D 32 Y' B')
        (hB' : B' (ENNReal.ofReal (8 * (qs * p))) = b) :
        ∫⁻ ω, W ω * Y' ω ^ (8 * p) ∂completedLaw M ≤
          (ENNReal.ofReal Cw * b ^ 8) ^ p * ∫⁻ ω, W ω ∂completedLaw M := by
      have H := so_admissible_moments hY' hp1 (C := Cw) (R := W) (I := ∫⁻ ω, W ω ∂completedLaw M)
        fun ι _ Y'' E hE ↦ hW V hVsc rfl rfl T hadapt hroot ι Y'' E hE
      rwa [← hqs, hB'] at H
    have H := (htranslate ((hWm.mul (hZm.pow_const (2 * p))).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl)).trans_le
        (hweight hWm (fun b ↦ hmom (hYr b) (ite_eq_left hin)) (hmom hY₂r (ite_eq_left hin)))
    simpa only [Pi.mul_apply, mul_comm] using H

/-- The AZ Lemma 11.2 slope envelope satisfies both weighted estimates, as used in
*The multifractal structure* (sections/06-pressure.tex:31). The maximal observable is pulled back to
the base window at the translated grandchild's centre. -/
theorem so_slopes_joint_of_order (a : ℝ) (ha : 1 ≤ a) (hB : AnomalousScaling.Interfaces.TwoLevelBFrom a) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ Cδ₀ : ℝ, 1 ≤ Cδ₀ ∧ ∃ J₁ : ℕ, ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ (L' L m : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m),
      L' = residueScale n (blockLength κ M.gamma) r a →
      L' + J * blockLength κ M.gamma ≤ L →
    ∀ (i : pairIndex d n L' L m) (w : Fin d → ℤ),
    let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d L')
      (coeffField M.nu L' (envPull 1 (latticePt n (w + i.1.2)) ω))
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M L' Set.univ] Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ᵐ ω ∂completedLaw M, Z ω < ⊤) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
            (fun η ↦ ENNReal.ofReal
              (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      (∫⁻ ω, Z ω ^ (2 * p) *
          ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.order.1 (w + i.1.2) e' p ω)
          ∂completedLaw M ≤
        ENNReal.ofReal (C ^ (2 * p)) * structureFunction M n e e' p L') ∧
      (∫⁻ ω, Z ω ^ (2 * p) * S ω ∂completedLaw M ≤
        ENNReal.ofReal (C ^ (2 * p)) * ∫⁻ ω, S ω ∂completedLaw M) ∧
      ∫⁻ ω, S ω ∂completedLaw M ≤
        ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p L' := by
  intro d _ hd cstar κ hcstar hκ
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨J₁, H1⟩ := so_slopes_of_weights a ha hB d hd cstar κ hcstar hκ
  obtain ⟨Cδ₀, cbB, hCδ₀, hcbB, hMb1⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  refine ⟨Cδ₀, hCδ₀, J₁, fun Cδ hδ₀ J j J₀ hJ hj hJ0 ↦ ?_⟩
  set Nstar := j + 3 * J + 3 with hNstar
  obtain ⟨cbC, hcbC, hMc1⟩ := t_wt_moments_c_of_one_le d hd cstar κ hcstar hκ
  set cT := min cbB cbC with hcTdef
  have hcT : 0 < cT := lt_min hcbB.1 hcbC.1
  set s₀ : ℝ := min (1 / 32) ((128 * (Nstar : ℝ))⁻¹ / 8) / 2 with hs₀def
  have hmin : 0 < min (1 / 32 : ℝ) ((128 * (Nstar : ℝ))⁻¹ / 8) := by
    have : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
    exact lt_min (by norm_num) (by positivity)
  have hs₀ : 0 < s₀ := half_pos hmin
  have hs₀lt : s₀ < min (1 / 32) ((128 * (Nstar : ℝ))⁻¹ / 8) := half_lt_self hmin
  obtain ⟨ε₀, δcnt, CX, hε, hδ, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  obtain ⟨EB, H2⟩ := H1 J j J₀ hJ hj hJ0 cT ⟨hcT, (min_le_left _ _).trans hcbB.2⟩ ε₀ δcnt CX hε hδ
    hCX hreg s₀ hs₀ hs₀lt
  obtain ⟨Eb, hMb2⟩ := hMb1 Cδ hδ₀ cT ⟨hcT, min_le_left _ _⟩ ε₀ δcnt CX hε hδ hCX Nstar 32
    s₀ (by omega) ⟨hs₀, hs₀lt.le.trans (min_le_left _ _)⟩
  obtain ⟨Ec, hMc2⟩ := hMc1 cT ⟨hcT, min_le_right _ _⟩ ε₀ δcnt CX hε hδ hCX Nstar 32 s₀
    (by omega) ⟨hs₀, hs₀lt.le.trans (min_le_left _ _)⟩
  set Estar := max EB (max Eb Ec) with hEstar
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ,
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 ∧
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 := by
    obtain ⟨N1, h1⟩ := exists_nat_gt
      ((Estar + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    obtain ⟨N2, h2⟩ := exists_nat_gt
      (4 * max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2))
    refine ⟨max N1 N2, ?_, ?_⟩
    · rw [mul_assoc, ← div_lt_iff₀ (mul_pos hs₀ hlog3)]
      exact h1.trans_le (Nat.cast_le.2 (le_max_left _ _))
    · have h3 := h2.trans_le (Nat.cast_le (α := ℝ).2 (le_max_right N1 N2))
      linarith only [h3]
  set D := 2 ^ 12 * N with hD
  obtain ⟨CtB, H3⟩ := H2 Estar N D (le_max_left _ _) hN1 hN2 le_rfl
  obtain ⟨Ctb, -, hMb3⟩ := hMb2 Estar N D ((le_max_left _ _).trans (le_max_right _ _)) hN1 hN2
    le_rfl
  obtain ⟨Ctc, -, hMc3⟩ := hMc2 Estar N D ((le_max_right _ _).trans (le_max_right _ _)) hN1 hN2
    le_rfl
  set Ct := max CtB (max Ctb Ctc) with hCt
  obtain ⟨Cb, cb, hCb1, hcb, hMb4⟩ := hMb3 Ct ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Cc, cc, hCc, hcc, hMc4⟩ := hMc3 Ct ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨cB, hcB, H4⟩ := H3 Ct (le_max_left _ _)
  obtain ⟨C, hC, hCwC, H4⟩ := H4 (max Cb Cc) (hCc.trans (le_max_right _ _))
  refine ⟨C, min cB (min cb cc), hC,
    ⟨lt_min hcB.1 (lt_min hcb.1 hcc.1), (min_le_left _ _).trans hcB.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨gB, hgB, H5⟩ := H4 c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gb, hgb, hMb5⟩ := hMb4 c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨gc, hgc, hMc5⟩ := hMc4 c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨min gB (min gb gc),
    ⟨lt_min hgB.1 (lt_min hgb.1 hgc.1), (min_le_left _ _).trans hgB.2⟩,
    fun γ p hp M hM hrot n e e' he he' r a hmono L' L m hs hL' hJL i w ↦ ?_⟩
  have hγ : 0 < γ := hp.1
  have hp1 : 1 ≤ p := ha.trans hp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨Z, hZm, hZ1, hZc, hZW⟩ := H5 γ p ⟨hγ, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ M hM hrot
    n r a L' L m hs hL' hJL i w
  -- the root window
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n (L' - ((0 : ℕ) : ℤ) - 2) (L' - 2) := by
    rw [sub_self]
    exact ⟨fun _ ↦ dvd_zero _, so_zero_mem_cellIndex n _⟩
  set V := configWindow hs i i.1.2 hv with hVdef
  have hVsc : V.scale = L' := by
    change L' - ((0 : ℕ) : ℤ) = L'
    rw [Nat.cast_zero, sub_zero]
  have hlV : n + 2 ≤ V.scale := hs.order.1.trans_eq hVsc.symm
  have hVres : V.scale = residueScale n (blockLength κ M.gamma) r a := hVsc.trans hL'
  have hVeq : ∀ V' : Window d, V'.scale = L' → V'.rot = 1 → V'.centre = latticePt n i.1.2 →
      V' = V := by
    rintro ⟨R', y', c', h'⟩ h1 h2 h3
    subst h2 h3
    obtain rfl : c' = L' - ((0 : ℕ) : ℤ) := h1.trans hVsc.symm
    rfl
  -- Theorem `t.wt.moments`(b), (c)
  obtain ⟨-, hWc, hQS⟩ := hMc5 γ p ⟨hγ, hp.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)),
    hp1, hp.2.2.2⟩ M hM hrot n e e' he he' r a 2
    ⟨one_le_two, le_rfl⟩ hmono V i.1.2 hlV hVres rfl rfl
  obtain ⟨⟨-, hSint⟩, hWb⟩ := hMb5 γ p ⟨hγ,
    hp.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)), hp1, hp.2.2.2⟩ M hM hrot n e e' he
    he' r a 2 ⟨one_le_two, le_rfl⟩ hmono V hVres
  set Q : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.order.1 i.1.2 e' p ω) with hQdef
  have hQV : (fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hlV i.1.2 e' p ω)) = Q :=
    funext fun ω ↦ congrArg ENNReal.ofReal (so_cell_congr M.nu_pos hVsc _ _ _ _ _ _)
  have hQm : Measurable[sigmaLE M L' Set.univ] Q :=
    so_measurable_cellMoment M hs.order.1 i.1.2 e' hp0.le
  have hint {W : (ℤ → ShellField d) → ℝ≥0∞} (hWm : Measurable[sigmaLE M L' Set.univ] W) :
      (∫⁻ ω, W ω ∂completedLaw M) = ∫⁻ ω, W ω ∂M.P.toMeasure :=
    so_lintegral_completedLaw M
      (NullMeasurable.aemeasurable (hWm.mono (sigmaLE_le_completedSigma M _ _) le_rfl))
  set R : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω) with hRdef
  have hRm : Measurable[sigmaLE M L' Set.univ] R :=
    (so_measurable_maximal M (sigmaBar M) Cδ e' hp0.le hlV).mono
      (le_of_eq (congrArg (fun l ↦ sigmaLE M l Set.univ) hVsc)) le_rfl
  have hSfin : structureFunction M n e e' p L' < ⊤ := by
    have h := (hmono a a le_rfl le_rfl).2.1
    rw [hL']
    exact h
  rw [← hint hRm, hVsc] at hSint
  have hRfin : ∫⁻ ω, R ω ∂completedLaw M < ⊤ :=
    hSint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin)
  rw [← hint hRm] at hWb
  rw [hQV] at hWc hQS
  rw [hVsc, ← hint hQm] at hQS
  rw [← hint hQm] at hWc
  have enlarge {C' : ℝ} (hC' : C' ≤ max Cb Cc) (x I : ℝ≥0∞) :
      (ENNReal.ofReal C' * x) ^ p * I ≤ (ENNReal.ofReal (max Cb Cc) * x) ^ p * I :=
    mul_le_mul' (ENNReal.rpow_le_rpow
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hC') le_rfl) hp0.le) le_rfl
  have hZQ := hZW Q hQm fun V' h1 h2 h3 T hT hroot ι _ Y E hE ↦ by
    obtain rfl := hVeq V' h1 h2 h3
    exact (hWc T L hT hroot ι Y E hE).trans (enlarge (le_max_right _ _) _ _)
  have hZR := hZW R hRm fun V' h1 h2 h3 T hT hroot ι _ Y E hE ↦ by
    obtain rfl := hVeq V' h1 h2 h3
    exact (hWb T L hT hroot ι Y E hE).trans (enlarge (le_max_left _ _) _ _)
  let pull := envPull (d := d) 1 (latticePt n w)
  have hshift : ∀ ω, R (pull ω) =
      maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d L')
        (coeffField M.nu L' (envPull 1 (latticePt n (w + i.1.2)) ω)) := by
    intro ω
    rw [hRdef]
    dsimp only
    rw [maximalObservable_rigidPull (sigmaBar M) Cδ e' p hlV, rigidPull_coeffField V.rot.2]
    change maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d V.scale)
        (coeffField M.nu V.scale (envPull 1 (latticePt n i.1.2) (pull ω))) = _
    have hcentre : latticePt n (w + i.1.2) = latticePt n i.1.2 + latticePt n w := by
      funext k
      simp [latticePt, mul_add, add_comm]
    rw [hVsc, show pull = envPull 1 (latticePt n w) from rfl, so_envPull_one_add, hcentre]
  have hRc := hRm.mono (sigmaLE_le_completedSigma M _ _) le_rfl
  have hRpull : Measurable[sigmaLE M L' Set.univ] fun ω ↦ R (pull ω) :=
    @Measurable.comp _ _ _ (sigmaLE M L' Set.univ) (sigmaLE M L' Set.univ) _ _ _ hRm
      (so_measurable_sigmaLE M hrot L' _)
  have hmean : (∫⁻ ω, R (pull ω) ∂completedLaw M) = ∫⁻ ω, R ω ∂completedLaw M :=
    @MeasurePreserving.lintegral_comp _ _ (completedSigma M) (completedSigma M)
      (completedLaw M) (completedLaw M) _ (so_measurePreserving_completed M hrot (latticePt n w)) _
        hRc
  refine ⟨Z, hZm, hZ1, ?_, hZc, ?_, ?_⟩
  · have hprod : AEMeasurable[completedSigma M] (fun ω ↦ Z ω ^ (2 * p) * R (pull ω))
        (completedLaw M) :=
      (((hZm.pow_const (2 * p)).mul hRpull).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl).aemeasurable
    filter_upwards [ae_lt_top' hprod (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRfin.ne) hZR)] with ω hω
    have h0 : R (pull ω) ≠ 0 := (so_maximal_pos M (sigmaBar M) Cδ he' hp0 hlV _).ne'
    refine lt_top_iff_ne_top.2 fun h ↦ hω.ne ?_
    rw [h, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul h0]
  · rw [← hQS]
    refine (lintegral_congr fun ω ↦ ?_).trans_le hZQ
    rw [so_windowCellMatrixMoment_translate]
    rfl
  · simp only [← hshift]
    rw [hmean]
    refine ⟨hZR, hSint.trans ?_⟩
    have hBp : 0 ≤ normalization e' p :=
      mul_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (vecNorm_nonneg _) _)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zero_le_one.trans hCb1) ((le_max_left _ _).trans hCwC) hp0.le) hBp)) le_rfl

end AnomalousScaling.SecondOrder
