module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.FirstOrder.OneShell12.CellWeights
import AnomalousScaling.FirstOrder.OneShell12.CentredScales
import AnomalousScaling.FirstOrder.OneShell12.CentredTerms
import AnomalousScaling.FirstOrder.OneShell12.ForcingAverage
import AnomalousScaling.FirstOrder.OneShell12.ForcingMeasurable
import AnomalousScaling.FirstOrder.OneShell12.NegForcing
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # The conditional estimate of the negative size of one shell's forcing

AZ `(e.fo.centred)` (13:289-310), in terms of the oscillation of the function: for a function
`φ` known to the conditioning σ-algebra and a fresh shell `K`, the conditional `L¹⁶` norm of
`𝗊(U;𝔊_K(φ))`, on an event where `B⁰_φ(U)` (or `B̄_φ`, for `U = V`) is at most `a`, is bounded by
`C σ⁻¹ 3^{γk} a (1+(t-k)_+)^{1/2} 3^{-(t-k)_+/4}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The oscillation on a fixed cube of a measurable family of functions is measurable. -/
private theorem oneShell_measurable_oscillation {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω × Vec d → ℝ} (hΦ : Measurable Φ) (Q : Set (Vec d)) (l : ℤ) :
    Measurable fun ω ↦ cubeOscillation Q l fun x ↦ Φ (ω, x) := by
  have havg : Measurable fun ω ↦ volumeAverage Q fun x ↦ Φ (ω, x) :=
    (hΦ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable.const_mul _
  have h : Measurable fun p : Ω × Vec d ↦
      (Φ p - volumeAverage Q fun x ↦ Φ (p.1, x)) ^ 2 :=
    (hΦ.sub (havg.comp measurable_fst)).pow_const 2
  exact (((h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict Q)).measurable.const_mul _).sqrt).const_mul _

/-- **AZ `(e.fo.centred)`, 13:289-310**, with the oscillation of `φ` as the hypothesis. -/
theorem exists_foCondNorm_negForcing_le (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ], G ≤ mΩ →
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
      ∀ σ : ℝ, 0 < σ → ∀ (xV : Vec d) (mV : ℤ), k ≤ mV →
      ∀ (y : Vec d) (t : ℤ), cube y t ⊆ cube xV mV →
      ∀ (φ : Ω → H1Function (cube xV mV)) (Φ : Ω × Vec d → ℝ),
        Measurable[G.prod inferInstance] Φ →
        (∀ ω, (fun x ↦ Φ (ω, x)) =ᵐ[volume.restrict (cube xV mV)] (φ ω).toFun) →
      ∀ a : Ω → ℝ, Measurable[G] a → (∀ ω, 0 ≤ a ω) → ∀ E : Set Ω,
        ((∀ ω ∈ E, foB0 xV mV k y t (φ ω).toFun ≤ ENNReal.ofReal (a ω)) ∨
          (y = xV ∧ t = mV ∧
            ∀ ω ∈ E, foBbar s xV mV k (φ ω).toFun ≤ ENNReal.ofReal (a ω))) →
        @foCondNorm Ω mΩ G μ 16 (E.indicator fun ω ↦ ENNReal.ofReal
            (foNegForcing σ y t (partitionForcing (K ω) k xV mV (φ ω).toFun))) ≤ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (C * σ⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) * a ω *
            √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) := by
  obtain ⟨C₀, hC₀, HC⟩ := exists_condPsi2Le_partitionForcing_integral d
  obtain ⟨Ca, hCa, Hcube⟩ := fo_shell_forcing_cube d hs hs2
  obtain ⟨Cb, hCb, Hwhole⟩ := fo_shell_forcing_whole d hs hs2
  obtain ⟨C₂, hC₂, Hshell⟩ := oneShell_foCondNorm_shell_le d
  set C₁ : ℝ := Ca + Cb with hC₁
  have hC₁0 : 0 < C₁ := add_pos hCa hCb
  set ρ : ℝ := (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.2 (sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  set c₀ : ℝ := (3 : ℝ) ^ (1 / 2 : ℝ) * ρ with hc₀
  have hc₀0 : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos three_pos _) hρ0
  set A₀ : ℝ := C₀ * 9 ^ (d + 1) with hA₀
  set K₂ : ℝ := d * 64 * A₀ ^ 2 * 2 ^ d * 81 ^ d with hK₂
  set Kt : ℝ := c₀ * C₁ ^ 2 * C₂ ^ 2 + K₂ * ρ with hKt
  have hKt0 : 0 < Kt := add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) hρ0.le)
  refine ⟨√Kt, Real.sqrt_pos.2 hKt0, ?_⟩
  intro Ω G mΩ μ _ hG M γ cstar hM k K hK hind hlaw σ hσ xV mV hk y t hU φ Φ hΦ hae a ha ha0
    E hE
  set U := cube y t with hUdef
  set n := (t - k).toNat with hn
  have hΦL : ∀ ω, MemLp (fun x ↦ Φ (ω, x)) 2 (volume.restrict (cube xV mV)) := fun ω ↦
    (φ ω).memL2.ae_eq (hae ω).symm
  have hUm : MeasurableSet U := (compare_cube_domain y t).1.isOpen.measurableSet
  have hUb : Bornology.IsBounded U := (cube_isDomain y t).2.1
  obtain ⟨zc, hzc, hmass, hweights⟩ := oneShell_cell_weights s xV hk hU
  obtain ⟨Y, hY⟩ := chain_exists_index k hUb
  -- the oscillations of the cells, and the set where their squares are controlled
  set m : (Fin d → ℤ) → Ω → ℝ := fun w ω ↦
    cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) (zc w)) (foPlus mV k))
      (foPlus mV k) (fun x ↦ Φ (ω, x)) with hm
  have hmm : ∀ w, Measurable[G] (m w) := fun w ↦ by
    let : MeasurableSpace Ω := G
    exact oneShell_measurable_oscillation hΦ _ _
  set S : Set Ω := {ω | ∑ w ∈ Y, m w ω ^ 2 ≤ 81 ^ d * ((3 : ℝ) ^ n) ^ d * a ω ^ 2} with hSdef
  have hSm : MeasurableSet[G] S := by
    let : MeasurableSpace Ω := G
    exact measurableSet_le (Finset.measurable_fun_sum Y fun w _ ↦ (hmm w).pow_const 2)
      ((ha.pow_const 2).const_mul _)
  have hES : E ⊆ S := fun ω hω ↦ by
    have h := hweights Y (fun w hw ↦ (hY w).1 hw) (φ ω).toFun (a ω) (ha0 ω)
      (hE.imp (fun h ↦ h ω hω) fun h ↦ ⟨h.1, h.2.1, h.2.2 ω hω⟩)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ ↦ ?_) h
    exact congrArg (· ^ 2) (foShell_foOsc_congr s (ae_restrict_of_ae_restrict_of_subset
      (foCentres_cube_subset (hzc w) xV) (hae ω))).1
  -- the forcing and its measurable version
  set g : Ω → Vec d → Vec d := fun ω ↦ partitionForcing (K ω) k xV mV (φ ω).toFun with hg
  set g' : Ω → Vec d → Vec d := fun ω ↦
    partitionForcing (K ω) k xV mV (fun x ↦ Φ (ω, x)) with hg'
  have hgg : ∀ ω, g ω =ᵐ[volume.restrict (cube xV mV)] g' ω := fun ω ↦
    oneShell_forcing_congr (K ω) k xV mV (hae ω).symm
  have hgL : ∀ ω, MemVectorL2 U (g ω) := fun ω ↦
    chain_memVectorL2_forcing (K ω) k hUm hU (φ ω).memL2
  -- the fine scales
  set sh : Ω → ℝ≥0∞ := fun ω ↦ Root.shellSize 0 k (foNbhd k U) (K ω) with hsh
  have hshm : Measurable[mΩ] sh := (Root.measurable_shellSize _ _ _).comp hK
  have hshtop : ∀ ω, sh ω ≠ ∞ := fun ω ↦ (chain_shellSize_enlarged k (K ω) hUb).1
  have hnorm : ∀ ω ∈ E, normalizedL2On U (fun x ↦ vecNorm (g ω x)) ≤
      C₁ * (sh ω).toReal * a ω := fun ω hω ↦ by
    have hsh0 : 0 ≤ (sh ω).toReal := ENNReal.toReal_nonneg
    have hle : ∀ c : ℝ, c ≤ C₁ → ∀ b : ℝ≥0∞, b ≤ ENNReal.ofReal (a ω) →
        c * (1 : ℝ)⁻¹ * (sh ω).toReal * b.toReal ≤ C₁ * (sh ω).toReal * a ω := fun c hc b hb ↦ by
      rw [inv_one, mul_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc hsh0)
        (ENNReal.toReal_le_of_le_ofReal (ha0 ω) hb) ENNReal.toReal_nonneg
        (mul_nonneg hC₁0.le hsh0)
    rcases hE with h | ⟨hy, ht, h⟩
    · have h1 := (Hcube xV mV k hk (φ ω) (K ω) 1 one_pos y t hU).1
      rw [inv_one, one_mul] at h1
      refine h1.trans ?_
      have h2 := hle Ca (le_add_of_nonneg_right hCb.le) _ (h ω hω)
      rwa [inv_one] at h2
    · have h1 := (Hwhole xV mV k hk (φ ω) (K ω) 1 one_pos).2.2.1
      have hUV : U = cube xV mV := by rw [hUdef, hy, ht]
      have hshV : (sh ω).toReal =
          (Root.shellSize 0 k (foNbhd k (cube xV mV)) (K ω)).toReal := by rw [← hUV]
      have h2 := (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_three _)
        (foForcing_nonneg zero_le_one ..))).trans h1
      rw [inv_one, one_mul, mul_one, ← hshV] at h2
      have h3 := hle Cb (le_add_of_nonneg_left hCa.le) _ (h ω hω)
      rw [inv_one, mul_one] at h3
      rw [hUV]
      exact h2.trans h3
  set w₀ : ℝ := σ⁻¹ ^ 2 * c₀ * (3 : ℝ) ^ (-(n : ℝ) / 2) * C₁ ^ 2 with hw₀
  have hw₀0 : 0 ≤ w₀ := by positivity
  set A : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (w₀ * a ω ^ 2) with hA
  have hAm : Measurable[G] A := by
    let : MeasurableSpace Ω := G
    exact ((ha.pow_const 2).const_mul _).ennreal_ofReal
  -- the coarse scales
  set Z : ℤ → Finset (Fin d → ℤ) := fun l ↦
    if h : l ≤ t then (finite_cellIndex_of_le (d := d) h).toFinset else ∅ with hZ
  set Q : ℤ → (Fin d → ℤ) → Set (Vec d) := fun l z ↦ cube (y + latticePt l z) l with hQ
  have hZmem : ∀ l ≤ t, ∀ z, z ∈ Z l ↔ z ∈ cellIndex d l t := fun l hl z ↦ by
    simp only [hZ, dite_eq_left hl, Set.Finite.mem_toFinset]
  have hQU : ∀ l ≤ t, ∀ z ∈ Z l, Q l z ⊆ U := fun l hl z hz ↦ by
    have h := rotCube_subcube_subset (1 : Mat d) y (l := t) (n := (t - l).toNat) (z := z)
      (by rw [show t - ((t - l).toNat : ℤ) = l by omega]; exact (hZmem l hl z).1 hz)
    rw [show t - ((t - l).toNat : ℤ) = l by omega, compare_rotCube_one, compare_rotCube_one] at h
    exact h
  have hQm : ∀ l z, MeasurableSet (Q l z) := fun l z ↦
    (compare_cube_domain _ _).1.isOpen.measurableSet
  set X : ℤ → (Fin d → ℤ) → Fin d → Ω → ℝ := fun l z i ω ↦ ∫ x in Q l z, g' ω x i with hX
  set κ : ℤ → ℝ := fun l ↦ σ⁻¹ ^ 2 * (3 : ℝ) ^ (-((t : ℝ) - l) / 2) /
    (cellIndex d l t).ncard / (((3 : ℝ) ^ l) ^ d) ^ 2 with hκ
  have hκ0 : ∀ l, 0 ≤ κ l := fun l ↦ by positivity
  set term : ℤ → (Fin d → ℤ) → Fin d → Ω → ℝ≥0∞ := fun l z i ↦
    S.indicator fun ω ↦ ENNReal.ofReal (κ l * X l z i ω ^ 2) with hterm
  have hXm : ∀ l ≤ t, ∀ z ∈ Z l, ∀ i, StronglyMeasurable[mΩ] (X l z i) := fun l hl z hz i ↦
    oneShell_stronglyMeasurable_forcing_integral hG hK k i (hQm l z)
      ((hQU l hl z hz).trans hU) hΦ hΦL
  have htermm : ∀ l ∈ Finset.Ioc (k + 1) t, ∀ z ∈ Z l, ∀ i, Measurable[mΩ] (term l z i) :=
    fun l hl z hz i ↦ ((((hXm l (Finset.mem_Ioc.1 hl).2 z hz i).measurable.pow_const 2).const_mul
      _).ennreal_ofReal).indicator (hG _ hSm)
  set T : Ω → ℝ≥0∞ := fun ω ↦ ∑ l ∈ Finset.Ioc (k + 1) t, ∑ z ∈ Z l, ∑ i, term l z i ω with hT
  set D : Ω → ℝ≥0∞ := fun ω ↦ A ω * sh ω ^ 2 + T ω with hD
  have hA1m : Measurable[mΩ] fun ω ↦ A ω * sh ω ^ 2 :=
    (hAm.mono hG le_rfl).mul (hshm.pow_const 2)
  have hTm : Measurable[mΩ] T :=
    Finset.measurable_fun_sum _ fun l hl ↦ Finset.measurable_fun_sum _ fun z hz ↦
      Finset.measurable_fun_sum _ fun i _ ↦ htermm l hl z hz i
  have hmaxn : max ((t : ℝ) - k) 0 = n := by
    have h : max (t - k) 0 = (n : ℤ) := by rw [hn, Int.ofNat_toNat]
    exact_mod_cast h
  -- the pointwise bound
  have hpt : ∀ ω, (E.indicator (fun ω ↦ ENNReal.ofReal (foNegForcing σ y t (g ω))) ω) ^ 2 ≤
      D ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    swap
    · rw [Set.indicator_of_notMem hω, zero_pow two_ne_zero]
      exact zero_le
    rw [Set.indicator_of_mem hω, ← ENNReal.ofReal_pow (foNegForcing_nonneg hσ.le ..)]
    have h := oneShell_negForcing_sq_le σ y t k (hgL ω)
    rw [hmaxn, ← hρ, ← hc₀, ← hUdef, mul_add] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · have hsq := pow_le_pow_left₀ (normalizedL2On_nonneg _ _) (hnorm ω hω) 2
      have h1 : σ⁻¹ ^ 2 * (c₀ * (3 : ℝ) ^ (-(n : ℝ) / 2) *
          normalizedL2On U (fun x ↦ vecNorm (g ω x)) ^ 2) ≤
          w₀ * a ω ^ 2 * (sh ω).toReal ^ 2 := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
          (sq_nonneg _)).trans_eq ?_
        rw [hw₀]
        ring
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hw₀0 (sq_nonneg _)),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hshtop ω)]
    · have hωS := hES hω
      have hterm' : ∀ l z i, term l z i ω = ENNReal.ofReal (κ l * X l z i ω ^ 2) :=
        fun l z i ↦ Set.indicator_of_mem hωS _
      simp only [hT, hterm']
      have hnn : ∀ l z (i : Fin d), 0 ≤ κ l * X l z i ω ^ 2 := fun l z i ↦
        mul_nonneg (hκ0 l) (sq_nonneg _)
      simp only [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn _ _ i]
      simp only [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn _ z i]
      rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ Finset.sum_nonneg fun z _ ↦
        Finset.sum_nonneg fun i _ ↦ hnn l z i]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlt : l ≤ t := (Finset.mem_Ioc.1 hl).2
      rw [finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex_of_le hlt),
        show (finite_cellIndex_of_le (d := d) hlt).toFinset = Z l by
          simp only [hZ, dite_eq_left hlt], ← mul_div_assoc, ← mul_div_assoc]
      simp only [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have havg : ∀ i, volumeAverageVec (cube (y + latticePt l z) l) (g ω) i =
          (((3 : ℝ) ^ l) ^ d)⁻¹ * X l z i ω := fun i ↦ by
        change (volume (Q l z)).toReal⁻¹ * ∫ x in Q l z, g ω x i = _
        rw [(compare_cube_domain _ _).2.2.2]
        refine congrArg _ (integral_congr_ae ?_)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          ((hQU l hlt z hz).trans hU) (hgg ω)] with x hx
        rw [hx]
      simp only [vecNormSq, vecDot, havg]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hκ]
      ring
  -- the conditional norms
  have hhalf : @foCondNorm Ω mΩ G μ 16
      (E.indicator fun ω ↦ ENNReal.ofReal (foNegForcing σ y t (g ω))) ≤ᵐ[μ]
      fun ω ↦ @foCondNorm Ω mΩ G μ 8 D ω ^ (1 / 2 : ℝ) := by
    have h : (fun ω ↦ (E.indicator (fun ω ↦
        ENNReal.ofReal (foNegForcing σ y t (g ω))) ω) ^ (16 : ℝ)) ≤ᵐ[μ]
        fun ω ↦ D ω ^ (8 : ℝ) := .of_forall fun ω ↦ by
      refine le_of_eq_of_le ?_ (ENNReal.rpow_le_rpow (hpt ω) (by norm_num))
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    filter_upwards [condLExp_mono (mΩ := G) h] with ω hω
    refine (ENNReal.rpow_le_rpow hω (by norm_num)).trans_eq ?_
    rw [foCondNorm, ← ENNReal.rpow_mul]
    norm_num
  have hfine := Hshell hG M k hK hind hlaw y t hAm
  have hcoarse : @foCondNorm Ω mΩ G μ 8 T ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal
      (K₂ * σ⁻¹ ^ 2 * ((3 : ℝ) ^ (M.gamma * (k : ℝ))) ^ 2 * a ω ^ 2 *
        (ρ * (3 : ℝ) ^ (-(n : ℝ) / 2))) := by
    set P : ℝ := (3 : ℝ) ^ k with hP
    set γk : ℝ := (3 : ℝ) ^ (M.gamma * (k : ℝ)) with hγk
    set A₁ : ℝ := A₀ * γk * P ^ d with hA₁
    have hA₁0 : 0 ≤ A₁ := by
      rw [hA₁, hA₀]
      positivity
    have hcell : ∀ l ∈ Finset.Ioc (k + 1) t, ∀ z ∈ Z l, ∃ sQ : Finset (Fin d → ℤ),
        (∀ w ∈ sQ, w ∈ Y ∧ (partitionSupport k w ∩ Q l z).Nonempty) ∧
        ∀ i, @foCondNorm Ω mΩ G μ 8 (term l z i) ≤ᵐ[μ] fun ω ↦
          ENNReal.ofReal (κ l * (64 * A₁ ^ 2 * S.indicator (fun ω ↦ ∑ w ∈ sQ, m w ω ^ 2) ω)) := by
      intro l hl z hz
      have hlt : l ≤ t := (Finset.mem_Ioc.1 hl).2
      have hQV : Q l z ⊆ cube xV mV := (hQU l hlt z hz).trans hU
      obtain ⟨sQ, hsQ⟩ := chain_exists_index k (hUb.subset (hQU l hlt z hz))
      refine ⟨sQ, fun w hw ↦ ?_, fun i ↦ ?_⟩
      · have h := (hsQ w).1 hw
        exact ⟨(hY w).2 (h.mono (Set.inter_subset_inter_right _ (hQU l hlt z hz))), h⟩
      obtain ⟨s', hs', hcond⟩ := @HC Ω mΩ μ _ G hG M γ cstar hM k K hK hind hlaw xV mV i
        (Q l z) (hQm l z) hQV Φ hΦ hΦL
      have hss : s' = sQ := Finset.ext fun w ↦ (hs' w).trans (hsQ w).symm
      rw [hss] at hcond
      set c : Ω → ℝ := fun ω ↦ A₁ * √(S.indicator (fun ω ↦ ∑ w ∈ sQ, m w ω ^ 2) ω) with hc
      have hbc : ∀ ω ∈ S, C₀ * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) * √(∑ w ∈ sQ,
          (∫ x in Q l z ∩ cube (latticePt k w) (k + 1),
            |Φ (ω, x) - volumeAverage (cube (latticePt k w) (k + 1) ∩ cube xV mV)
              (fun p ↦ Φ (ω, p))|) ^ 2) ≤ c ω := fun ω hω ↦ by
        set B : ℝ := ((3 : ℝ) ^ (k + 2)) ^ d * (3 : ℝ) ^ (k + 2) with hB
        have hB0 : 0 ≤ B := by positivity
        have h1 : √(∑ w ∈ sQ, (∫ x in Q l z ∩ cube (latticePt k w) (k + 1),
              |Φ (ω, x) - volumeAverage (cube (latticePt k w) (k + 1) ∩ cube xV mV)
                (fun p ↦ Φ (ω, p))|) ^ 2) ≤ B * √(∑ w ∈ sQ, m w ω ^ 2) := by
          rw [← Real.sqrt_sq hB0, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun w _ ↦ ?_)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
            (hmass _ (hΦL ω) w _ hQV) 2
        have h2 : C₀ * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) * B = A₁ := by
          have h3 : (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) * P = γk := by
            rw [hP, hγk, ← Real.rpow_intCast, ← Real.rpow_add three_pos]
            congr 1
            ring
          have h4 : (3 : ℝ) ^ (k + 2) = P * 9 := by
            rw [zpow_add₀ (three_ne_zero' ℝ)]
            norm_num [hP]
          rw [hA₁, hA₀, hB, h4, ← h3, mul_pow, pow_succ]
          ring
        rw [hc]
        dsimp only
        rw [Set.indicator_of_mem hω, ← h2, mul_assoc _ B]
        exact mul_le_mul_of_nonneg_left h1
          (mul_nonneg hC₀.le (Real.rpow_nonneg zero_le_three _))
      have h := oneShell_foCondNorm_sq_le hG hcond
        (hXm l hlt z hz i).aestronglyMeasurable hSm hbc (hκ0 l)
      refine h.trans (.of_forall fun ω ↦ le_of_eq (congrArg ENNReal.ofReal (congrArg _ ?_)))
      have h0 : 0 ≤ S.indicator (fun ω ↦ ∑ w ∈ sQ, m w ω ^ 2) ω :=
        Set.indicator_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      rw [hc]
      dsimp only
      rw [mul_pow, mul_pow, Real.sq_sqrt h0]
      ring
    choose! sQ hsQ hbound using hcell
    have h1 := foCondNorm_sum_le (μ := μ) hG (q := 8) (by norm_num) (Finset.Ioc (k + 1) t)
      (X := fun l ω ↦ ∑ z ∈ Z l, ∑ i, term l z i ω) fun l hl ↦
        Finset.measurable_fun_sum _ fun z hz ↦ Finset.measurable_fun_sum _ fun i _ ↦
          htermm l hl z hz i
    have h2 : ∀ᵐ ω ∂μ, ∀ l ∈ Finset.Ioc (k + 1) t,
        @foCondNorm Ω mΩ G μ 8 (fun ω ↦ ∑ z ∈ Z l, ∑ i, term l z i ω) ω ≤
          ∑ z ∈ Z l, ∑ _i : Fin d, ENNReal.ofReal
            (κ l * (64 * A₁ ^ 2 * S.indicator (fun ω ↦ ∑ w ∈ sQ l z, m w ω ^ 2) ω)) := by
      refine (Finset.eventually_all _).2 fun l hl ↦ ?_
      have h3 := foCondNorm_sum_le (μ := μ) hG (q := 8) (by norm_num) (Z l)
        (X := fun z ω ↦ ∑ i, term l z i ω) fun z hz ↦
          Finset.measurable_fun_sum _ fun i _ ↦ htermm l hl z hz i
      have h4 : ∀ᵐ ω ∂μ, ∀ z ∈ Z l,
          @foCondNorm Ω mΩ G μ 8 (fun ω ↦ ∑ i, term l z i ω) ω ≤
            ∑ _i : Fin d, ENNReal.ofReal
              (κ l * (64 * A₁ ^ 2 * S.indicator (fun ω ↦ ∑ w ∈ sQ l z, m w ω ^ 2) ω)) := by
        refine (Finset.eventually_all _).2 fun z hz ↦ ?_
        have h5 := foCondNorm_sum_le (μ := μ) hG (q := 8) (by norm_num) Finset.univ
          (X := fun i ω ↦ term l z i ω) fun i _ ↦ htermm l hl z hz i
        filter_upwards [h5, ae_all_iff.2 fun i ↦ hbound l hl z hz i] with ω h6 h7
        exact h6.trans (Finset.sum_le_sum fun i _ ↦ h7 i)
      filter_upwards [h3, h4] with ω h6 h7
      exact h6.trans (Finset.sum_le_sum fun z hz ↦ h7 z hz)
    filter_upwards [h1, h2] with ω h1 h2
    refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
    set R : ℝ := 64 * A₁ ^ 2 with hR
    set J : ℤ → (Fin d → ℤ) → ℝ := fun l z ↦
      S.indicator (fun ω ↦ ∑ w ∈ sQ l z, m w ω ^ 2) ω with hJ
    have hJ0 : ∀ l z, 0 ≤ J l z := fun l z ↦
      Set.indicator_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hv0 : ∀ l z, 0 ≤ κ l * (R * J l z) := fun l z ↦
      mul_nonneg (hκ0 l) (mul_nonneg (by positivity) (hJ0 l z))
    have hsum : ∀ l, ∑ z ∈ Z l, ∑ _i : Fin d, ENNReal.ofReal (κ l * (R * J l z)) =
        ENNReal.ofReal (d * (κ l * (R * ∑ z ∈ Z l, J l z))) := fun l ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hv0 l z,
        ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ l ∈ Finset.Ioc (k + 1) t, ∑ z ∈ Z l, ∑ _i : Fin d,
      ENNReal.ofReal (κ l * (R * J l z)) ≤ _
    simp only [hsum]
    have hlevel : ∀ l ∈ Finset.Ioc (k + 1) t,
        d * (κ l * (R * ∑ z ∈ Z l, J l z)) ≤
          K₂ * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 *
            ((3 : ℝ) ^ (-((t : ℝ) - l) / 2) * (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - k))) := by
      intro l hl
      obtain ⟨hkl, hlt⟩ := Finset.mem_Ioc.1 hl
      have hJs : ∑ z ∈ Z l, J l z ≤ 2 ^ d * (81 ^ d * ((3 : ℝ) ^ n) ^ d * a ω ^ 2) := by
        by_cases hω : ω ∈ S
        swap
        · rw [Finset.sum_eq_zero fun z _ ↦ by rw [hJ]; exact Set.indicator_of_notMem hω _]
          positivity
        have hJe : ∀ z, J l z = ∑ w ∈ sQ l z, m w ω ^ 2 := fun z ↦ Set.indicator_of_mem hω _
        simp only [hJe]
        refine (oneShell_sum_subcube_cells_le (k := k) (l := l) (by omega) y Y (Z l) (sQ l)
          (fun z hz w hw ↦ (hsQ l hl z hz w hw).1) (fun z hz w hw ↦ (hsQ l hl z hz w hw).2)
          fun w ↦ sq_nonneg (m w ω)).trans ?_
        exact mul_le_mul_of_nonneg_left hω (by positivity)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJs (by positivity)) (hκ0 l)) (Nat.cast_nonneg _)).trans_eq ?_
      set Ql : ℝ := (3 : ℝ) ^ l with hQl
      have hP0 : 0 < P := zpow_pos three_pos _
      have hQ0 : 0 < Ql := zpow_pos three_pos _
      have hncard : ((cellIndex d l t).ncard : ℝ) = (((3 : ℝ) ^ t) / Ql) ^ d := by
        have h : (cellIndex d l t).ncard = (3 ^ d) ^ (t - l).toNat := by
          rw [ncard_cellIndex_eq hlt, descendantsAtScale_eq_descendantsAtDepth (originCube d t)
            (by exact hlt), descendantsAtDepth_card]
          rfl
        have h3 : (3 : ℝ) ^ (t - l).toNat = (3 : ℝ) ^ t / Ql := by
          rw [hQl, ← zpow_sub₀ (three_ne_zero' ℝ), ← zpow_natCast]
          congr 1
          omega
        rw [h, ← h3]
        push_cast
        rw [← pow_mul, ← pow_mul, mul_comm]
      have h3n : (3 : ℝ) ^ n = (3 : ℝ) ^ t / P := by
        rw [hP, ← zpow_sub₀ (three_ne_zero' ℝ), ← zpow_natCast]
        congr 1
        omega
      have hdecay : (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - k)) = (P / Ql) ^ d := by
        rw [hP, hQl, ← zpow_sub₀ (three_ne_zero' ℝ), ← zpow_natCast, ← zpow_mul,
          ← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      have hT0 : (0 : ℝ) < (3 : ℝ) ^ t := zpow_pos three_pos _
      rw [hκ]
      dsimp only
      rw [hncard, h3n, hdecay, hR, hA₁, hK₂, ← hQl]
      simp only [div_pow]
      have e1 : ((3 : ℝ) ^ t) ^ d ≠ 0 := (pow_pos hT0 _).ne'
      have e2 : P ^ d ≠ 0 := (pow_pos hP0 _).ne'
      have e3 : Ql ^ d ≠ 0 := (pow_pos hQ0 _).ne'
      field_simp
    have hlarge := oneShell_large_scale_sum_le d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) t k
    rw [← hρ, hmaxn] at hlarge
    have hF0 : 0 ≤ K₂ * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 := by
      rw [hK₂]
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (hκ0 l) (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ hJ0 l z)))]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum hlevel).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hlarge hF0
  filter_upwards [hhalf, foCondNorm_add_le (μ := μ) hG (q := 8) (by norm_num) hA1m hTm, hfine,
    hcoarse] with ω h1 h2 h3 h4
  refine h1.trans ?_
  set γk : ℝ := (3 : ℝ) ^ (M.gamma * (k : ℝ)) with hγk
  have hγ0 : 0 ≤ γk := Real.rpow_nonneg zero_le_three _
  set V : ℝ := √Kt * σ⁻¹ * γk * a ω * √(1 + (n : ℝ)) * (3 : ℝ) ^ (-(n : ℝ) / 4) with hV
  have hV0 : 0 ≤ V := by
    have := ha0 ω
    have := inv_pos.2 hσ
    positivity
  have h8 : @foCondNorm Ω mΩ G μ 8 D ω ≤ ENNReal.ofReal (V ^ 2) := by
    refine h2.trans ((add_le_add h3 h4).trans ?_)
    have h31 : (0 : ℝ) ≤ (C₂ * γk) ^ 2 * (1 + (n : ℝ)) := by positivity
    have hX0 : 0 ≤ w₀ * a ω ^ 2 * ((C₂ * γk) ^ 2 * (1 + (n : ℝ))) :=
      mul_nonneg (mul_nonneg hw₀0 (sq_nonneg _)) h31
    have hY0 : 0 ≤ K₂ * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 * (ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) := by
      have h3n : (0 : ℝ) ≤ (3 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_nonneg zero_le_three _
      rw [hK₂]
      have := hρ0.le
      positivity
    change ENNReal.ofReal (w₀ * a ω ^ 2) * ENNReal.ofReal _ + _ ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hw₀0 (sq_nonneg _)), ← ENNReal.ofReal_add hX0 hY0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ((3 : ℝ) ^ (-(n : ℝ) / 4)) ^ 2 = (3 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast zero_le_three]
      congr 1
      push_cast
      ring
    have hV2 : V ^ 2 = Kt * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 * (1 + (n : ℝ)) *
        (3 : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [hV]
      simp only [mul_pow, Real.sq_sqrt hKt0.le, hsq,
        Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (n : ℝ) by positivity)]
    have hstep : K₂ * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 * (ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) ≤
        K₂ * σ⁻¹ ^ 2 * γk ^ 2 * a ω ^ 2 * (ρ * (3 : ℝ) ^ (-(n : ℝ) / 2)) * (1 + (n : ℝ)) :=
      le_mul_of_one_le_right hY0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
    refine (add_le_add le_rfl hstep).trans_eq ?_
    rw [hV2, hKt, hw₀]
    ring
  refine (ENNReal.rpow_le_rpow h8 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow hV0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (((2 : ℕ) : ℝ)) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

end AnomalousScaling.FirstOrder
