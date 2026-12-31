module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.FirstOrder.OneShell12.Weights
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Weighted.Moments.Cells
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.LocalStability.Defs.Choices
import AnomalousScaling.FirstOrder.OneShell12.Reduction
import AnomalousScaling.FirstOrder.OneShell12.RootSum
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The weighted reduction of the one-shell estimate

AZ 13:273–287 derives Proposition 3.16(b) from the per-shell bounds
`e.fo.reduction` and the weighted cell-moment estimate.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

theorem oneShell_copy_norm_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [SFinite ν] {f : Ω × X → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod ν)) :
    eLpNorm (fun ω ↦ (∫⁻ x, f (ω, x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ))
      (ENNReal.ofReal 4) μ = eLpNorm f (ENNReal.ofReal 4) (μ.prod ν) := by
  have hm := ((hf.pow_const (4 : ℝ)).lintegral_prod_right' (ν := ν)).pow_const (1 / 4 : ℝ)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
  simp only [enorm_eq_self, one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0),
    lintegral_prod _ (hf.pow_const (4 : ℝ))]

theorem oneShell_copy_norm_add_le {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X} [SFinite ν]
    {f u v : Ω × X → ℝ≥0∞}
    (hu : AEMeasurable u (μ.prod ν)) (hv : AEMeasurable v (μ.prod ν))
    (h : f ≤ᵐ[μ.prod ν] fun z ↦ u z + v z) :
    (fun ω ↦ (∫⁻ x, f (ω, x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)) ≤ᵐ[μ]
      fun ω ↦ (∫⁻ x, u (ω, x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) +
        (∫⁻ x, v (ω, x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h, Measure.ae_ae_of_ae_prod hu.ae_eq_mk,
    Measure.ae_ae_of_ae_prod hv.ae_eq_mk] with ω hω huω hvω
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae (hω.mono fun x hx ↦
    ENNReal.rpow_le_rpow hx (by norm_num))) (by norm_num)).trans ?_
  have hn {g : X → ℝ≥0∞} (hg : AEMeasurable g ν) :
      eLpNorm g (ENNReal.ofReal 4) ν =
        (∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
    simp only [enorm_eq_self]
  have hu' : u ∘ Prod.mk ω =ᵐ[ν] hu.mk u ∘ Prod.mk ω := huω
  have hv' : v ∘ Prod.mk ω =ᵐ[ν] hv.mk v ∘ Prod.mk ω := hvω
  have hmu := (hu.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr hu'.symm
  have hmv := (hv.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr hv'.symm
  change (∫⁻ x, ((u ∘ Prod.mk ω + v ∘ Prod.mk ω) x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) ≤
    (∫⁻ x, ((u ∘ Prod.mk ω) x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) +
    (∫⁻ x, ((v ∘ Prod.mk ω) x) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)
  rw [← hn (hmu.add hmv), ← hn hmu, ← hn hmv]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by norm_num))

/-- The weights of the cell vectors have the moment bounds at the root, by Theorem
`t.wt.moments`(c). -/
theorem cellWeights_rootMoments {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    LocalStability.RootMoments (fun _ : Unit ↦ LocalStability.cellWeights d κ) cstar := by
  obtain ⟨cb, hcb, H⟩ := Weighted.t_wt_moments_c_of_one_le d hd cstar κ hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, fun Estar N D hE hN hN' hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, H⟩ := H Estar N D hE hN hN' hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun _ ↦ ⟨C, hC, fun c hc ↦ ?_⟩⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro γ p hr M hM hR n r b z w ⟨e, e', he, he', hmono, l', hl₁, hl₂, rfl⟩ l hl' hl hz h V rs
    T cV hTa hroot ι hι Y E hAdm
  obtain rfl : l' = l := hl₂.trans hl'.symm
  obtain ⟨-, hweight, hmean⟩ := H γ p hr M hM hR n e e' he he' r b 2 ⟨one_le_two, le_rfl⟩ hmono V z
    hl hl' rfl rfl
  obtain ⟨hS0, hS, -, -⟩ := hmono b b le_rfl le_rfl
  rw [← residueScale, ← hl'] at hS0 hS
  refine (lintegral_congr fun ω ↦ (congrArg _ (LocalStability.locWeight_eq_inv_mul M n e e' p hl z
    ω)).trans (mul_left_comm _ _ _)).trans_le ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hS0.ne')]
  refine (mul_le_mul' le_rfl ((hweight T cV hTa hroot ι Y E hAdm).trans_eq
    (congrArg _ hmean))).trans_eq ?_
  rw [mul_left_comm]
  exact (congrArg _ (ENNReal.inv_mul_cancel hS0.ne' hS.ne)).trans (mul_one _)

/-- Step 1 of the proof of Proposition 3.16(b). The hypotheses on `cent`, `rem`, `ρ` and
the admissible expansions are the four bounds of (e.fo.reduction) and the bound on the sum
of the `ρ`s. The copy in each fourth moment has the law of the corresponding shell.
The weight is `1 + w`, where `w` has mean one and belongs to a class `𝒲 t` of a family with the
moment bounds at the root at the choice `P` of the parameters, which is that of the expansions; `c₀`
does not depend on `t`. This version uses the pressure
range. The expansions use a common countable index type, which can be the disjoint union of the
original index types with zero coefficients on the other shells' indices. -/
theorem one_shell_reduction_of_weight
    {d : ℕ} [NeZero d] {cstar κ : ℝ} {P : LocalStability.ExpansionParams}
    {Λ : Type*} {𝒲 : Λ → LocalStability.WeightClass d κ}
    (h𝒲 : LocalStability.RootMomentsAt 𝒲 cstar P) :
    ∀ Cstep : ℝ, 1 ≤ Cstep →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b j : ℕ),
    ∀ (m L L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j : ℕ) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∀ w ∈ 𝒲 t M p n r (b - 1 - j) i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
    let h := (blockLength κ M.gamma).toNat
    let V := AnomalousScaling.TwoLevel.rootWindow n L' i.1.2 hs.1 fun k ↦ by
      have hdvd := (pow_dvd_pow (3 : ℤ)
        (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right hs.2.1 2) n))).trans (i.2.1.1 k)
      simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 k) hdvd
    let rs := rStar P.cT cstar M.gamma h
    let s := Finset.Ioc L' m
    let μ := completedLaw M
    let ν (k : ℤ) := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    letI : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    let F (k : ℤ) (z : (ℤ → ShellField d) × ShellField d) :=
      ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1 - resampledSlope M hs i k z.1 z.2))
    let copyNorm (k : ℤ) := fun (f : (ℤ → ShellField d) × ShellField d → ℝ≥0∞)
        (ω : ℤ → ShellField d) ↦ (∫⁻ x, f (ω, x) ^ (4 : ℝ) ∂ν k) ^ (1 / 4 : ℝ)
    let cond (f : (ℤ → ShellField d) → ℝ≥0∞) := foCondNorm (sigmaLE M L' Set.univ) μ 4 f
    ∀ (T : Finset ℤ), IsAdapted n h r (b - 1 - j) T → IsRoot h P.Nstar V L' T →
    ∀ (cent rem : ℤ → (ℤ → ShellField d) × ShellField d → ℝ≥0∞),
      (∀ k ∈ s, AEMeasurable (cent k) (μ.prod (ν k))) →
      (∀ k ∈ s, AEMeasurable (rem k) (μ.prod (ν k))) →
      (∀ k ∈ s, F k ≤ᵐ[μ.prod (ν k)] fun z ↦ cent k z + rem k z) →
    ∀ (ρ : ℤ → ℝ≥0∞) (Y : ℤ → (ℤ → ShellField d) → ℝ≥0∞),
      (∀ k ∈ s, cond (copyNorm k (cent k)) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (Cstep * Real.sqrt γ * oneShellWeight γ L m k)) →
      (∀ k ∈ s, eLpNorm (rem k) (ENNReal.ofReal 4) (μ.prod (ν k)) ≤ ρ k) →
      (∀ k ∈ s, cond (copyNorm k (rem k)) ≤ᵐ[μ] Y k) →
    ∀ (ι : Type) [Countable ι]
      (E : ∀ k : s, RootExpansion M M.nu M.gamma (sigmaBar M) P.CX P.δcnt P.ε₀ h T V L' P.s₀ rs ι
        (Y k)),
      (∀ k α, ((E k).index α).Admissible P.D P.aStar) →
      (∀ k : s, (E k).norm P.CX (radiusProfile P.Ct p M.gamma rs)
        (ENNReal.ofReal (16 * ((P.D : ℝ) + 3) * p)) ≤ ρ k) →
      ENNReal.ofReal (Real.sqrt γ) * (∑ k ∈ s, ρ k) ≤ ENNReal.ofReal (Cstep * γ) →
      ∫⁻ ω, (1 + w ω) *
        ∑ k ∈ s, ENNReal.ofReal (Real.sqrt γ) *
          μ⁻[fun ω' ↦ ∫⁻ x, ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' x) ^ 4)
              ∂ν k | sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂μ ≤
        ENNReal.ofReal (C * γ) := by
  intro Cstep hstep
  obtain ⟨c₀, hc₀, H⟩ := h𝒲
  obtain ⟨Cω, hCω, hω⟩ := sum_oneShellWeight_le
  refine ⟨c₀, hc₀, fun t ↦ ?_⟩
  obtain ⟨Cw, hCw, H⟩ := H t
  have hu : 1 ≤ Cw + 1 + Cω := by linarith only [hCw, hCω]
  refine ⟨4 * (Cw + 1 + Cω) * Cstep,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hu) hstep,
    fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n r b j m L L' hL' hs i w hw hwm hw1 h V rs s μ ν F copyNorm cond
    T hTa hroot cent rem hcent hrem hsplit ρ Y hcond hplain hY ι hι E hAdm hEρ hρ
  let mΩ : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hγ : 0 ≤ γ := hr.1.le
  have hCw0 := zero_le_one.trans hCw
  have hstep0 := zero_le_one.trans hstep
  have hG : sigmaLE M L' Set.univ ≤ completedSigma M := sigmaLE_le_completedSigma M L' Set.univ
  have hQm : Measurable[completedSigma M] w := hwm.mono (sigmaLE_le_completedSigma M _ _) le_rfl
  have hz (k : Fin d) : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k := by
    have hdvd := (pow_dvd_pow (3 : ℤ)
      (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right hs.2.1 2) n))).trans (i.2.1.1 k)
    simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 k) hdvd
  have hweight := H γ p hr M hM hR n r (b - 1 - j) i.1.2 w hw L' hL' hs.1 hz
  have hQS : (∫⁻ ω, w ω ∂μ) = 1 :=
    (AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (NullMeasurable.aemeasurable hQm)).trans hw1
  let a := ENNReal.ofReal (Real.sqrt γ)
  let A (k : ℤ) := ENNReal.ofReal (Cstep * Real.sqrt γ * oneShellWeight γ L m k)
  let Z := ENNReal.ofReal (Cstep * γ)
  let B := ENNReal.ofReal (Cw + 1 + Cω) * Z
  let R (ω : ℤ → ShellField d) := ∑ k ∈ s, a * cond (copyNorm k (rem k)) ω
  have hmR : Measurable[completedSigma M] R := s.measurable_fun_sum fun k _ ↦
    measurable_const.mul ((measurable_foCondNorm (sigmaLE M L' Set.univ) μ 4 (copyNorm k (rem k))).mono hG le_rfl)
  let q := ENNReal.ofReal (16 * ((P.D : ℝ) + 3) * p)
  let profile := radiusProfile P.Ct p M.gamma rs
  obtain ⟨U, hU, hUn⟩ := exists_oneShell_sum_expansion
    (outsideSigma_le_completedSigma M V) s E hAdm a P.CX profile q
  have hdom : R ≤ᵐ[μ] fun ω ↦ ∑ k : s, a * Y k ω := by
    filter_upwards [Filter.eventually_all_finset s |>.2 hY] with ω hω
    dsimp only [R]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul' le_rfl (hω k k.2)
  -- The expansion also dominates the actual sum of the conditional remainder norms.
  let U' : RootExpansion M M.nu M.gamma (sigmaBar M) P.CX P.δcnt P.ε₀ h T V L' P.s₀ rs (s × ι) R :=
    { coeff := U.coeff
      index := U.index
      measurable_coeff := U.measurable_coeff
      dominates := hdom.trans U.dominates }
  have hρ' : ∑ k ∈ s, a * ρ k ≤ Z := by
    rw [← Finset.mul_sum]
    exact hρ
  have hUn' : U'.norm P.CX profile q ≤ Z := by
    refine hUn.trans ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hEρ k) a).trans ?_)
    rw [Finset.sum_coe_sort s (fun k : ℤ ↦ a * ρ k)]
    exact hρ'
  have hB (x : ℝ) (hx : x ≤ Cw + 1 + Cω) : ENNReal.ofReal x * Z ≤ B :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hx) le_rfl
  have hA : ∑ k ∈ s, a * A k ≤ B := by
    have heq (k : ℤ) :
        a * A k = Z * ENNReal.ofReal (oneShellWeight γ L m k) := by
      dsimp only [a, A, Z]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hstep0 hγ)]
      congr 1
      rw [show Real.sqrt γ * (Cstep * Real.sqrt γ * oneShellWeight γ L m k) =
        Cstep * (Real.sqrt γ * Real.sqrt γ) * oneShellWeight γ L m k by ring,
        Real.mul_self_sqrt hγ]
    calc
      _ = Z * ENNReal.ofReal (∑ k ∈ s, oneShellWeight γ L m k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ oneShellWeight_nonneg γ (Finset.mem_Ioc.1 hk).2),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ heq k
      _ ≤ ENNReal.ofReal Cω * Z := by
        rw [mul_comm Z]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hω (hr.2.1.trans hγ₀.2) L' L m)) le_rfl
      _ ≤ B := hB _ (by linarith only [hCw])
  have hmoment : (∫⁻ ω, w ω * R ω ^ p ∂μ) ≤ B ^ p * 1 := by
    simp_rw [mul_comm (w _), mul_one]
    exact (hweight T L' hTa hroot (s × ι) R U' hU).trans (ENNReal.rpow_le_rpow
      ((mul_le_mul' le_rfl hUn').trans (hB _ (by linarith only [hCω]))) hp0)
  have hμ : μ.IsComplete := @Measure.completion.isComplete _ MeasurableSpace.pi
    (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P)
  have hcopy (k : ℤ) {f : (ℤ → ShellField d) × ShellField d → ℝ≥0∞}
      (hf : AEMeasurable f (μ.prod (ν k))) : Measurable[completedSigma M] (copyNorm k f) :=
    aemeasurable_iff_measurable.1 (((hf.pow_const (4 : ℝ)).lintegral_prod_right').pow_const _)
  have hx := lintegral_oneShell_le_of_weighted_moment (mΩ := completedSigma M) (μ := μ) hG s
    (fun k hk ↦ hcopy k (hcent k hk)) (fun k hk ↦ hcopy k (hrem k hk))
    (fun k hk ↦ oneShell_copy_norm_add_le (hcent k hk) (hrem k hk) (hsplit k hk))
    hcond (fun k hk ↦ (oneShell_copy_norm_eq (hrem k hk)).trans_le (hplain k hk)) hp ENNReal.one_ne_top
    hQm hmR hQS (Filter.EventuallyLE.rfl) hmoment hA
    (hρ'.trans (by simpa only [ENNReal.ofReal_one, one_mul] using hB 1 hu))
  have hpow (k : ℤ) (ω : ℤ → ShellField d) (x : ShellField d) :
      F k (ω, x) ^ (4 : ℝ) = ENNReal.ofReal
        (matrixOperatorNorm (coarseSlope M hs i ω - resampledSlope M hs i k ω x) ^ 4) := by
    dsimp only [F]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact (ENNReal.ofReal_pow (matrixOperatorNorm_nonneg _) 4).symm
  have hF (k : ℤ) (ω : ℤ → ShellField d) :
      cond (copyNorm k (F k)) ω =
        μ⁻[fun ω' ↦ ∫⁻ x, ENNReal.ofReal
          (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' x) ^ 4)
          ∂ν k | sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) := by
    simp only [cond, foCondNorm, copyNorm, one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0),
      hpow]
  have hBound : 4 * B = ENNReal.ofReal ((4 * (Cw + 1 + Cω) * Cstep) * γ) := by
    dsimp only [B, Z]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (le_trans zero_le_one hu),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  change (∫⁻ ω, (1 + w ω) * ∑ k ∈ s, a * cond (copyNorm k (F k)) ω ∂μ) ≤ 4 * B * 1 at hx
  rw [hBound, mul_one] at hx
  simpa only [hF, a] using hx

/-- The weighted reduction for the weights of the cell vectors. -/
theorem one_shell_reduction_of_one_le
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∀ Cstep : ℝ, 1 ≤ Cstep →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b j : ℕ),
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ (m L L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j : ℕ) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    let h := (blockLength κ M.gamma).toNat
    let V := AnomalousScaling.TwoLevel.rootWindow n L' i.1.2 hs.1 fun k ↦ by
      have hdvd := (pow_dvd_pow (3 : ℤ)
        (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right hs.2.1 2) n))).trans (i.2.1.1 k)
      simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 k) hdvd
    let rs := rStar cT cstar M.gamma h
    let s := Finset.Ioc L' m
    let μ := completedLaw M
    let ν (k : ℤ) := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    letI : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    let F (k : ℤ) (z : (ℤ → ShellField d) × ShellField d) :=
      ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1 - resampledSlope M hs i k z.1 z.2))
    let copyNorm (k : ℤ) := fun (f : (ℤ → ShellField d) × ShellField d → ℝ≥0∞)
        (ω : ℤ → ShellField d) ↦ (∫⁻ x, f (ω, x) ^ (4 : ℝ) ∂ν k) ^ (1 / 4 : ℝ)
    let cond (f : (ℤ → ShellField d) → ℝ≥0∞) := foCondNorm (sigmaLE M L' Set.univ) μ 4 f
    ∀ (T : Finset ℤ), IsAdapted n h r (b - 1 - j) T → IsRoot h Nstar V L' T →
    ∀ (cent rem : ℤ → (ℤ → ShellField d) × ShellField d → ℝ≥0∞),
      (∀ k ∈ s, AEMeasurable (cent k) (μ.prod (ν k))) →
      (∀ k ∈ s, AEMeasurable (rem k) (μ.prod (ν k))) →
      (∀ k ∈ s, F k ≤ᵐ[μ.prod (ν k)] fun z ↦ cent k z + rem k z) →
    ∀ (ρ : ℤ → ℝ≥0∞) (Y : ℤ → (ℤ → ShellField d) → ℝ≥0∞),
      (∀ k ∈ s, cond (copyNorm k (cent k)) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (Cstep * Real.sqrt γ * oneShellWeight γ L m k)) →
      (∀ k ∈ s, eLpNorm (rem k) (ENNReal.ofReal 4) (μ.prod (ν k)) ≤ ρ k) →
      (∀ k ∈ s, cond (copyNorm k (rem k)) ≤ᵐ[μ] Y k) →
    ∀ (ι : Type) [Countable ι]
      (E : ∀ k : s, RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs ι (Y k)),
      (∀ k α, ((E k).index α).Admissible D aStar) →
      (∀ k : s, (E k).norm CX (radiusProfile Ct p M.gamma rs)
        (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)) ≤ ρ k) →
      ENNReal.ofReal (Real.sqrt γ) * (∑ k ∈ s, ρ k) ≤ ENNReal.ofReal (Cstep * γ) →
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ s, ENNReal.ofReal (Real.sqrt γ) *
          μ⁻[fun ω' ↦ ∫⁻ x, ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' x) ^ 4)
              ∂ν k | sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂μ ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L' := by
  obtain ⟨cb, hcb, H⟩ := cellWeights_rootMoments hd hcstar hκ
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀ ↦
    (H cT hcT ε₀ δcnt CX hε hδ hCX Nstar aStar s₀ hNstar hs₀).imp fun E₀ H Estar N D hE hN hN' hD ↦
      (H Estar N D hE hN hN' hD).imp fun Cfr ⟨hCfr, H⟩ ↦ ⟨hCfr, fun Ct hCt Cstep hstep ↦ ?_⟩⟩
  obtain ⟨c₀, hc₀, H⟩ := one_shell_reduction_of_weight (H Ct hCt) Cstep hstep
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b j hmono m L L' hL' hs i h V rs s μ ν F copyNorm cond
    T hTa hroot cent rem hcent hrem hsplit ρ Y hcond hplain hY ι hι E hAdm hEρ hρ
  have hmono' : AlmostMonotone M n e e' p κ r 2 (b - 1 - j) :=
    fun a a' ha ha' ↦ hmono a a' ha (ha'.trans (Nat.sub_le ..))
  obtain ⟨hw, hwm, hw1⟩ := LocalStability.locWeight_spec hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩ M hM hR
    he he' hr.2.2.1 hmono' hs.1 hL' i.1.2
  obtain ⟨hS0, hS, -, -⟩ := hmono' _ _ le_rfl le_rfl
  rw [← residueScale, ← hL'] at hS0 hS
  refine (lintegral_congr fun ω ↦ (congrArg (· * _) (LocalStability.structureFunction_add_cellAvg_eq
    M hs i hS0 hS ω)).trans (mul_assoc _ _ _)).trans_le ?_
  rw [lintegral_const_mul' _ _ hS.ne, mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (H γ p hr M hM hR n r b j m L L' hL' hs i _ hw hwm hw1 T hTa hroot cent rem
    hcent hrem hsplit ρ Y hcond hplain hY ι E hAdm hEρ hρ) _

/-- The original order-two weighted reduction. -/
theorem one_shell_reduction_of_if (hW : AnomalousScaling.Interfaces.WeightedMomentsCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∀ Cstep : ℝ, 1 ≤ Cstep →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b j : ℕ),
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ (m L L' : ℤ), L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j : ℕ) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    let h := (blockLength κ M.gamma).toNat
    let V := AnomalousScaling.TwoLevel.rootWindow n L' i.1.2 hs.1 fun k ↦ by
      have hdvd := (pow_dvd_pow (3 : ℤ)
        (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right hs.2.1 2) n))).trans (i.2.1.1 k)
      simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 k) hdvd
    let rs := rStar cT cstar M.gamma h
    let s := Finset.Ioc L' m
    let μ := completedLaw M
    let ν (k : ℤ) := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    letI : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    let F (k : ℤ) (z : (ℤ → ShellField d) × ShellField d) :=
      ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1 - resampledSlope M hs i k z.1 z.2))
    let copyNorm (k : ℤ) (f : (ℤ → ShellField d) × ShellField d → ℝ≥0∞)
        (ω : ℤ → ShellField d) := (∫⁻ x, f (ω, x) ^ (4 : ℝ) ∂ν k) ^ (1 / 4 : ℝ)
    let cond (f : (ℤ → ShellField d) → ℝ≥0∞) := foCondNorm (sigmaLE M L' Set.univ) μ 4 f
    ∀ (T : Finset ℤ), IsAdapted n h r (b - 1 - j) T → IsRoot h Nstar V L' T →
    ∀ (cent rem : ℤ → (ℤ → ShellField d) × ShellField d → ℝ≥0∞),
      (∀ k ∈ s, AEMeasurable (cent k) (μ.prod (ν k))) →
      (∀ k ∈ s, AEMeasurable (rem k) (μ.prod (ν k))) →
      (∀ k ∈ s, F k ≤ᵐ[μ.prod (ν k)] fun z ↦ cent k z + rem k z) →
    ∀ (ρ : ℤ → ℝ≥0∞) (Y : ℤ → (ℤ → ShellField d) → ℝ≥0∞),
      (∀ k ∈ s, cond (copyNorm k (cent k)) ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (Cstep * Real.sqrt γ * oneShellWeight γ L m k)) →
      (∀ k ∈ s, eLpNorm (rem k) (ENNReal.ofReal 4) (μ.prod (ν k)) ≤ ρ k) →
      (∀ k ∈ s, cond (copyNorm k (rem k)) ≤ᵐ[μ] Y k) →
    ∀ (ι : Type) [Countable ι]
      (E : ∀ k : s, RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs ι (Y k)),
      (∀ k α, ((E k).index α).Admissible D aStar) →
      (∀ k : s, (E k).norm CX (radiusProfile Ct p M.gamma rs)
        (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)) ≤ ρ k) →
      ENNReal.ofReal (Real.sqrt γ) * (∑ k ∈ s, ρ k) ≤ ENNReal.ofReal (Cstep * γ) →
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ s, ENNReal.ofReal (Real.sqrt γ) *
          μ⁻[fun ω' ↦ ∫⁻ x, ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' x) ^ 4)
              ∂ν k | sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂μ ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L' := by
  have := hW
  have H := one_shell_reduction_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.FirstOrder
