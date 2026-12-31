module

public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Energy.Zero.Contraction
import MatrixChaos.Energy.Zero.RestartTrunc
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
import MatrixChaos.Frozen.exists_smooth_version_sepChaos
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.Topology.UrysohnsLemma

/-! Proof of `MatrixChaos.ae_energyLimit_eq_zero`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

open Energy in
private theorem energyZero_ae_test_diag
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (ha : 2 * (d : ℝ) ≤ energyExponent d σS2 β)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens)
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsContJointVersion hX β E)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) (i : Fin d) :
    ∀ᵐ ω ∂P, (matrixIntegral (ν ω) (fun x => f x • dens ω x)) i i = 0 := by
  let V := EuclideanSpace ℝ (Fin d)
  let hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 := Kernel.k2_apply_zero hk
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  let U (n : ℕ) (ω : Ω) := energyM σS2 σΩ2 β E n f ω i i
  let q (t : ℝ≥0) (ω : Ω) (x : V) := energyDensity σS2 σΩ2 β E t ω x i i
  let L ω := (matrixIntegral (ν ω) (fun x => f x • dens ω x)) i i
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hM := (martingale_energyM hd hS hΩ hk₁ hk0 hX hβ hE.2.2 hf.measurable
    (hfs.exists_bound_of_continuous hf) (hfs.isCompact.isBounded.subset (subset_tsupport _)) hf0).1 i i
  have hUm (n : ℕ) : Measurable (U n) :=
    (hM.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl
  have hq0 (t : ℝ≥0) (ω : Ω) (x : V) : 0 ≤ q t ω x := by
    change 0 ≤ energyDensity σS2 σΩ2 β E t ω x i i
    rw [energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_self_nonneg (E t ω x j i))
  have hU0 (n : ℕ) (ω : Ω) : 0 ≤ U n ω :=
    integral_nonneg fun x => mul_nonneg (hf0 x) (hq0 _ _ _)
  have hL : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hν.2 E hE] with ω hω
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hω f hf hfs) i) i).comp tendsto_natCast_atTop_atTop
  have hδ : 0 < gaussianReal 0 1 (Ioi 1) :=
    (gaussianReal_energy_tail (v := 1) one_ne_zero (a := 0) (by positivity)).1
  have hc : 1 - gaussianReal 0 1 (Ioi 1) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne'
  refine ae_zero_of_truncated_contraction hUm hU0 hL hc fun s => ?_
  let r : ℝ≥0 := s
  let hR := Separable.isSepNoise_restart hX r hk₁.1
  obtain ⟨A, hA, hAc, _, _⟩ := exists_smooth_version_sepChaos hd hS.le hΩ hne hk hR β
  have hCont (t : ℝ≥0) (ω : Ω) : Continuous (A t ω) :=
    continuous_pi fun i => continuous_pi fun j => (hAc t ω i j).continuous
  obtain ⟨R, hR₀⟩ := (hfs.isCompact.isBounded.subset
    (subset_tsupport f)).subset_closedBall (0 : V)
  let D : Set V := Metric.closedBall 0 (Real.exp (r : ℝ) * R)
  have hD (x : V) (hx : f x ≠ 0) : Real.exp (r : ℝ) • x ∈ D := by
    have hh := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at hh
    change Real.exp (r : ℝ) • x ∈ Metric.closedBall 0 (Real.exp (r : ℝ) * R)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
  let b (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)
  have hb : Tendsto b atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let G (n : ℕ) := energyLargeEvent A σS2 σΩ2 β n D (b n)
  obtain ⟨hG, hsmall⟩ := tendsto_measure_energyLargeEvent hd hS hΩ hβ hk hR hA hCont
    Metric.isBounded_closedBall hb
  refine ⟨G, hG, hsmall, fun n hn => ?_⟩
  let w (ω : Ω) : ℝ := (1 + max (U s ω) 0)⁻¹
  let W (ω : Ω) := ENNReal.ofReal (w ω)
  have hw0 (ω : Ω) : 0 ≤ w ω := by dsimp [w]; positivity
  have hw : Measurable[ℱ r] w :=
    (measurable_const.add ((hM.stronglyMeasurable r).measurable.max measurable_const)).inv
  have hW : Measurable[ℱ r] W := hw.ennreal_ofReal
  let F (t : ℝ≥0) (ω : Ω) (x : V) := ENNReal.ofReal (f x * q t ω x)
  have hF (t : ℝ≥0) : Measurable fun p : Ω × V => F t p.1 p.2 :=
    ((hf.measurable.comp measurable_snd).mul
      (measurable_energyDensity_apply hE.2.2 t i i)).ennreal_ofReal
  have hFeq (m : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (U m ω) = ∫⁻ x, F m ω x := by
    filter_upwards [ae_locallyIntegrable_energyDensity hd hS hΩ hk₁ hk0 hE.2.2 m] with ω hω
    exact ofReal_integral_eq_lintegral_ofReal
      ((hω i i).integrable_smul_left_of_hasCompactSupport hf hfs)
      (.of_forall fun x => mul_nonneg (hf0 x) (hq0 _ _ _))
  have hswap (t : ℝ≥0) (B : Set Ω) (hB : MeasurableSet B) :
      (∫⁻ ω, B.indicator (fun ω => W ω * ∫⁻ x, F t ω x) ω ∂P) =
        ∫⁻ x, ∫⁻ ω, B.indicator (fun ω => W ω * F t ω x) ω ∂P := by
    let J (ω : Ω) (x : V) := B.indicator (fun ω => W ω * F t ω x) ω
    have hJ : Measurable (Function.uncurry J) :=
      (((hW.mono (ℱ.le r) le_rfl).comp measurable_fst).mul (hF t)).indicator
        (hB.preimage measurable_fst)
    rw [← lintegral_lintegral_swap (μ := P) (ν := volume) (f := J) hJ.aemeasurable]
    apply lintegral_congr
    intro ω
    by_cases h : ω ∈ B
    · simp only [J, indicator_of_mem h]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    · simp [J, indicator_of_notMem h]
  have hstart :
      (∫⁻ ω, ENNReal.ofReal (w ω * U s ω) ∂P) = ∫⁻ x, ∫⁻ ω, W ω * F r ω x ∂P := by
    calc
      _ = ∫⁻ ω, W ω * (∫⁻ x, F r ω x) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hFeq s] with ω hω
        rw [ENNReal.ofReal_mul (hw0 ω), hω]
      _ = _ := by simpa only [indicator_univ] using hswap r univ MeasurableSet.univ
  have hend :
      (∫⁻ ω, (G n)ᶜ.indicator (fun ω => ENNReal.ofReal (w ω * U (s + n) ω)) ω ∂P) =
        ∫⁻ x, ∫⁻ ω, (G n)ᶜ.indicator (fun ω => W ω * F (r + n) ω x) ω ∂P := by
    apply (lintegral_congr_ae ?_).trans (hswap (r + n) (G n)ᶜ (hG n).compl)
    filter_upwards [hFeq (s + n)] with ω hω
    by_cases h : ω ∈ (G n)ᶜ
    · rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_mul (hw0 ω), hω, Nat.cast_add]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  change (∫⁻ ω, (G n)ᶜ.indicator (fun ω => ENNReal.ofReal (w ω * U (s + n) ω)) ω ∂P) ≤
    (∫⁻ ω, ENNReal.ofReal (w ω * U s ω) ∂P) * _
  rw [hstart, hend, ← lintegral_mul_const' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  apply lintegral_mono
  intro x
  by_cases hx : f x = 0
  · simp [F, hx]
  let e : Fin d → ℝ := Pi.single i 1
  have he : e ⬝ᵥ e = 1 := by rw [single_one_dotProduct]; simp [e]
  have hq (t : ℝ≥0) (ω : Ω) :
      e ⬝ᵥ (energyDensity σS2 σΩ2 β E t ω x *ᵥ e) = q t ω x := by
    simp only [e, single_one_dotProduct, mulVec_single_one, col_apply, q]
  have htr := lintegral_energy_restart_truncated hd hS hΩ hk₁ hk0 ha hE.2.2 r n hn
    hA x (hD x hx) he hW
  simp only [hq] at htr
  simp_rw [F, ENNReal.ofReal_mul (hf0 x),
    show ∀ a b : ℝ≥0∞, a * (ENNReal.ofReal (f x) * b) = ENNReal.ofReal (f x) * (a * b)
      from fun a b => by ac_rfl,
    indicator_const_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  exact mul_le_mul_right htr _

/-- Theorem 4.5(v), last sentence (and the last clause of Theorem 5.4(iv)): under (K2),
`σ_S² > 0`, `β ≠ 0` and `a_E ≥ 2d`, `𝓜_∞ = 0` almost surely. -/
theorem ae_energyLimit_eq_zero (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : 2 * (d : ℝ) ≤ energyExponent d σS2 β) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ν ω = 0 := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  have hk₁ := SatisfiesK2.satisfiesK1 hd hk₀
  have hk0 := Kernel.k2_apply_zero hk₀
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨E, hE⟩ := exists_isContJointVersion_sepChaos hd hS.le hΩ hne hk₁ hk0 hX β
  have hcut (n : ℕ) : ∃ f : C(V, ℝ), HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      EqOn f 1 (Metric.closedBall 0 (n : ℝ)) := by
    obtain ⟨f, h1, _, hfs, hr⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall (0 : V) (n : ℝ)) isClosed_empty (disjoint_empty _)
    exact ⟨f, hfs, fun x => (hr x).1, h1⟩
  choose f hfs hf0 hf1 using hcut
  have htest (n : ℕ) (i : Fin d) :=
    energyZero_ae_test_diag hd hS hΩ hk₀ hX hβ haE hν hE (f n).continuous (hfs n) (hf0 n) i
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (htest n)] with ω hω
  have hballs (n : ℕ) : ν ω (Metric.closedBall 0 (n : ℝ)) = 0 := by
    let := (hν.1 ω).locallyFinite
    have hif : Integrable (fun x => f n x) (ν ω) :=
      (f n).continuous.integrable_of_hasCompactSupport (hfs n)
    have ht : ∫ x, f n x ∂ν ω = 0 := by
      rw [← (hν.1 ω).trace_matrixIntegral_smul hif]
      exact Finset.sum_eq_zero fun i _ => hω n i
    have hvan := (integral_eq_zero_iff_of_nonneg (hf0 n) hif).mp ht
    apply measure_mono_null (t := {x | f n x ≠ 0}) _ (ae_iff.mp hvan)
    intro x hx
    change f n x ≠ 0
    rw [hf1 n hx]
    exact one_ne_zero
  rw [← Measure.measure_univ_eq_zero, ← Metric.iUnion_closedBall_nat (0 : V)]
  exact measure_iUnion_null hballs

end MatrixChaos.Provider
