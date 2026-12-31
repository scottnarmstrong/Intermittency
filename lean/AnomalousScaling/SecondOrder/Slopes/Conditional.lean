module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.InfinitePi

/-!
# Conditional inequalities for the coarse slope

The tools of the proof of AZ Lemma `l.so.slopes` (`sections/11-second-order.tex:64-92`): the
conditional Lyapunov and Cauchy–Schwarz inequalities for the conditional power means
`foCondNorm`, their value on a variable independent of the conditioning, the tower property
with a weight, and the representation of a function of a set of shells by a variable measurable
for these shells.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

section Conditional

variable {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

/-- `‖f‖_{L^t} = (∫ f^t)^{1/t}` for a nonnegative extended variable. -/
theorem so_eLpNorm_ofReal {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    eLpNorm f (ENNReal.ofReal t) μ = (∫⁻ ω, f ω ^ t ∂μ) ^ (1 / t) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [ht]) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal ht.le]
  simp only [enorm_eq_self]

variable [IsProbabilityMeasure μ]

/-- The conditional Lyapunov inequality. -/
theorem so_condNorm_mono_exponent (hG : G ≤ mΩ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ) :
    @foCondNorm Ω mΩ G μ s Y ≤ᵐ[μ] @foCondNorm Ω mΩ G μ t Y := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact .of_forall fun _ ↦ le_rfl
  have ht : 0 < t := hs.trans hlt
  have h1 : 1 < t / s := (one_lt_div hs).2 hlt
  have h := AnomalousScaling.Weighted.wtCondLExp_holder hG (μ := μ) (f := fun ω ↦ Y ω ^ s) (g := fun _ ↦ 1)
    (hY.pow_const s) aemeasurable_const (Real.HolderConjugate.conjExponent h1)
  have hpow : (fun ω ↦ (Y ω ^ s) ^ (t / s)) = fun ω ↦ Y ω ^ t := funext fun ω ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne']
  have hone : μ⁻[fun _ : Ω ↦ (1 : ℝ≥0∞) | G] = fun _ ↦ 1 := condLExp_const hG μ 1
  simp only [mul_one, ENNReal.one_rpow, hpow, hone] at h
  filter_upwards [h] with ω hω
  refine (ENNReal.rpow_le_rpow hω (one_div_nonneg.2 hs.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul, show 1 / (t / s) * (1 / s) = 1 / t by field_simp]
  rfl

/-- The conditional power mean of a variable independent of the conditioning is its norm. -/
theorem so_condNorm_indep (hG : G ≤ mΩ) {W : Ω → ℝ≥0∞} (hW : Measurable W)
    (hind : Indep G (MeasurableSpace.comap W inferInstance) μ) {t : ℝ} (ht : 0 < t) :
    @foCondNorm Ω mΩ G μ t W =ᵐ[μ] fun _ ↦ eLpNorm W (ENNReal.ofReal t) μ := by
  filter_upwards [AnomalousScaling.SubGaussian.condLExp_comp_of_indep (μ := μ) hG hW hind
    (f := fun q : Ω × ℝ≥0∞ ↦ q.2 ^ t) (measurable_snd.pow_const t)] with ω hω
  rw [foCondNorm, hω, so_eLpNorm_ofReal hW.aemeasurable ht]

/-- The conditional Cauchy–Schwarz inequality. -/
theorem so_condNorm_mul_le (hG : G ≤ mΩ) {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {t : ℝ} (ht : 0 < t) :
    @foCondNorm Ω mΩ G μ t (fun ω ↦ X ω * Y ω) ≤ᵐ[μ]
      fun ω ↦ @foCondNorm Ω mΩ G μ (2 * t) X ω * @foCondNorm Ω mΩ G μ (2 * t) Y ω := by
  have h := AnomalousScaling.Weighted.wtCondLExp_holder hG (μ := μ) (f := fun ω ↦ X ω ^ t)
    (g := fun ω ↦ Y ω ^ t) (hX.pow_const t) (hY.pow_const t) Real.HolderConjugate.two_two
  have e : ∀ Z : Ω → ℝ≥0∞, (fun ω ↦ (Z ω ^ t) ^ (2 : ℝ)) = fun ω ↦ Z ω ^ (2 * t) :=
    fun Z ↦ funext fun ω ↦ by rw [← ENNReal.rpow_mul, mul_comm]
  simp only [e, ← ENNReal.mul_rpow_of_nonneg _ _ ht.le] at h
  filter_upwards [h] with ω hω
  refine (ENNReal.rpow_le_rpow hω (one_div_nonneg.2 ht.le)).trans_eq ?_
  have he : (1 : ℝ) / 2 * (1 / t) = 1 / (2 * t) := by ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ht.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, he]
  rfl

/-- The tower property with a weight measurable for the conditioning. -/
theorem so_lintegral_mul_condLExp (hG : G ≤ mΩ) {Q X : Ω → ℝ≥0∞} (hQ : Measurable[G] Q)
    (hX : AEMeasurable X μ) :
    ∫⁻ ω, Q ω * μ⁻[X | G] ω ∂μ = ∫⁻ ω, Q ω * X ω ∂μ := by
  rw [← lintegral_congr_ae (AnomalousScaling.Weighted.wtCondLExp_mul_of_measurable hG hQ hX),
    lintegral_condLExp hG]

end Conditional

variable {d : ℕ}

/-- A function of the shells of the scales of `S` which is a.e. measurable is a.e. equal to a
variable measurable for these shells. -/
theorem so_exists_measurable_shellsSigma (M : ABKModel d) (S : Set ℤ)
    {F : (ℤ → ShellField d) → ℝ} (hF : AEMeasurable F M.P.toMeasure)
    (hdep : ∀ ω η, (∀ k ∈ S, ω k = η k) → F ω = F η) :
    ∃ G : (ℤ → ShellField d) → ℝ, Measurable[shellsSigma d S] G ∧
      F =ᵐ[M.P.toMeasure] G := by
  classical
  set μ : Measure (ℤ → ShellField d) := M.P.toMeasure with hμ
  set Φ : (ℤ → ShellField d) × (ℤ → ShellField d) → ℤ → ShellField d :=
    fun q k ↦ if k ∈ S then q.1 k else q.2 k with hΦdef
  have hΦ : Measurable Φ := Measurable.of_eval fun k ↦ by
    by_cases h : k ∈ S
    · simp only [hΦdef, ite_eq_left h]
      exact (measurable_pi_apply k).comp measurable_fst
    · simp only [hΦdef, ite_eq_right h]
      exact (measurable_pi_apply k).comp measurable_snd
  have : ∀ k : ℤ, IsProbabilityMeasure (μ.map fun ω ↦ ω k) := fun _ ↦ inferInstance
  have hprod : μ = Measure.infinitePi fun k : ℤ ↦ μ.map fun ω ↦ ω k := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := μ)
      (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) fun k ↦ measurable_pi_apply k).1
      M.shellPrefix.independent
    exact Measure.map_id.symm.trans h
  have hbox : ∀ (s : Finset ℤ) (t : ℤ → Set (ShellField d)), (∀ k, MeasurableSet (t k)) →
      μ (Set.pi s t) = ∏ k ∈ s, (μ.map fun ω ↦ ω k) (t k) := fun s t ht ↦ by
    conv_lhs => rw [hprod]
    exact Measure.infinitePi_pi _ fun k _ ↦ ht k
  have hmap : (μ.prod μ).map Φ = μ := by
    refine (Measure.eq_infinitePi (fun k : ℤ ↦ μ.map fun ω ↦ ω k) fun s t ht ↦ ?_).trans
      hprod.symm
    have hpre : Φ ⁻¹' Set.pi s t =
        Set.pi (s.filter (· ∈ S)) t ×ˢ Set.pi (s.filter (· ∉ S)) t := by
      ext q
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe,
        Finset.mem_filter, hΦdef, and_imp]
      constructor
      · intro h
        exact ⟨fun k hk hS ↦ by simpa only [ite_eq_left hS] using h k hk,
          fun k hk hS ↦ by simpa only [ite_eq_right hS] using h k hk⟩
      · intro h k hk
        by_cases hS : k ∈ S
        · simpa only [ite_eq_left hS] using h.1 k hk hS
        · simpa only [ite_eq_right hS] using h.2 k hk hS
    rw [Measure.map_apply hΦ (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k), hpre,
      Measure.prod_prod, hbox _ t ht, hbox _ t ht, Finset.prod_filter_mul_prod_filter_not]
  have hmp : MeasurePreserving Φ (μ.prod μ) μ := ⟨hΦ, hmap⟩
  have hae : ∀ᵐ q ∂μ.prod μ, hF.mk F (Φ q) = hF.mk F q.1 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hF.ae_eq_mk,
      Measure.quasiMeasurePreserving_fst.ae hF.ae_eq_mk] with q h1 h2
    rw [← h1, ← h2]
    exact hdep _ _ fun k hk ↦ by simp only [hΦdef, ite_eq_left hk]
  obtain ⟨η, hη⟩ := (Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae)).exists
  refine ⟨fun ω ↦ hF.mk F (Φ (ω, η)), ?_, hF.ae_eq_mk.trans (hη.mono fun ω h ↦ h.symm)⟩
  refine hF.measurable_mk.comp ?_
  refine @Measurable.of_eval _ _ _ (shellsSigma d S) _ _ fun k ↦ ?_
  by_cases h : k ∈ S
  · simp only [hΦdef, ite_eq_left h]
    exact Measurable.of_comap_le (comap_le_shellsSigma h)
  · simp only [hΦdef, ite_eq_right h]
    exact measurable_const

end AnomalousScaling.SecondOrder
