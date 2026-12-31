module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Lower.Bad.Counting
import QuenchedIntermittency.Lower.Bad.PathCopies
import ScalarMultifractal.ExceptionalLeaves.Tests
import ScalarMultifractal.One.Blocks.Sums

/-! # The number of cells without the bottom condition (Lemma 5.6, (iv))

Source: `sections/05-dimension.tex:250-262`. Along the ancestors of a leaf at scales with step
`Δ ≥ M` the samples are replaced by independent copies which coincide with the original one on the
window outside a small cube (*Quenched intermittency*, Section 7.2). The tests of the copies are independent
and each fails with probability at most `p`, so that at least `r` of `T` bottom conditions fail with
probability at most `2^T p^r`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Moments
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

open Classical in
/-- **Independent tests.** If the first components of `(ω, η_1, …, η_T)` have the law `P`, the copies
`η_t` are independent with law `P`, and a.s. `ω ∈ G_t` unless `η_t ∈ E_t`, `P(E_t) ≤ p`, then at least
`r` of the events `G_t` fail with probability at most `2^T p^r`. -/
private theorem failures_le_of_tests {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    {μ : Measure (Ω × (Fin T → Ω))} (hfst : μ.map Prod.fst = P)
    (hind : iIndepFun (fun t q ↦ q.2 t) μ) (hsnd : ∀ t, μ.map (fun q ↦ q.2 t) = P)
    {E G : Fin T → Set Ω} {p : ℝ≥0∞} (hE : ∀ t, P (E t) ≤ p) (hGm : ∀ t, MeasurableSet (G t))
    (hG : ∀ᵐ q ∂μ, ∀ t, q.2 t ∉ E t → q.1 ∈ G t) (r : ℕ) :
    P {ω | r ≤ (Finset.univ.filter fun t ↦ ω ∉ G t).card} ≤ 2 ^ T * p ^ r := by
  have hm (t : Fin T) : Measurable (fun q : Ω × (Fin T → Ω) ↦ q.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hTm (t : Fin T) : MeasurableSet (toMeasurable P (E t)) := measurableSet_toMeasurable _ _
  have hFm (t : Fin T) := (hTm t).preimage (hm t)
  have hcard : Measurable fun ω ↦ (Finset.univ.filter fun t ↦ ω ∉ G t).card :=
    One.measurable_card_filter Finset.univ (E := fun t ↦ (G t)ᶜ) fun t _ ↦ (hGm t).compl
  have h := qilowB_failure_count hFm ((iIndepSet_iff_meas_biInter hFm).2 fun S ↦
    hind.measure_inter_preimage_eq_mul S fun t _ ↦ hTm t) (q := p) (fun t ↦ by
      rw [← Measure.map_apply (hm t) (hTm t), hsnd t, measure_toMeasurable]
      exact hE t) r
  rw [Fintype.card_fin] at h
  rw [← hfst, Measure.map_apply measurable_fst (measurableSet_le measurable_const hcard)]
  refine (measure_mono_ae ?_).trans h
  filter_upwards [hG] with q hq hr
  exact le_trans hr (Finset.card_le_card (Finset.monotone_filter_right _ fun t _ ht ↦
    by_contra fun h ↦ ht (hq t fun h' ↦ h (subset_toMeasurable _ _ h'))))

open Classical in
/-- **The number of cells without the bottom condition.** Let `l_t = L + tΔ`, `1 ≤ t ≤ T`, `Δ ≥ M`.
If for every cell the block average exceeds `C_loc e^{-ϖ}` with probability at most `p/4` (Lemma 5.5)
and the depth `M` is large, then at least `r` of the ancestors of scale `l_t` of a cell of scale `L`
do not satisfy the bottom condition with probability at most `2^T p^r`. -/
theorem exists_bottomCount_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar p : ℝ} (hcstar : 0 < cstar)
    (hp : 0 < p) : ∃ (γ₀ Creg C₄ : ℝ) (J : ℕ), 0 < γ₀ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ (Λ : ℝ)
      (Mdep Δ : ℕ), Mdep ≤ Δ → J + 10 ≤ Mdep →
      Creg * Real.exp (2 * Creg) * Real.exp (-(2 * ((Mdep : ℝ) - J - 4))) ≤ p / 4 →
      (2 * d * C₄ * 3 ^ (2 * d)) ^ q * (3 : ℝ) ^ (-(7 / 4 * q * Mdep)) ≤
        2 * d * Real.exp (-decayExponent d Λ q) →
      ∀ (L : ℤ) (z : Fin d → ℤ) (T : ℕ) (l : Fin T → ℤ), (∀ t, l t = L + (t + 1 : ℕ) * Δ) →
      (∀ t v, M.P.toMeasure {ω | 2 * d * Real.exp (-decayExponent d Λ q) <
        cellAvg (cellIndex d (l t - Mdep) (l t)) fun y ↦ Matrix.trace (windowEnergyTensor M
          (latticePt (l t) v) (l t + 2)
          (cube (latticePt (l t) v + latticePt (l t - Mdep) y) (l t - Mdep)) ω) ^ q} ≤
        ENNReal.ofReal (p / 4)) →
      ∀ r : ℕ, M.P.toMeasure {ω | r ≤ (Finset.univ.filter fun t ↦
        ¬ HasSmallBottom M q Λ Mdep (l t) (cellOf (l t) (latticePt L z)) ω).card} ≤
        2 ^ T * ENNReal.ofReal p ^ r := by
  obtain ⟨Creg, γa, C, hCreg, hγa, hC, HE⟩ := exists_replacement_energy d hd hcstar
  obtain ⟨C₃, γb, hC₃, hγb, HZ⟩ := exists_annulus_errors d hd hcstar (show 0 < p / 12 by positivity)
  obtain ⟨jd, hjd⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt d)) (by norm_num : (1 : ℝ) < 3)
  have hj : 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 := by
    rw [zpow_natCast]
    linarith only [hjd]
  have hj' : 1 + Real.sqrt d ≤ (3 : ℝ) ^ ((jd + 2 : ℕ) : ℤ) / 2 := by
    rw [zpow_natCast, pow_add]
    linarith only [hjd, Real.sqrt_nonneg d]
  refine ⟨min γa γb, Creg, C * C₃ ^ 6 * (3 : ℝ) ^ (7 / 4 * ((jd + 4 : ℕ) : ℝ)), jd + 12,
    lt_min hγa hγb, ?_⟩
  intro γ M hM hR hγ q hq Λ Mdep Δ hΔ hJ hdepth harith L z T l hl hblock r
  obtain rfl : l = fun t : Fin T ↦ lowScale L 0 Δ (t.val + 1) := funext fun t ↦ by
    rw [hl, lowScale, sub_zero]
  obtain ⟨μ, hμ, hfst, hind, hsnd, hag⟩ :=
    qilowB_path_cutoff_resampling (T := T) M hM.2.2 L Δ jd z hj (by omega)
  let l (t : Fin T) := lowScale L 0 Δ (t.val + 1)
  let a (t : Fin T) := lowScale L 0 Δ t.val
  let i (t : Fin T) := a t + 2 + (jd : ℤ)
  let x (t : Fin T) := latticePt (l t) (cellOf (l t) (latticePt L z))
  let y (t : Fin T) :=
    latticePt (a t + 2) (cellOf (a t + 2) (latticePt (a t) (cellOf (a t) (latticePt L z))))
  have hla (t : Fin T) : l t = a t + Δ := by simp [l, a, lowScale, add_mul, add_assoc]
  have hi (t : Fin T) : l t + 2 - i t - 4 = ((Δ - (jd + 4) : ℕ) : ℤ) := by
    rw [hla]; dsimp only [i]; omega
  choose X hXm hXt hXe using fun t ↦ HE γ (hγ.trans (min_le_left _ _)) M hM (x t) (l t + 2)
  have hZ (t : Fin T) := HZ γ M hM hR (hγ.trans (min_le_right _ _)) (l t + 2)
  let Zann (t : Fin T) (j : ℤ) := qiresampleZ M (j - 2) (l t + 2)
    (fun k : Fin (exjN d + 1) ↦ exreplCentre (y t) j (exjIdx k))
  let E₀ (t : Fin T) := {ω | 2 * d * Real.exp (-decayExponent d Λ q) <
        cellAvg (cellIndex d (l t - Mdep) (l t)) fun y ↦ Matrix.trace (windowEnergyTensor M
          (x t) (l t + 2) (cube (x t + latticePt (l t - Mdep) y) (l t - Mdep)) ω) ^ q}
  let E (t : Fin T) := (E₀ t ∪ {ω | Δ - (jd + 4) + 1 ≤ X t ω}) ∪
    ({ω | C₃ < qiresampleZ M (l t + 2) (l t + 2) (N := 0) (fun _ ↦ x t) ω} ∪
      ({ω | C₃ < Zann t (i t) ω} ∪ {ω | C₃ < Zann t (i t + 2) ω}))
  have hil (t : Fin T) : i t + 2 ≤ l t + 2 + 2 := by have := hi t; omega
  have hE (t : Fin T) : M.P.toMeasure (E t) ≤ ENNReal.ofReal p := by
    have h1 : M.P.toMeasure {ω | Δ - (jd + 4) + 1 ≤ X t ω} ≤ ENNReal.ofReal (p / 4) := by
      refine (hXt t _).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hdepth))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg (by linarith only [hCreg]) (Real.exp_pos _).le)
      have h : ((Mdep : ℝ)) ≤ ((Δ - (jd + 4) + 1 : ℕ) : ℝ) + (jd + 4) := by
        exact_mod_cast (by omega : Mdep ≤ Δ - (jd + 4) + 1 + (jd + 4))
      push_cast at h ⊢
      linarith only [h]
    have h2 := (measure_union_le _ _).trans (add_le_add ((hZ t).1 (x t))
      ((measure_union_le _ _).trans (add_le_add ((hZ t).2 (y t) (i t) (by have := hil t; omega))
        ((hZ t).2 (y t) (i t + 2) (hil t)))))
    refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (hblock t _) h1)) h2)).trans ?_
    have h4 : 0 ≤ p / 4 := by positivity
    have h12 : 0 ≤ p / 12 := by positivity
    rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add h12 h12,
      ← ENNReal.ofReal_add h12 (add_nonneg h12 h12), ← ENNReal.ofReal_add (add_nonneg h4 h4)
        (add_nonneg h12 (add_nonneg h12 h12))]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hp])
  refine failures_le_of_tests hfst hind hsnd hE
    (fun t ↦ measurableSet_hasSmallBottom M q Λ Mdep (l t) _) ?_ r
  have H : ∀ᵐ q ∂μ, ∀ t, _ := ae_all_iff.2 fun t ↦ by
    have hq := ((measurable_pi_apply t).comp measurable_snd).quasiMeasurePreserving μ
    change Measure.QuasiMeasurePreserving (fun q ↦ q.2 t) μ (μ.map (fun q ↦ q.2 t)) at hq
    rw [hsnd t] at hq
    exact hq.ae (hXe t)
  filter_upwards [hag, H] with ω hω hη t ht
  simp only [E, E₀, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at ht
  obtain ⟨⟨hb, hX⟩, hw, hz, hz'⟩ := ht
  obtain ⟨-, hy, -, -, -⟩ := qilowB_replacement_geometry (latticePt L z) (a t) (l t) jd hj
    (by rw [hla]; omega)
  obtain ⟨-, -, hsub, -, -⟩ := qilowB_replacement_geometry (latticePt L z) (a t) (l t) (jd + 2) hj'
    (by rw [hla]; push_cast; omega)
  have hsub' : cube (y t) (i t + 4) ⊆ cube (x t) (l t + 2) := by
    refine subset_closure.trans ((congrArg (fun k ↦ closure (cube (y t) k)) ?_).trans_subset hsub)
    simp only [i]
    push_cast
    ring
  have hann (j : ℤ) (hij : i t ≤ j) (hj : j ≤ i t + 2) : Zann t j ω.1 = Zann t j (ω.2 t) :=
    qiresampleZ_annulus_eq M (hj.trans (hil t)) (hω t)
      ((TwoLevel.chainA_cube_subset _ (by omega)).trans (hsub'.trans subset_closure))
      (TwoLevel.chainA_cube_subset _ hij)
  refine hasSmallBottom_of_replacement M hq (by positivity) hΔ (J := jd + 4)
    (cube_isDomain (y t) (i t + 2)).1.measurableSet
    ((TwoLevel.chainA_cube_subset _ (by omega)).trans hsub') harith hb fun ξ hξ ↦ ?_
  have h := hη t ω.1 (y t) (i t) C₃ (by rwa [show l t + 2 - 1 = l t + 1 by ring]) hsub'
    (by rw [hi]; exact_mod_cast Nat.lt_succ_iff.1 hX)
    ((hω t _ le_rfl).mono (Set.sdiff_subset_sdiff_left subset_closure)) hw
    ((hann _ le_rfl (by omega)).trans_le hz) ((hann _ (by omega) le_rfl).trans_le hz') ξ hξ
  rw [hi t, Int.cast_natCast, Nat.cast_sub (by omega)] at h
  exact h

end ScalarMultifractal.ExceptionalLeaves
