module

public import AnomalousScaling.Weighted.BaseEvent.Events
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.Prelim.HomogDet.Besov
import Algsuperdiff.Frozen.Section4.ProportionGoodScales
import Algsuperdiff.Section4.Provider.GoodEvents.Translate

/-!
# The local minimal scale and its tail

AZ `sections/08-weighted.tex:351-360` (proof of Lemma `l.wt.base`, Steps 1–2): the least integer
`Z^loc ≥ 1` below which, at every centre of `3^{i₀-1}ℤ^d ∩ □_l` and every `i₀ ≤ l - Z^loc`, the
proportion of the scales `i ∈ [i₀,l]` at which `𝒢^loc(i,z)` fails is at most `δ`; its tail follows
from ABK26 Proposition 4.3 and a union bound.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- `Z` is admissible in the definition of `Z^loc` (`08:351-352`). -/
@[expose] def BaseScalesGood (M : ABKModel d) (l : ℤ) (δ : ℝ) (η : Cutoff.CutoffSample d)
    (Z : ℕ) : Prop :=
  1 ≤ Z ∧ ∀ i₀ : ℤ, i₀ ≤ l - Z → ∀ v ∈ latticeCubeSet d (i₀ - 1) l,
    ∑ i ∈ Finset.Icc i₀ l, (baseLocalGood M l δ i (triadicLatticePoint (i₀ - 1) v))ᶜ.indicator
      (fun _ ↦ (1 : ℝ)) η ≤ δ * ((l : ℝ) - i₀ + 1)

/-- `Z^loc`, the least admissible `Z`. It is `0` if there is none, which is a null event
(`baseMinScale_tail`). -/
@[expose] noncomputable def baseMinScale (M : ABKModel d) (l : ℤ) (δ : ℝ)
    (η : Cutoff.CutoffSample d) : ℕ :=
  sInf {Z | BaseScalesGood M l δ η Z}

/-- `Z^loc` is measurable for every σ-algebra containing the events `𝒢^loc(i,z)`, `i ≤ l`,
`z ∈ □_l`. -/
theorem measurable_baseMinScale (M : ABKModel d) (l : ℤ) (δ : ℝ)
    (m : MeasurableSpace (Cutoff.CutoffSample d))
    (hm : ∀ i ≤ l, ∀ z ∈ openCubeSet (originCube d l), MeasurableSet[m] (baseLocalGood M l δ i z)) :
    Measurable[m] (baseMinScale M l δ) := by
  have hZ (Z : ℕ) : MeasurableSet[m] {η | BaseScalesGood M l δ η Z} := by
    have e : {η | BaseScalesGood M l δ η Z} = {_η : Cutoff.CutoffSample d | 1 ≤ Z} ∩
        ⋂ i₀ : ℤ, ⋂ (_ : i₀ ≤ l - Z), ⋂ v : Fin d → ℤ, ⋂ (_ : v ∈ latticeCubeSet d (i₀ - 1) l),
          {η | ∑ i ∈ Finset.Icc i₀ l,
            (baseLocalGood M l δ i (triadicLatticePoint (i₀ - 1) v))ᶜ.indicator
              (fun _ ↦ (1 : ℝ)) η ≤ δ * ((l : ℝ) - i₀ + 1)} := by
      ext η
      simp only [BaseScalesGood, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine (MeasurableSet.const _).inter (.iInter fun i₀ ↦ .iInter fun _ ↦ .iInter fun v ↦
      .iInter fun hv ↦ ?_)
    exact measurableSet_le (Finset.measurable_fun_sum _ fun i hi ↦
      measurable_const.indicator (hm i (Finset.mem_Icc.1 hi).2 _ hv).compl) measurable_const
  refine measurable_of_Iic fun n ↦ ?_
  have e : baseMinScale M l δ ⁻¹' Set.Iic n =
      (⋂ Z, {η | BaseScalesGood M l δ η Z}ᶜ) ∪ ⋃ Z ≤ n, {η | BaseScalesGood M l δ η Z} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    unfold baseMinScale
    by_cases h : {Z | BaseScalesGood M l δ η Z}.Nonempty
    · refine ⟨fun hn ↦ .inr ⟨_, hn, Nat.sInf_mem h⟩, ?_⟩
      rintro (h' | ⟨Z, hZn, hZ'⟩)
      · exact absurd h.some_mem (h' _)
      · exact (Nat.sInf_le (s := {Z | BaseScalesGood M l δ η Z}) hZ').trans hZn
    · rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Nat.sInf_empty]
      exact iff_of_true (zero_le) (.inl fun Z hZ ↦ Set.eq_empty_iff_forall_notMem.1 h Z hZ)
  rw [e]
  exact (MeasurableSet.iInter fun Z ↦ (hZ Z).compl).union
    (MeasurableSet.biUnion (Set.to_countable _) fun Z _ ↦ hZ Z)

private theorem baseTranslate_zero (η : Cutoff.CutoffSample d) :
    Cutoff.translateCutoffSample 0 η = η := by
  refine Subtype.ext (funext fun k ↦ ?_)
  exact Algsuperdiff.Frozen.Assumptions.ShellField.translate_zero (η.1 k)

/-- One centre and one `i₀`: ABK26 (4.5) with `(s,ε,θ) = (1/32, δ/2, δ)`, translated by `z`. -/
private theorem baseBadProportion (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (csep : ℝ)
    (h0 : 0 < csep) (h1 : csep ≤ 1) :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → ∀ h : ℕ, 2 ≤ h →
      M.gamma * (h : ℝ) ^ 3 ≤ c → ∀ (l i₀ : ℤ), i₀ ≤ l → ∀ z : Vec d,
      (Cutoff.cutoffSampleLaw M).toMeasure
          {η | csep / h * ((l : ℝ) - i₀ + 1) < ∑ i ∈ Finset.Icc i₀ l,
            (baseLocalGood M l (csep / h) i z)ᶜ.indicator (fun _ ↦ (1 : ℝ)) η} ≤
        ENNReal.ofReal (6 * Real.exp (-(c₁ * ((l : ℝ) - i₀ + 1) / (M.gamma * (h : ℝ) ^ 3)))) := by
  obtain ⟨C, hC, hP⟩ := Algsuperdiff.Frozen.Section4.proportion_of_good_scales d
  set s : ℝ := 1 / 32 with hs
  have hs0 : 0 < s := by norm_num [hs]
  refine ⟨min (1 / 256) (min (C⁻¹ * cstar ^ 10) (min (C⁻¹ * (cstar ^ 2 * s ^ 5 * csep ^ 2 / 4))
      (cstar ^ 2 * s ^ 6 * csep ^ 3 / (4 * C)))),
    cstar ^ 2 * s ^ 7 * csep ^ 3 / (4 * C), by positivity, by positivity, ?_⟩
  intro M hM h hh hX l i₀ hi z
  have hγ := M.shellPrefix.gamma_pos
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith only [hh2]
  have hh1 : (1 : ℝ) ≤ h := by linarith only [hh2]
  simp only [le_min_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  have hγX : M.gamma ≤ M.gamma * (h : ℝ) ^ 3 := le_mul_of_one_le_right hγ.le (one_le_pow₀ hh1)
  have hγ2 : M.gamma * (h : ℝ) ^ 2 ≤ M.gamma * (h : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by norm_num)) hγ.le
  set δ : ℝ := csep / h with hδ
  have hδ0 : 0 < δ := div_pos h0 hh0
  have hδh : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ hh0]
    linarith only [h1, hh2]
  have hγ3 : M.gamma ≤ C⁻¹ * min (cstar ^ 10) (cstar ^ 2 * s ^ 5 * (δ / 2) ^ 2) := by
    rw [mul_min_of_nonneg _ _ (inv_nonneg.2 hC.le)]
    refine le_min (hγX.trans hX2) ?_
    have e : C⁻¹ * (cstar ^ 2 * s ^ 5 * (δ / 2) ^ 2) =
        C⁻¹ * (cstar ^ 2 * s ^ 5 * csep ^ 2 / 4) / (h : ℝ) ^ 2 := by
      rw [hδ]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    exact hγ2.trans hX3
  have hθ : C * cstar⁻¹ ^ 2 * s⁻¹ ^ 6 * (δ / 2)⁻¹ ^ 2 * M.gamma ≤ δ := by
    have e : C * cstar⁻¹ ^ 2 * s⁻¹ ^ 6 * (δ / 2)⁻¹ ^ 2 * M.gamma =
        δ * (M.gamma * (h : ℝ) ^ 3 / (cstar ^ 2 * s ^ 6 * csep ^ 3 / (4 * C))) := by
      rw [hδ]
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_right hδ0.le ((div_le_one (by positivity)).2 hX4)
  set Mw := (l - i₀).toNat with hMw
  have hMwZ : (Mw : ℤ) = l - i₀ := by lia
  have hq : (Mw : ℝ) + 1 = (l : ℝ) - i₀ + 1 := by
    have : ((Mw : ℤ) : ℝ) = ((l - i₀ : ℤ) : ℝ) := congrArg _ hMwZ
    push_cast at this
    linarith only [this]
  have hq0 : (0 : ℝ) < (Mw : ℝ) + 1 := by positivity
  have hp := hP M s (δ / 2) δ ⟨hs0, by norm_num [hs]⟩ ⟨half_pos hδ0, by linarith only [hδh, hδ0]⟩
    ⟨hδ0, hδh⟩ (hM ▸ hγ3) (by rw [hs]; linarith only [hγX, hX1]) (hM ▸ hθ) i₀ Mw hs0
  rw [hM] at hp
  have hexp : -(cstar ^ 2 * s ^ 7 * (δ / 2) ^ 2 * δ * ((Mw : ℝ) + 1)) / (C * M.gamma) =
      -(cstar ^ 2 * s ^ 7 * csep ^ 3 / (4 * C) * ((l : ℝ) - i₀ + 1) / (M.gamma * (h : ℝ) ^ 3)) := by
    rw [hq, hδ]
    field_simp
    ring
  rw [hexp] at hp
  refine le_trans (measure_mono fun η hη ↦ ?_) ((Measure.le_map_apply
    (Cutoff.measurable_translateCutoffSample z).aemeasurable _).trans
    ((Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample
      M z).map_eq ▸ hp))
  rw [Set.mem_preimage, Set.mem_ofPred_eq, one_div, inv_mul_le_iff₀ hq0]
  have hsum : ∑ i ∈ Finset.Icc i₀ l,
      (baseLocalGood M l δ i z)ᶜ.indicator (fun _ ↦ (1 : ℝ)) η =
      ∑ k ∈ Finset.range (Mw + 1),
        (baseLocalGood M l δ (i₀ + k) z)ᶜ.indicator (fun _ ↦ (1 : ℝ)) η := by
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ i₀ + (k : ℤ)) (fun k hk ↦ ?_)
      (fun (a : ℕ) _ (b : ℕ) _ (hab : i₀ + (a : ℤ) = i₀ + (b : ℤ)) ↦ by lia)
      (fun i hi' ↦ ?_) fun _ _ ↦ rfl).symm
    · rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.2 ⟨by lia, by lia⟩
    · rw [Finset.mem_Icc] at hi'
      exact ⟨(i - i₀).toNat, Finset.mem_range.2 (by lia), by lia⟩
  have hle : ∑ k ∈ Finset.range (Mw + 1),
      (Algsuperdiff.Frozen.Section4.goodEventAt M (cgEllipLowerConstant d) (i₀ + (k : ℤ)) 0
        ⟨s, hs0⟩ (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) (Cutoff.translateCutoffSample z η) ≤
      ∑ k ∈ Finset.range (Mw + 1),
        (1 - (baseLocalGood M l δ (i₀ + k) z)ᶜ.indicator (fun _ ↦ (1 : ℝ)) η) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hg : η ∈ baseLocalGood M l δ (i₀ + k) z
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hg), sub_zero]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    · rw [Set.indicator_of_mem (Set.mem_compl hg), sub_self, Set.indicator_of_notMem]
      intro hc
      refine hg (goodEventAt_subset_baseLocalGood M l (i₀ + k) z hδ0.le ?_)
      unfold Algsuperdiff.Frozen.Section4.goodEventAt at hc
      rwa [Set.mem_preimage, baseTranslate_zero] at hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← hsum] at hle
  push_cast at hle
  rw [← hq] at hη
  rw [Set.mem_ofPred_eq] at hη
  linarith only [hle, hη]

private theorem baseCentres_card {k l : ℤ} (hk : k ≤ l) :
    (latticeCubeSet d k l).Finite ∧ (latticeCubeSet d k l).ncard = (3 ^ d) ^ (l - k).toNat := by
  have e : latticeCubeSet d k l = cellIndex d k l := rfl
  refine ⟨e ▸ finite_cellIndex_of_le hk, ?_⟩
  rw [e, ncard_cellIndex_eq hk, descendantsAtScale_eq_descendantsAtDepth _ (by exact hk),
    descendantsAtDepth_card]
  rfl

/-- **Step 2 of `l.wt.base`** (`08:356-360`), with the exponential moment used in Step 5. Here
`δ = c_sep h^{-1}`. Almost surely `Z^loc` is admissible; `P[Z^loc > r] ≤ C exp(-cr/(γh^3))`; and
`E exp(a Z^loc) ≤ C e^a` for `a ≤ c/(γh^3)`. -/
theorem baseMinScale_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (csep : ℝ)
    (h0 : 0 < csep) (h1 : csep ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → ∀ h : ℕ, 2 ≤ h →
      M.gamma * (h : ℝ) ^ 3 ≤ c → ∀ l : ℤ,
      (∀ᵐ η ∂(Cutoff.cutoffSampleLaw M).toMeasure,
        BaseScalesGood M l (csep / h) η (baseMinScale M l (csep / h) η)) ∧
      (∀ r : ℕ, 1 ≤ r → (Cutoff.cutoffSampleLaw M).toMeasure
          {η | r < baseMinScale M l (csep / h) η} ≤
        ENNReal.ofReal (C * Real.exp (-(c * r / (M.gamma * (h : ℝ) ^ 3))))) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ c / (M.gamma * (h : ℝ) ^ 3) →
        ∫⁻ η, ENNReal.ofReal (Real.exp (a * baseMinScale M l (csep / h) η))
            ∂(Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal (C * Real.exp a) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hbad⟩ := baseBadProportion d cstar hcstar csep h0 h1
  set L : ℝ := Real.log (2 * 3 ^ d) with hL
  have hL0 : 0 < L := Real.log_pos (by
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith only [this])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := min c₀ (min (c₁ / (2 * L)) (min (c₁ / (4 * Real.log 2)) (c₁ / 4))) with hc
  refine ⟨c, 13, by positivity, by norm_num, fun M hM h hh hX l ↦ ?_⟩
  set X := M.gamma * (h : ℝ) ^ 3 with hXdef
  have hX0 : 0 < X := mul_pos M.shellPrefix.gamma_pos (pow_pos (Nat.cast_pos.2 (by lia)) 3)
  have hXc := hX
  simp only [hc, le_min_iff] at hXc
  obtain ⟨hX1, hX2, hX3, -⟩ := hXc
  have hcc : c ≤ c₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set μ := (Cutoff.cutoffSampleLaw M).toMeasure
  set δ : ℝ := csep / h with hδ
  -- the two geometric ratios
  set ρ := Real.exp (-(c₁ / (2 * X))) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have h3ρ : (3 : ℝ) ^ d * ρ ≤ 1 / 2 := by
    have hLX : L ≤ c₁ / (2 * X) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hX2
      linarith only [hX2]
    have : ρ ≤ (2 * 3 ^ d : ℝ)⁻¹ := by
      rw [hρ, ← Real.exp_log (show (0 : ℝ) < 2 * 3 ^ d by positivity), ← Real.exp_neg, ← hL]
      exact Real.exp_le_exp.2 (neg_le_neg hLX)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
  -- the union bound
  have hunion (r : ℕ) (hr : 1 ≤ r) :
      μ {η | ¬ BaseScalesGood M l δ η r} ≤ ENNReal.ofReal (12 * ρ ^ r) := by
    set q : ℕ → ℕ := fun n ↦ r + 1 + n with hq
    set B : ℕ → (Fin d → ℤ) → Set (Cutoff.CutoffSample d) := fun n v ↦
      {η | δ * ((l : ℝ) - (l - r - n : ℤ) + 1) < ∑ i ∈ Finset.Icc (l - r - n : ℤ) l,
        (baseLocalGood M l δ i (triadicLatticePoint (l - r - n - 1) v))ᶜ.indicator
          (fun _ ↦ (1 : ℝ)) η}
    have hsub : {η | ¬ BaseScalesGood M l δ η r} ⊆
        ⋃ n : ℕ, ⋃ v ∈ latticeCubeSet d (l - r - n - 1) l, B n v := by
      intro η hη
      simp only [BaseScalesGood, hr, true_and, Set.mem_ofPred_eq, not_forall, not_le] at hη
      obtain ⟨i₀, hi₀, v, hv, hlt⟩ := hη
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i₀ = l - r - n := ⟨(l - r - i₀).toNat, by lia⟩
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨v, hv, hlt⟩⟩
    have hn (n : ℕ) : μ (⋃ v ∈ latticeCubeSet d (l - r - n - 1) l, B n v) ≤
        ENNReal.ofReal (6 * ρ ^ r * (1 / 2) ^ n) := by
      obtain ⟨hfin, hcard⟩ := baseCentres_card (d := d) (k := l - r - n - 1) (l := l) (by lia)
      have hN : (l - (l - r - n - 1)).toNat = q n + 0 := by lia
      have hlen : (l : ℝ) - (l - r - n : ℤ) + 1 = (q n : ℝ) := by
        simp only [hq]
        push_cast
        ring
      have hone (v : Fin d → ℤ) : μ (B n v) ≤ ENNReal.ofReal (6 * ρ ^ q n * ρ ^ q n) := by
        refine (hbad M hM h hh hX1 l (l - r - n) (by lia) _).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hlen, mul_assoc, ← pow_add, hρ, ← Real.exp_nat_mul, ← hXdef]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_eq ?_)) (by norm_num)
        push_cast
        field_simp
        ring
      rw [← hfin.coe_toFinset, Finset.set_biUnion_coe]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun v _ ↦ hone v).trans ?_)
      rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin, hcard, hN, add_zero,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (((3 ^ d) ^ q n : ℕ) : ℝ) * (6 * ρ ^ q n * ρ ^ q n) =
          6 * ((3 : ℝ) ^ d * ρ) ^ q n * ρ ^ q n := by
        rw [mul_pow]
        push_cast
        ring
      have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      rw [e]
      have ha : ((3 : ℝ) ^ d * ρ) ^ q n ≤ (1 / 2) ^ n :=
        (pow_le_pow_left₀ (by positivity) h3ρ _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia))
      have hb : ρ ^ q n ≤ ρ ^ r := pow_le_pow_of_le_one hρ0.le hρ1 (by lia)
      calc 6 * ((3 : ℝ) ^ d * ρ) ^ q n * ρ ^ q n ≤ 6 * (1 / 2) ^ n * ρ ^ r :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (by positivity)
              (by positivity)
        _ = 6 * ρ ^ r * (1 / 2) ^ n := by ring
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum hn).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    ring_nf
  have htail (r : ℕ) (hr : 1 ≤ r) :
      μ {η | r < baseMinScale M l δ η} ≤ ENNReal.ofReal (12 * ρ ^ r) :=
    (measure_mono fun η (hη : r < baseMinScale M l δ η) (hg : BaseScalesGood M l δ η r) ↦
      (Nat.sInf_le (s := {Z | BaseScalesGood M l δ η Z}) hg).not_gt hη).trans (hunion r hr)
  have hrexp (r : ℕ) : ρ ^ r ≤ Real.exp (-(c * r / X)) := by
    rw [hρ, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : (r : ℝ) * -(c₁ / (2 * X)) = -(c₁ / 2 * r / X) := by ring
    rw [e]
    refine neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _)) hX0.le)
    linarith only [hcc, hc₁]
  refine ⟨?_, fun r hr ↦ (htail r hr).trans (ENNReal.ofReal_le_ofReal ?_), fun a ha haX ↦ ?_⟩
  · -- almost surely some `Z` is admissible
    have hnull : μ {η | ¬ ∃ Z, BaseScalesGood M l δ η Z} = 0 := by
      have hlim : Filter.Tendsto (fun r : ℕ ↦ ENNReal.ofReal (12 * ρ ^ r)) Filter.atTop
          (nhds 0) := by
        have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
        simpa using ENNReal.tendsto_ofReal
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul 12)
      refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
      filter_upwards [Filter.eventually_ge_atTop 1] with r hr
      exact (measure_mono fun η (hη : ¬ ∃ Z, BaseScalesGood M l δ η Z) hg ↦ hη ⟨r, hg⟩).trans
        (hunion r hr)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with η hη
    exact Nat.sInf_mem (not_not.1 hη)
  · exact mul_le_mul (by norm_num) (hrexp r) (by positivity) (by norm_num)
  · -- the exponential moment
    set Z := baseMinScale M l δ with hZ
    have hZm : Measurable Z :=
      measurable_baseMinScale M l δ _ fun i _ z _ ↦ measurableSet_baseLocalGood M l δ i z
    set f : ℕ → Cutoff.CutoffSample d → ℝ≥0∞ := fun n ↦
      {η | n + 1 < Z η}.indicator fun _ ↦ ENNReal.ofReal (Real.exp (a * (n + 2 : ℕ)))
    have hf (n : ℕ) : Measurable (f n) :=
      measurable_const.indicator (measurableSet_lt measurable_const hZm)
    have hpt (η) : ENNReal.ofReal (Real.exp (a * Z η)) ≤
        ENNReal.ofReal (Real.exp a) + ∑' n, f n η := by
      rcases le_or_gt (Z η) 1 with h1' | h1'
      · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
        exact mul_le_of_le_one_right ha (by exact_mod_cast h1')
      · refine le_trans (le_trans (le_of_eq ?_) (ENNReal.le_tsum (Z η - 2))) le_add_self
        have e : Z η - 2 + 2 = Z η := by lia
        simp only [f]
        have hm : η ∈ {x | Z η - 2 + 1 < Z x} := show Z η - 2 + 1 < Z η by lia
        rw [Set.indicator_of_mem hm, e]
    have hterm (n : ℕ) : ∫⁻ η, f n η ∂μ ≤ ENNReal.ofReal (12 * Real.exp a * (1 / 2) ^ (n + 1)) := by
      have hhalf : Real.exp a * ρ ^ 2 ^ 0 ≤ 1 / 2 := by
        have h4 : a ≤ c₁ / (4 * X) := by
          refine haX.trans ?_
          rw [show c₁ / (4 * X) = c₁ / 4 / X by ring]
          exact div_le_div_of_nonneg_right hcc hX0.le
        have h5 : Real.log 2 ≤ c₁ / (4 * X) := by
          rw [le_div_iff₀ (by positivity)]
          rw [le_div_iff₀ (by positivity)] at hX3
          linarith only [hX3]
        rw [pow_zero, pow_one, hρ, ← Real.exp_add, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
        refine Real.exp_le_exp.2 ?_
        have e : c₁ / (2 * X) = c₁ / (4 * X) + c₁ / (4 * X) := by ring
        linarith only [h4, h5, e]
      rw [pow_zero, pow_one] at hhalf
      rw [lintegral_indicator_const (measurableSet_lt measurable_const hZm)]
      refine (mul_le_mul_right (htail (n + 1) (by lia)) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Real.exp (a * (n + 2 : ℕ)) * (12 * ρ ^ (n + 1)) =
          12 * Real.exp a * (Real.exp a * ρ) ^ (n + 1) := by
        rw [mul_comm a, Real.exp_nat_mul, mul_pow, pow_succ (Real.exp a) (n + 1)]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf _) (by positivity)
    have hgeo : ∑' n : ℕ, ENNReal.ofReal (12 * Real.exp a * (1 / 2) ^ (n + 1)) =
        ENNReal.ofReal (12 * Real.exp a) := by
      have e : (fun n : ℕ ↦ 12 * Real.exp a * (1 / 2) ^ (n + 1)) =
          fun n ↦ 6 * Real.exp a * (1 / 2) ^ n := funext fun n ↦ by ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        (e ▸ summable_geometric_two.mul_left _), e, tsum_mul_left, tsum_geometric_two]
      ring_nf
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n ↦ (hf n).aemeasurable]
    refine (add_le_add le_rfl ((ENNReal.tsum_le_tsum hterm).trans_eq hgeo)).trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    ring_nf

end AnomalousScaling.Weighted
