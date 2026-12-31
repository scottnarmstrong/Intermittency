module

public import LagrangianIntermittency.Ext.Floor.BadScales.Local
import AnomalousScaling.Prelim.Defs.Seminorms

/-! # The shifted family of truncated tests

A shift compensates for the lattice spacing of the test centers. ABK26
Appendix B then bounds the probability of a crossing with too few good
tested sites, as in `sections/06-floor.tex:189–193`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section5.Percolation
open Algsuperdiff.Section4.Probability
open AnomalousScaling

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

private theorem floorBad_separated_cubes (x : Vec d) (i : ℤ)
    {q L : ℕ} (hq : 9 * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ q) (hL : q ≤ L)
    {u v : Site d} (hsep : 3 ^ L < siteDist u v) :
    SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (i + ((L - q : ℕ) : ℤ)))
      (closedCubeAt (x + latticePt (i - 2) u) i) (closedCubeAt (x + latticePt (i - 2) v) i) := by
  intro y z hy hz
  obtain ⟨a, -, ha⟩ := Finset.lt_sup_iff.1 hsep
  have ha' : (3 : ℝ) ^ L < |(u a : ℝ) - v a| := by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast ha
  let s : ℝ := (3 : ℝ) ^ (i - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hi : (3 : ℝ) ^ i = 9 * s := by
    dsimp [s]
    rw [← show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hpow : (3 : ℝ) ^ L = (3 : ℝ) ^ q * (3 : ℝ) ^ (L - q) := by
    rw [← pow_add, Nat.add_sub_of_le hL]
  have hge : 1 ≤ (3 : ℝ) ^ (L - q) := one_le_pow₀ (by norm_num)
  have hg : Real.sqrt d * (3 : ℝ) ^ (L - q) + 1 ≤ (3 : ℝ) ^ L / 9 := by
    rw [hpow]
    have := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (3 : ℝ) ^ (L - q))
    linarith
  rw [closedCubeAt_eq_closedBall, Metric.mem_closedBall,
    dist_pi_le_iff (by positivity)] at hy hz
  have hy' : |y a - (x a + s * (u a : ℝ))| ≤ 9 * s / 2 := by
    simpa only [Real.dist_eq, Pi.add_apply, latticePt, Pi.smul_apply, smul_eq_mul, hi,
      one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv] using hy a
  have hz' : |z a - (x a + s * (v a : ℝ))| ≤ 9 * s / 2 := by
    simpa only [Real.dist_eq, Pi.add_apply, latticePt, Pi.smul_apply, smul_eq_mul, hi,
      one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv] using hz a
  have hsplit : s * ((u a : ℝ) - v a) =
      (x a + s * (u a : ℝ) - y a) + (y a - z a) +
        (z a - (x a + s * (v a : ℝ))) := by ring
  have ht := abs_add_le ((x a + s * (u a : ℝ) - y a) + (y a - z a))
    (z a - (x a + s * (v a : ℝ)))
  rw [← hsplit, abs_mul, abs_of_pos hs] at ht
  have hm := abs_add_le (x a + s * (u a : ℝ) - y a) (y a - z a)
  rw [abs_sub_comm (x a + s * (u a : ℝ))] at hm
  have hc := mul_le_mul_of_nonneg_left (le_of_lt (hg.trans_lt (by linarith only [ha'] :
    (3 : ℝ) ^ L / 9 < |(u a : ℝ) - v a| / 9))) (by positivity : 0 ≤ 9 * s)
  have hcoord : |y a - z a| ≤ Book.Ch02.vecNorm (y - z) :=
    (norm_le_pi_norm (y - z) a).trans (norm_le_vecNorm (y - z))
  rw [zpow_add₀ (by norm_num), zpow_natCast, hi]
  linarith only [ht, hm, hy', hz', hc, hcoord]

private theorem floorBad_shift_sepIndep (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ)
    (x : Vec d) (i : ℤ) (r q : ℕ) (hq : 9 * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ q) :
    SepIndep (Cutoff.cutoffSampleLaw M).toMeasure
      (fun l v ↦ if q ≤ l then floorBad_site M Cgood δ₀ b₀ γ i r
        (x + latticePt (i - 2) v) (l - q) else ∅) := by
  intro J _ L blocks hblocks
  let U (a : J) : Set (Vec d) := ⋃ v ∈ blocks a, closedCubeAt (x + latticePt (i - 2) v) i
  have hU (a : J) : MeasurableSet (U a) :=
    MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ by
      rw [closedCubeAt_eq_closedBall]
      exact Metric.isClosed_closedBall.measurableSet
  by_cases hL : q ≤ L
  · have hsep : Pairwise fun a b : J ↦
        SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (i + ((L - q : ℕ) : ℤ))) (U a) (U b) := by
      intro a b hab y z hy hz
      obtain ⟨u, hu, hy⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨v, hv, hz⟩ := Set.mem_iUnion₂.1 hz
      exact floorBad_separated_cubes x i hq hL (hblocks a b hab u hu v hv) hy hz
    apply iIndep_of_iIndep_of_le (iIndep_cutoffSampleLocalSigma_of_varyingLevel M
      (fun _ ↦ i + ((L - q : ℕ) : ℤ)) hU (by simpa only [min_self] using hsep))
    intro a
    refine MeasurableSpace.generateFrom_le ?_
    rintro E ⟨v, hv, l, hl, rfl⟩
    by_cases hq' : q ≤ l
    · simp only [ite_eq_left hq']
      exact floorBad_site_measurableSet_local M Cgood δ₀ b₀ γ i _ r _ (l - q)
        (fun _ ↦ by
          exact add_le_add_right (Int.ofNat_le.2 (Nat.sub_le_sub_right hl q)) i)
        (fun _ h ↦ Set.mem_iUnion₂.2 ⟨v, hv, h⟩)
    · simp only [ite_eq_right hq']
      exact @MeasurableSet.empty _ (Cutoff.cutoffSampleLocalSigma M _ (U a))
  · rw [iIndep_iff]
    intro s f hf
    have he (a : J) (ha : a ∈ s) : f a = ∅ ∨ f a = Set.univ := by
      have hb : MeasurableSet[⊥] (f a) :=
        MeasurableSpace.generateFrom_le (fun E hE ↦ by
          obtain ⟨v, _, l, hl, rfl⟩ := hE
          have hn : ¬ q ≤ l := fun h ↦ hL (h.trans hl)
          simp only [ite_eq_right hn]
          exact @MeasurableSet.empty _ ⊥) _ (hf a ha)
      exact MeasurableSpace.measurableSet_bot_iff.1 hb
    by_cases hempty : ∃ a ∈ s, f a = ∅
    · obtain ⟨a, ha, hea⟩ := hempty
      have hi : (⋂ b ∈ s, f b) = ∅ :=
        Set.eq_empty_of_subset_empty (hea ▸ Set.iInter₂_subset a ha)
      rw [hi, measure_empty]
      exact (Finset.prod_eq_zero ha (hea ▸ measure_empty)).symm
    · have hfull (a : J) (ha : a ∈ s) : f a = Set.univ :=
        (he a ha).resolve_left (fun h ↦ hempty ⟨a, ha, h⟩)
      simp only [Set.iInter₂_congr hfull, Set.iInter_univ, measure_univ]
      exact (Finset.prod_eq_one fun a ha ↦ by rw [hfull a ha, measure_univ]).symm

private theorem floorBad_crossing_in_lightPath {Ω : Type*}
    (B : ℕ → Site d → Set Ω) (r : ℕ) (hr : 4 ≤ r) {ω : Ω}
    {Γ : List (Site d)} (hΓ : IsFloorCrossing r hr Γ)
    (hω : ({v | v ∈ Γ.tail ∧ ω ∈ (badSet B v)ᶜ}.ncard : ℝ) < (3 : ℝ) ^ r / 2) :
    ∃ Υ : List (Site d), IsPathFrom r Υ ∧
      ∑ v ∈ Υ.toFinset, (badSet B v)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω <
        (1 - 1 / 4) * (3 : ℝ) ^ r := by
  classical
  refine ⟨Γ, hΓ.isPathFrom, ?_⟩
  let Good : Site d → Prop := fun v ↦ ω ∈ (badSet B v)ᶜ
  let S := Γ.tail.toFinset.filter Good
  have hS : ({v | v ∈ Γ.tail ∧ ω ∈ (badSet B v)ᶜ} : Set (Site d)) = ↑S := by
    ext v
    simp [S, Good]
  rw [hS, Set.ncard_coe_finset] at hω
  cases Γ with
  | nil => exact False.elim hΓ
  | cons u us =>
    calc
      _ = ((Finset.filter Good (u :: us).toFinset).card : ℝ) := by
        simp_rw [Set.indicator]
        exact Finset.sum_boole Good _
      _ ≤ (S.card : ℝ) + 1 := by
        have hsubset : Finset.filter Good (u :: us).toFinset ⊆ insert u S := by
          intro v hv
          rw [Finset.mem_filter, List.mem_toFinset, List.mem_cons] at hv
          rcases hv with ⟨rfl | hv, hg⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, hg⟩)
        exact_mod_cast (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)
      _ < _ := by
        have hlarge : (81 : ℝ) ≤ (3 : ℝ) ^ r := by
          calc
            (81 : ℝ) = 3 ^ (4 : ℕ) := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
        linarith only [hlarge, hω]

/-- Percolation transfers the shifted site tails to the truncated bad scale. -/
theorem floorBad_crossing_measure (d : ℕ) (hd : 2 ≤ d) :
    ∃ Bgate rate : ℝ, 0 < Bgate ∧ 0 < rate ∧
    ∀ q : ℕ, 9 * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ q →
    ∀ T : ℝ, 1 ≤ T → Bgate ≤ T →
    ∀ (M : ABKModel d) (Cgood δ₀ b₀ γ : ℝ) (x : Vec d) (k : ℤ)
      (r : ℕ) (hr : 4 ≤ r),
    (∀ (l : ℕ) (v : Site d), (Cutoff.cutoffSampleLaw M).toMeasure.real
        (floorBad_site M Cgood δ₀ b₀ γ (k - r) r (x + latticePt (k - r - 2) v) l) ≤
          Real.exp (-(T ^ 2 * (3 : ℝ) ^ ((5 / 4 : ℝ) * ((l + q : ℕ) : ℝ))))) →
    (Cutoff.cutoffSampleLaw M).toMeasure.real
      {ω | ∃ Γ : List (Site d), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
        ({v | v ∈ Γ.tail ∧
          ω ∉ (⋃ l, floorBad_site M Cgood δ₀ b₀ γ (k - r) r
            (x + latticePt (k - r - 2) v) l)}.ncard : ℝ) < (3 : ℝ) ^ r / 2} ≤
      Real.exp (-(rate * T ^ 2 * (3 : ℝ) ^ r)) := by
  obtain ⟨C, hC, c, hc, hbound⟩ := path_bound d
  refine ⟨16 * C, c / 256, by positivity, by positivity, ?_⟩
  intro q hq T hT hgate M Cgood δ₀ b₀ γ x k r hr htail
  let i : ℤ := k - r
  let B : ℕ → Site d → Set (Cutoff.CutoffSample d) := fun l v ↦
    if q ≤ l then floorBad_site M Cgood δ₀ b₀ γ i r (x + latticePt (i - 2) v) (l - q) else ∅
  have hm (l : ℕ) (v : Site d) : MeasurableSet (B l v) := by
    dsimp only [B]
    split
    · exact floorBad_site_measurableSet M Cgood δ₀ b₀ γ i r _ _
    · exact MeasurableSet.empty
  have hB (l : ℕ) (v : Site d) :
      (Cutoff.cutoffSampleLaw M).toMeasure.real (B l v) ≤
        Real.exp (-(T ^ 2 * (3 : ℝ) ^ ((5 / 4 : ℝ) * l))) := by
    dsimp only [B]
    split
    next h =>
      simpa only [Nat.sub_add_cancel h] using htail (l - q) v
    · rw [measureReal_empty]
      exact (Real.exp_pos _).le
  have hsep := floorBad_shift_sepIndep M Cgood δ₀ b₀ γ x i r q hq
  have had : (5 / 4 : ℝ) ≤ d := by
    have htwo : (2 : ℝ) ≤ d := by exact_mod_cast hd
    norm_num
    linarith
  have hgate' : C * (1 / 4 : ℝ)⁻¹ * (5 / 4 - 1)⁻¹ ≤ T := by
    norm_num
    linarith
  have hpath := hbound (Cutoff.cutoffSampleLaw M).toMeasure B (5 / 4) T (1 / 4) r
    hm hsep hB (by norm_num) had hT (by norm_num) (by norm_num) hgate'
  have hunion (v : Site d) : badSet B v = ⋃ l, floorBad_site M Cgood δ₀ b₀ γ i r
      (x + latticePt (i - 2) v) l := by
    ext ω
    rw [badSet, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩
      by_cases h : q ≤ l
      · exact ⟨l - q, by simpa only [B, ite_eq_left h] using hl⟩
      · simp only [B, ite_eq_right h, Set.mem_empty_iff_false] at hl
    · rintro ⟨l, hl⟩
      exact ⟨l + q, by simpa only [B, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel] using hl⟩
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans (hpath.trans_eq ?_)
  · obtain ⟨Γ, hΓ, _, hgood⟩ := hω
    exact floorBad_crossing_in_lightPath B r hr hΓ (by simpa only [hunion, Set.mem_compl_iff, i] using hgood)
  · congr 2
    ring

end

end LagrangianIntermittency
