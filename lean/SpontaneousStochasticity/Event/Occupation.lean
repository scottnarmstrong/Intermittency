module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.SelectionGrid.Hull
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The common occupation event and the bounded-depth subsequence -/

public section

namespace SpontaneousStochasticity.Event

open Algsuperdiff.Frozen.Assumptions Filter MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect
open scoped ENNReal Topology

private theorem event_occupationDepth_finite_iff {d : ℕ}
    (X : ℕ+ → ℕ+ → ShellSequence d → ℕ) (M : ℕ+) (j : ShellSequence d) :
    occupationDepthLiminf X M j < ⊤ ↔ ∃ k : ℕ, ∃ᶠ l : ℕ+ in atTop, X M l j ≤ k := by
  constructor
  · intro hj
    obtain ⟨k, hk⟩ := ENat.exists_nat_gt hj.ne
    refine ⟨k, ?_⟩
    by_contra hf
    have he := not_frequently.mp hf
    have he' : ∀ᶠ l : ℕ+ in atTop, (k : ℕ∞) ≤ (X M l j : ℕ∞) :=
      he.mono fun l hl => by exact_mod_cast (lt_of_not_ge hl).le
    exact hk.not_ge (le_liminf_of_le (h := he'))
  · rintro ⟨k, hk⟩
    have hf : ∃ᶠ l : ℕ+ in atTop, (X M l j : ℕ∞) ≤ (k : ℕ∞) :=
      hk.mono fun l hl => by exact_mod_cast hl
    exact (liminf_le_of_frequently_le' hf).trans_lt (ENat.natCast_lt_top k)

/-- The finite lower-limit depth is attained along an increasing sequence of dyadic indices. -/
theorem event_occupationDepth_subsequence {d : ℕ}
    (X : ℕ+ → ℕ+ → ShellSequence d → ℕ) (M : ℕ+) (j : ShellSequence d)
    (hj : occupationDepthLiminf X M j < ⊤) :
    ∃ k : ℕ, (k : ℕ∞) = occupationDepthLiminf X M j ∧
      ∃ l : ℕ → ℕ+, StrictMono l ∧ ∀ n : ℕ, X M (l n) j = k := by
  let k := (occupationDepthLiminf X M j).lift hj
  have hk : (k : ℕ∞) = occupationDepthLiminf X M j := ENat.natCast_lift _ hj
  have hle : ∃ᶠ l : ℕ+ in atTop, X M l j ≤ k := by
    by_contra hf
    have he : ∀ᶠ l : ℕ+ in atTop, ((k + 1 : ℕ) : ℕ∞) ≤ (X M l j : ℕ∞) :=
      (not_frequently.mp hf).mono fun l hl => by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hl)
    have h := le_liminf_of_le (h := he)
    change ((k + 1 : ℕ) : ℕ∞) ≤ occupationDepthLiminf X M j at h
    rw [← hk] at h
    exact Nat.not_succ_le_self k (by exact_mod_cast h)
  have hge : ∀ᶠ l : ℕ+ in atTop, k ≤ X M l j := by
    rcases Nat.eq_zero_or_pos k with hk₀ | hkpos
    · exact Eventually.of_forall fun l => hk₀ ▸ Nat.zero_le (X M l j)
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hlt : (k' : ℕ∞) < liminf (fun l : ℕ+ => (X M l j : ℕ∞)) atTop := by
        change (k' : ℕ∞) < occupationDepthLiminf X M j
        rw [← hk, hk']
        exact_mod_cast Nat.lt_succ_self k'
      exact (eventually_lt_of_lt_liminf hlt).mono fun l hl => by
        rw [hk']
        exact Nat.succ_le_of_lt (by exact_mod_cast hl)
  have heq : ∃ᶠ l : ℕ+ in atTop, X M l j = k :=
    (hle.and_eventually hge).mono fun _ h => le_antisymm h.1 h.2
  have hf : ∃ᶠ n : ℕ in atTop, X M n.succPNat j = k := by
    refine frequently_atTop.mpr fun n => ?_
    obtain ⟨l, hl, hle⟩ := frequently_atTop.mp heq n.succPNat
    exact ⟨l.natPred, by simpa only [Nat.natPred_succPNat] using PNat.natPred_strictMono.monotone hl,
      by simpa only [PNat.succPNat_natPred] using hle⟩
  obtain ⟨l, hl, he⟩ := extraction_of_frequently_atTop hf
  exact ⟨k, hk, Nat.succPNat ∘ l, Nat.succPNat_strictMono.comp hl, he⟩

private theorem event_measurable_occupationDepth_finite {d : ℕ}
    (X : ℕ+ → ℕ+ → ShellSequence d → ℕ) (hX : ∀ M l, Measurable (X M l)) (M : ℕ+) :
    MeasurableSet {j | occupationDepthLiminf X M j < ⊤} := by
  have heq : {j | occupationDepthLiminf X M j < ⊤} =
      ⋃ k : ℕ, ⋂ N : ℕ+, ⋃ l : ℕ+, ⋃ _ : N ≤ l, {j | X M l j ≤ k} := by
    ext j
    simp only [mem_ofPred_eq, event_occupationDepth_finite_iff, frequently_atTop,
      mem_iUnion, mem_iInter, exists_prop, and_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
      measurableSet_le (hX M l) measurable_const

private theorem event_ae_occupationDepth_finite {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d))
    (X : ℕ+ → ℕ+ → ShellSequence d → ℕ) (hX : ∀ M l, Measurable (X M l))
    (error : ℕ → ℝ≥0∞) (herr : Tendsto error atTop (𝓝 0))
    (htail : ∀ (M l : ℕ+) (k : ℕ), P.toMeasure {j | k ≤ X M l j} ≤ error k)
    (M : ℕ+) :
    ∀ᵐ j ∂P.toMeasure, occupationDepthLiminf X M j < ⊤ := by
  let A := {j | occupationDepthLiminf X M j < ⊤}ᶜ
  have hA : MeasurableSet A := (event_measurable_occupationDepth_finite X hX M).compl
  have hle (k : ℕ) : P.toMeasure A ≤ error k := by
    refine (event_measure_le_liminf_of_eventually_mem (F := atTop)
      (B := fun l => {j | k ≤ X M l j}) hA
      (fun l => measurableSet_le measurable_const (hX M l)) (fun j hj => ?_)).trans ?_
    · have htop : occupationDepthLiminf X M j = ⊤ := by
        apply top_le_iff.mp
        exact le_of_not_gt hj
      have hk : (k : ℕ∞) < liminf (fun l : ℕ+ => (X M l j : ℕ∞)) atTop := by
        rw [← occupationDepthLiminf, htop]
        exact ENat.natCast_lt_top k
      exact (eventually_lt_of_lt_liminf hk).mono fun l hl => by
        change k ≤ X M l j
        exact_mod_cast hl.le
    · exact liminf_le_of_frequently_le' (Eventually.of_forall fun l => htail M l k).frequently
  have hnull : P.toMeasure A = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto herr (Eventually.of_forall hle))
  exact ae_iff.mpr hnull

private theorem event_occupationDepth_tail_tendsto {gamma Creg : ℝ}
    (hg : 0 < gamma) (hreg : 0 < Creg) :
    let alpha := 1 - Creg * Real.sqrt gamma
    Tendsto (fun k : ℕ => ENNReal.ofReal (Creg * Real.exp
      (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma)))) atTop (𝓝 0) := by
  intro alpha
  let b := (1 - alpha) ^ 2 / (Creg * gamma)
  have hα : 0 < 1 - alpha := by
    dsimp only [alpha]
    linarith only [mul_pos hreg (Real.sqrt_pos.2 hg)]
  have hb : 0 < b := div_pos (pow_pos hα _) (mul_pos hreg hg)
  have hgrow : Tendsto (fun k : ℕ => b * ((k : ℝ) - Creg)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    obtain ⟨N, hN⟩ := exists_nat_ge (y / b + Creg)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [mul_comm, ← div_le_iff₀ hb, le_sub_iff_add_le]
    exact hN.trans (Nat.cast_le.mpr hn)
  have h := ENNReal.tendsto_ofReal
    (tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgrow) :
      Tendsto (fun k : ℕ => Creg * Real.exp (-(b * ((k : ℝ) - Creg)))) atTop (𝓝 (Creg * 0)))
  simp only [mul_zero, ENNReal.ofReal_zero] at h
  refine h.congr fun k => ?_
  congr 2
  rw [show b = (1 - alpha) ^ 2 / (Creg * gamma) from rfl, div_mul_eq_mul_div, neg_div]

/-- The probability-one occupation event is invariant under sign and triadic dilation,
with finite dyadic lower-limit depth at every cube. -/
theorem occupationModulusOccEventStmt_cond :
    occupationModulusOccEventStmt := by
  intro d cstar Creg C₁ kC hCreg gamma hg _ P hP cc tight ex sel hsel hsel₁ alpha X hX htail E hE occ
  let B := ⋂ M : ℕ+, {j | occupationDepthLiminf X M j < ⊤} ∩ ⋂ l : ℕ+, E M l
  have hB : MeasurableSet B := MeasurableSet.iInter fun M =>
    (event_measurable_occupationDepth_finite X hX M).inter
      (MeasurableSet.iInter fun l => (hE M l).1)
  have hB₁ : P.toMeasure B = 1 := by
    apply (mem_ae_iff_prob_eq_one hB).mp
    have hf := fun M => event_ae_occupationDepth_finite P X hX _
      (event_occupationDepth_tail_tendsto hg.1 hCreg) htail M
    have he : ∀ᵐ j ∂P.toMeasure, ∀ M l, j ∈ E M l :=
      ae_all_iff.mpr fun M => ae_all_iff.mpr fun l =>
        (mem_ae_iff_prob_eq_one (hE M l).1).mpr (hE M l).2.1
    filter_upwards [ae_all_iff.mpr hf, he] with j hj hEj
    exact mem_iInter.mpr fun M => ⟨hj M, mem_iInter.mpr (hEj M)⟩
  obtain ⟨hm, hfull, hsub, hsign, hdilate⟩ :=
    SelectionGrid.selectionSymmetryHullStmt_cond gamma cstar P hP B hB hB₁
  have hocc : MeasurableSet occ := hsel.inter hm
  have hocc₁ : P.toMeasure occ = 1 := by
    apply (mem_ae_iff_prob_eq_one hocc).mp
    have hs : ∀ᵐ j ∂P.toMeasure, j ∈ sel := (mem_ae_iff_prob_eq_one hsel).mpr hsel₁
    have hh : ∀ᵐ j ∂P.toMeasure, j ∈ selectionSymmetryHull gamma B :=
      (mem_ae_iff_prob_eq_one hm).mpr hfull
    exact hs.and hh
  refine ⟨hocc, hocc₁, inter_subset_left, ?_, ?_, ?_⟩
  · intro j
    change (ShellField.negateSequence j ∈ sel ∧ ShellField.negateSequence j ∈
      selectionSymmetryHull gamma B) ↔ _
    exact and_congr (event_symmetryHull_sign gamma _ j) (hsign j)
  · intro m
    change Shell.dilate gamma m ⁻¹' (sel ∩ selectionSymmetryHull gamma B) = _
    have hs := event_symmetryHull_dilate gamma (cc ∩ tight ∩ ex) m
    change Shell.dilate gamma m ⁻¹' sel = sel at hs
    rw [preimage_inter, hdilate, hs]
    rfl
  · intro j hj M
    have hb := mem_iInter.mp (hsub hj.2) M
    exact ⟨hb.1, mem_iInter.mp hb.2⟩

/-- The Hölder estimate holds on a measurable full event at each fixed cube
and dyadic viscosity, simultaneously for both signs and all data and cutoffs. -/
theorem event_occupationHolderEvent_exists : occupationHolderEventExistsStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kC, C₁, Creg, gamma₀, _, _, hCreg, hg₀, hcap, hsmall, h⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  refine ⟨kC, C₁, Creg, ⟨gamma₀, hg₀, hcap⟩, hCreg, hsmall, ?_⟩
  intro gamma hg P hP M l
  let alpha := 1 - Creg * Real.sqrt gamma
  let nu := Cellprob.cellDyadicViscosity l.val
  have ha : 0 < alpha := by
    have hs : Creg * Real.sqrt gamma ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg.2) (zero_le_one.trans hCreg)).trans hsmall
    dsimp only [alpha]
    linarith only [hs]
  obtain ⟨_, _, _, _, _, hgood⟩ := h hP hg.2 (M.val : ℤ) 0 nu alpha ha le_rfl
  obtain ⟨E, hfull, hEm, hE⟩ := hgood.exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).mp hfull, ?_⟩
  have hreg : E ⊆ OmegaReg d gamma := by
    intro j hj
    obtain ⟨hreg, _⟩ := (hE j hj).2
    exact hreg
  refine ⟨hreg, ?_⟩
  intro j neg
  have hj := (hE j.1 j.2).2
  obtain ⟨_, hj⟩ := hj
  cases neg <;> dsimp only
  · intro L hL g hg' u hu V hV
    exact (hj true L hL g hg' u hu V hV).1
  · intro L hL g hg' u hu V hV
    exact (hj false L hL g hg' u hu V hV).1

end SpontaneousStochasticity.Event
