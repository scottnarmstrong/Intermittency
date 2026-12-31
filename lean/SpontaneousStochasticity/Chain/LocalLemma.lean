module

public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Pow

/-! # The finite local lemma and the exponential avoidance bound -/

public section

namespace SpontaneousStochasticity.Chain

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

private def avoid (bad : ι → Set Ω) (s : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ s, ω ∉ bad i}

omit [MeasurableSpace Ω] [DecidableEq ι] in
private theorem avoid_anti (bad : ι → Set Ω) {s t : Finset ι} (h : s ⊆ t) :
    avoid bad t ⊆ avoid bad s :=
  fun _ hw i hi => hw i (h hi)

omit [MeasurableSpace Ω] in
private theorem avoid_insert (bad : ι → Set Ω) (i : ι) (s : Finset ι) :
    avoid bad (insert i s) = avoid bad s \ bad i := by
  ext ω
  simp [avoid, and_comm]

private theorem avoid_growth (μ : Measure Ω) (bad : ι → Set Ω) {x : ℝ}
    (hx : 0 ≤ 1 - x) {s t : Finset ι} (hst : t ⊆ s)
    (hstep : ∀ u ⊂ s, ∀ i ∈ s, i ∉ u →
      (1 - x) * μ.real (avoid bad u) ≤ μ.real (avoid bad (insert i u))) :
    (1 - x) ^ (s.card - t.card) * μ.real (avoid bad t) ≤ μ.real (avoid bad s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = t
    · subst t
      simp
    have hts : t ⊂ s := (Finset.ssubset_iff_subset_ne).2 ⟨hst, Ne.symm h⟩
    obtain ⟨i, his, hit⟩ := Finset.exists_of_ssubset hts
    have hsub : t ⊆ s.erase i :=
      fun j hj => Finset.mem_erase.mpr ⟨fun hji => hit (hji ▸ hj), hst hj⟩
    have her := Finset.erase_ssubset his
    have hrec := ih (s.erase i) her hsub
      (fun u hu j hj hju => hstep u (hu.trans her) j (Finset.erase_subset _ _ hj) hju)
    have hdiff : s.card - t.card = ((s.erase i).card - t.card) + 1 := by
      have := Finset.card_le_card hsub
      have := Finset.card_erase_add_one his
      omega
    rw [hdiff, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrec hx).trans
      (by simpa only [Finset.insert_erase his] using
        hstep (s.erase i) her i his (Finset.notMem_erase i s))

private theorem avoid_single_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bad : ι → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (near : ι → Finset ι) (L : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : 0 ≤ 1 - x)
    (hcard : ∀ i, (near i).card ≤ L)
    (hprob : ∀ i, μ.real (bad i) ≤ x * (1 - x) ^ L)
    (hind : ∀ i s, i ∉ s → Disjoint s (near i) → IndepSet (bad i) (avoid bad s) μ)
    (s : Finset ι) (i : ι) (his : i ∉ s) :
    (1 - x) * μ.real (avoid bad s) ≤ μ.real (avoid bad (insert i s)) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    let t := s \ near i
    have hts : t ⊆ s := Finset.sdiff_subset
    have hdis : Disjoint t (near i) := Finset.sdiff_disjoint
    have hind' := (hind i t (fun hi => his (hts hi)) hdis).measure_inter_eq_mul
    have hfac : μ.real (avoid bad t ∩ bad i) = μ.real (bad i) * μ.real (avoid bad t) := by
      rw [Set.inter_comm, Measure.real, hind', ENNReal.toReal_mul]
      rfl
    have hcount : s.card - t.card ≤ L := by
      rw [← Finset.card_sdiff_of_subset hts]
      apply le_trans _ (hcard i)
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
      by_contra hn
      exact hjt (Finset.mem_sdiff.mpr ⟨hjs, hn⟩)
    have hgrowth := avoid_growth μ bad hx₁ hts (fun u hu j _ hju => ih u hu j hju)
    have hpow : (1 - x) ^ L ≤ (1 - x) ^ (s.card - t.card) :=
      pow_le_pow_of_le_one hx₁ (by linarith only [hx₀]) hcount
    have hbad : μ.real (avoid bad s ∩ bad i) ≤ x * μ.real (avoid bad s) := calc
      _ ≤ μ.real (avoid bad t ∩ bad i) :=
        measureReal_mono (Set.inter_subset_inter_left _ (avoid_anti bad hts))
      _ = μ.real (bad i) * μ.real (avoid bad t) := hfac
      _ ≤ (x * (1 - x) ^ L) * μ.real (avoid bad t) :=
        mul_le_mul_of_nonneg_right (hprob i) measureReal_nonneg
      _ ≤ x * μ.real (avoid bad s) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans hgrowth) hx₀
    rw [avoid_insert]
    have he := measureReal_inter_add_sdiff (μ := μ) (s := avoid bad s) (hb i)
    linarith only [hbad, he]

private theorem avoidance_exponential {ω : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ 1 / 4)
    (M : ℕ) :
    Real.exp (-4 * ω * M) ≤ (1 - 2 * ω) ^ M := by
  rw [show -4 * ω * M = M * (-(4 * ω)) by ring, Real.exp_nat_mul]
  have hbase : Real.exp (-(4 * ω)) ≤ 1 - 2 * ω := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      (1 : ℝ) ≤ (1 - 2 * ω) * (1 + 4 * ω) := by
        nlinarith only [mul_nonneg hω (show 0 ≤ 1 - 4 * ω by linarith only [hω'])]
      _ ≤ (1 - 2 * ω) * Real.exp (4 * ω) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (4 * ω))
          (by linarith only [hω'])
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _

/-- Symmetric finite Lovász local lemma, with the two bounds of the local-lemma display.
The independence premise means independence from the joint family off the
neighbor set, as witnessed by independence from each finite avoidance event. -/
theorem localLemma_avoidance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bad : ι → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (near : ι → Finset ι) (L : ℕ) (hL : 0 < L)
    (ω : ℝ) (hω : 0 ≤ ω) (hsmall : ω ≤ 1 / (4 * L))
    (hcard : ∀ i, (near i).card ≤ L)
    (hprob : ∀ i, μ.real (bad i) ≤ ω)
    (hind : ∀ i s, i ∉ s → Disjoint s (near i) →
      IndepSet (bad i) {w | ∀ j ∈ s, w ∉ bad j} μ)
    (s : Finset ι) :
    (1 - 2 * ω) ^ s.card ≤ μ.real {w | ∀ i ∈ s, w ∉ bad i} ∧
      Real.exp (-4 * ω * s.card) ≤ (1 - 2 * ω) ^ s.card := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hmul := (le_div_iff₀ (show 0 < (4 : ℝ) * L by positivity)).mp hsmall
  have hω' : ω ≤ 1 / 4 := by nlinarith only [hmul, mul_nonneg hω (sub_nonneg.mpr hL')]
  have hbase : 0 ≤ 1 - 2 * ω := by linarith only [hω']
  have hbnd : (1 / 2 : ℝ) ≤ (1 - 2 * ω) ^ L :=
    (by linarith only [hmul] : (1 / 2 : ℝ) ≤ 1 + (L : ℝ) * ((1 - 2 * ω) - 1)).trans
      (one_add_mul_sub_le_pow (by linarith only [hbase]) L)
  have hprob' (i : ι) : μ.real (bad i) ≤ (2 * ω) * (1 - 2 * ω) ^ L :=
    (hprob i).trans (by nlinarith only [mul_nonneg hω (sub_nonneg.mpr hbnd)])
  refine ⟨?_, avoidance_exponential hω hω' _⟩
  have hg := avoid_growth μ bad hbase (Finset.empty_subset s) fun u _ i _ hi =>
    avoid_single_bound μ bad hb near L (by positivity) hbase
      hcard hprob' hind u i hi
  have hempty : avoid bad ∅ = Set.univ := by ext w; simp [avoid]
  have hu : μ.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
  change (1 - 2 * ω) ^ s.card ≤ μ.real (avoid bad s)
  simpa only [hempty, hu, Finset.card_empty, Nat.sub_zero, mul_one] using hg

end SpontaneousStochasticity.Chain
