module

public import SpontaneousStochasticity.Ergodic.LatticeCovering
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The weak maximal inequality for stationary lattice averages -/

public section

namespace SpontaneousStochasticity.Ergodic

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : (Fin d → ℤ) → Ω → Ω}

private theorem sum_latticeCube_translate (h : (Fin d → ℤ) → ℝ≥0∞)
    (x : Fin d → ℤ) (n : ℕ) :
    ∑ y ∈ latticeCube x n, h y = ∑ y ∈ latticeCube 0 n, h (y + x) := by
  let e := (Equiv.addRight x).toEmbedding
  have he : (latticeCube 0 n).map e = latticeCube x n := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      change z + x ∈ latticeCube x n
      simpa only [zero_add] using (latticeCube_mem_translate (z := x)).2 hz
    · intro hy
      refine Finset.mem_map.mpr ⟨y - x, ?_, by simp [e]⟩
      apply (latticeCube_mem_translate (z := x)).1
      rwa [sub_add_cancel, zero_add]
  rw [← he, Finset.sum_map]
  rfl

private theorem lintegral_preserving {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {g : Ω → Ω} (hg : MeasurePreserving g μ μ) :
    ∫⁻ ω, f (g ω) ∂μ = ∫⁻ ω, f ω ∂μ := by
  rw [← lintegral_map hf hg.measurable, hg.map_eq]

/-- The probability of a centered lattice average exceeding `a` is bounded
by the first moment, uniformly over all integer radii. -/
theorem latticeCube_maximal_weak (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    {h : Ω → ℝ≥0∞} (hh : Measurable h) (a : ℝ≥0∞) :
    a * μ {ω | ∃ n : ℕ, a * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞) <
      ∑ y ∈ latticeCube 0 n, h (τ y ω)} ≤ (8 : ℝ≥0∞) ^ d * ∫⁻ ω, h ω ∂μ := by
  classical
  let A (N : ℕ) : Set Ω := {ω | ∃ n ≤ N, a * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞) <
    ∑ y ∈ latticeCube 0 n, h (τ y ω)}
  have hm (N : ℕ) : MeasurableSet (A N) := by
    rw [show A N = ⋃ n : ℕ, ⋃ (_ : n ≤ N),
      {ω | a * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞) <
        ∑ y ∈ latticeCube 0 n, h (τ y ω)} by ext ω; simp [A]]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun z _ =>
        hh.comp (hτ z).measurable)
  have hN (N : ℕ) : a * μ (A N) ≤ (8 : ℝ≥0∞) ^ d * ∫⁻ ω, h ω ∂μ := by
    let I := (A N).indicator fun _ => (1 : ℝ≥0∞)
    have hI : Measurable I := measurable_const.indicator (hm N)
    let Q := latticeCube (0 : Fin d → ℤ) N
    let Q' := latticeCube (0 : Fin d → ℤ) (2 * N)
    have hpoint (ω : Ω) : a * (∑ x ∈ Q, I (τ x ω)) ≤
        (4 : ℝ≥0∞)^d * ∑ y ∈ Q', h (τ y ω) := by
      have hcount := latticeCube_count_heavy (fun y => h (τ y ω)) a N
      dsimp only at hcount
      have hfilter :
          (Q.filter fun x => ∃ n ≤ N, a * (↑(latticeCube x n).card : ℝ≥0∞) <
            ∑ y ∈ latticeCube x n, h (τ y ω)) =
            Q.filter fun x => τ x ω ∈ A N := by
        apply Finset.filter_congr
        intro x _
        simp only [A, Set.mem_ofPred_eq, latticeCube_card]
        simp_rw [sum_latticeCube_translate (fun y => h (τ y ω)), hadd]
      have hsum : (∑ x ∈ Q, I (τ x ω)) = (↑(Q.filter fun x => τ x ω ∈ A N).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        simp only [Nat.cast_one, I, Set.indicator]
        apply Finset.sum_congr rfl
        intro x _
        split <;> simp
      rw [hsum, ← hfilter]
      convert hcount using 3
      congr 1
      ext x
      simp only [Q, Finset.mem_filter]
    have hleft : (∫⁻ ω, a * (∑ x ∈ Q, I (τ x ω)) ∂μ) =
        (↑Q.card : ℝ≥0∞) * (a * μ (A N)) := by
      rw [lintegral_const_mul a (Finset.measurable_sum _ (f := fun x ω => I (τ x ω)) fun x _ => hI.comp (hτ x).measurable),
        lintegral_finsetSum _ (f := fun x ω => I (τ x ω)) (fun x _ => hI.comp (hτ x).measurable)]
      simp_rw [lintegral_preserving hI (hτ _)]
      rw [Finset.sum_const, nsmul_eq_mul, lintegral_indicator_const (hm N), one_mul]
      ac_rfl
    have hright : (∫⁻ ω, (4 : ℝ≥0∞)^d * (∑ y ∈ Q', h (τ y ω)) ∂μ) =
        (4 : ℝ≥0∞)^d * (↑Q'.card : ℝ≥0∞) * ∫⁻ ω, h ω ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (f := fun y ω => h (τ y ω)) fun y _ => hh.comp (hτ y).measurable),
        lintegral_finsetSum _ (f := fun y ω => h (τ y ω)) (fun y _ => hh.comp (hτ y).measurable)]
      simp_rw [lintegral_preserving hh (hτ _)]
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hk : Q'.card ≤ 2 ^ d * Q.card := by
      dsimp only [Q, Q']
      rw [latticeCube_card, latticeCube_card, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have hcard : (4 : ℝ≥0∞)^d * ↑Q'.card ≤ (↑Q.card : ℝ≥0∞) * (8 : ℝ≥0∞)^d := by
      calc
        _ ≤ (4 : ℝ≥0∞)^d * (2 ^ d * ↑Q.card) := by gcongr; exact_mod_cast hk
        _ = _ := by rw [← mul_assoc, ← mul_pow, mul_comm]; norm_num
    have hQ : (↑Q.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨0, mem_latticeCube_center 0 N⟩)
    apply (ENNReal.mul_le_mul_iff_right hQ (by simp)).mp
    rw [← hleft]
    calc
      _ ≤ ∫⁻ ω, (4 : ℝ≥0∞)^d * (∑ y ∈ Q', h (τ y ω)) ∂μ := lintegral_mono hpoint
      _ ≤ _ := by rw [hright, ← mul_assoc]; gcongr
  have hmono : Monotone A := fun _ _ hNM _ ⟨n, hn, h⟩ => ⟨n, hn.trans hNM, h⟩
  rw [show {ω | ∃ n : ℕ, _} = ⋃ N, A N by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩,
    hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hN

end SpontaneousStochasticity.Ergodic
