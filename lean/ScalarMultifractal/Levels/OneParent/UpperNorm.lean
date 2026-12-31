module

public import ScalarMultifractal.Levels.OneParent.Upper
import AnomalousScaling.Model.Core.Facts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The upper moment bound with one loss

Source: `sections/07-levels.tex:105-109` (proof of Proposition 7.5, Step 3, (e.lv.up)). The bound of `Upper.lean` with
the test levels `W 3^{x (v + 2 - k)}`, `x ≤ 1/3`: all constants and polynomial losses are a power of one number
`W ≥ 3`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Root
  AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- A real power of `W ≥ 1` is at most a natural power. -/
theorem rpow_le_pow_of_le {W a : ℝ} (hW : 1 ≤ W) {P : ℕ} (ha : a ≤ P) : W ^ a ≤ W ^ P := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hW ha

/-- Every constant is at most a power of every `W ≥ 3`. -/
theorem exists_le_pow (C : ℝ) : ∃ k : ℕ, ∀ W : ℝ, 3 ≤ W → C ≤ W ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 3)
  exact ⟨k, fun W hW ↦ hk.le.trans (pow_le_pow_left₀ (by norm_num) hW k)⟩

/-- The sum over the scales below the cells: the test levels grow slower than the weights decay. -/
private theorem sum_levels_le {p x A D : ℝ} (hp : 1 ≤ p) (hx : x ≤ 1 / 3) (hA : 0 ≤ A) (N : ℕ) :
    ∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * (A * (3 : ℝ) ^ (x * (D + r))) ≤ 4 * 2 ^ p * (A * (3 : ℝ) ^ (x * D)) := by
  have h3x : (3 : ℝ) ^ x ≤ 3 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx).trans ?_
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hterm (r : ℕ) : (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * (A * (3 : ℝ) ^ (x * (D + r))) ≤
      2 ^ p * (A * (3 : ℝ) ^ (x * D)) * (3 / 4) ^ r := by
    have h1 : ((r : ℝ) + 1) * (1 / 3) ^ r ≤ 2 * (1 / 2) ^ r := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) r
      have e : (1 / 2 : ℝ) ^ r = (1 + 1 / 2) ^ r * (1 / 3) ^ r := by rw [← mul_pow]; norm_num
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p ≤ 2 ^ p * (1 / 2) ^ r := by
      refine (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hp).trans_eq (Real.rpow_one _)
    have h3 : (3 : ℝ) ^ (x * (D + r)) ≤ (3 : ℝ) ^ (x * D) * (3 / 2) ^ r := by
      rw [mul_add, Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num) x (r : ℝ), Real.rpow_natCast]
      gcongr
    calc _ ≤ 2 ^ p * (1 / 2) ^ r * (A * ((3 : ℝ) ^ (x * D) * (3 / 2) ^ r)) := by gcongr
      _ = 2 ^ p * (A * (3 : ℝ) ^ (x * D)) * ((1 / 2) ^ r * (3 / 2) ^ r) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hgeo : ∑ r ∈ Finset.range N, (3 / 4 : ℝ) ^ r ≤ 4 := by
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun r _ ↦ by positivity).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc _ ≤ ∑ r ∈ Finset.range N, 2 ^ p * (A * (3 : ℝ) ^ (x * D)) * (3 / 4) ^ r := Finset.sum_le_sum fun r _ ↦ hterm r
    _ ≤ 2 ^ p * (A * (3 : ℝ) ^ (x * D)) * 4 := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-- The losses of the upper bound, collected. Here `s = σ̄_{n+2}`, `s' = σ̄_{v+2}` and `S` is the sum over the smaller scales. -/
private theorem collect_losses {C W p s s' E X S T N : ℝ} {k P q : ℕ} (hW : 3 ≤ W) (hp : 1 ≤ p) (hP : p ≤ P) (hk : C ≤ W ^ k) (hs : 0 < s)
    (hs' : 0 < s') (hE : 0 < E) (hX : 1 ≤ X) (hN : 0 ≤ N) (hNW : N ≤ W) (hT : 0 ≤ T) (hTE : T ^ 2 ≤ E / s') (hS0 : 0 ≤ S)
    (hS : S ≤ 4 * 2 ^ p * (W * (W * X))) :
    C * N ^ p * (W ^ q * s) ^ (p / 2) * ((W ^ 2 * (W * E) / s') ^ (p / 2) * S + T ^ p) ≤
      W ^ (k + P + q * P + 3 * P + (P + 5)) * (s / s' * E) ^ (p / 2) * X := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  set R : ℝ := (E / s') ^ (p / 2) with hR
  have hR0 : 0 < R := by positivity
  have hTp : T ^ p ≤ R := by
    have h1 := Real.rpow_le_rpow (by positivity) hTE hp2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hT, show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring] at h1
  have h2p : (2 : ℝ) ^ p ≤ W ^ P := (Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)).trans (rpow_le_pow_of_le hW1 hP)
  have hNp : N ^ p ≤ W ^ P := (Real.rpow_le_rpow hN hNW (by linarith)).trans (rpow_le_pow_of_le hW1 hP)
  have hpow (a : ℕ) : (W ^ a) ^ (p / 2) ≤ W ^ (a * P) := by
    rw [pow_mul]
    exact rpow_le_pow_of_le (one_le_pow₀ hW1) (by linarith)
  have e1 : (W ^ q * s) ^ (p / 2) = (W ^ q) ^ (p / 2) * s ^ (p / 2) := Real.mul_rpow (by positivity) hs.le
  have e2 : (W ^ 2 * (W * E) / s') ^ (p / 2) = (W ^ 3) ^ (p / 2) * R := by
    rw [hR, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have e3 : (s / s' * E) ^ (p / 2) = s ^ (p / 2) * R := by
    rw [hR, ← Real.mul_rpow hs.le (by positivity)]
    congr 1
    ring
  have h1W : (1 : ℝ) ≤ W ^ (3 * P) * W ^ P * (W * (W * X)) := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW1) (one_le_pow₀ hW1)) ?_
    exact one_le_mul_of_one_le_of_one_le hW1 (one_le_mul_of_one_le_of_one_le hW1 hX)
  have hX0 : 0 < X := by linarith
  have h5 : 5 ≤ W ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hW 3)
  have hin : (W ^ 3) ^ (p / 2) * R * S + T ^ p ≤ W ^ (3 * P) * (W ^ (P + 5) * X) * R := by
    calc _ ≤ W ^ (3 * P) * R * (4 * W ^ P * (W * (W * X))) + R := by
          refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (hpow 3) hR0.le) (hS.trans ?_) hS0 (by positivity)) hTp
          gcongr
      _ ≤ W ^ (3 * P) * R * (4 * W ^ P * (W * (W * X))) + R * (W ^ (3 * P) * W ^ P * (W * (W * X))) :=
          add_le_add le_rfl (le_mul_of_one_le_right hR0.le h1W)
      _ = 5 * (W ^ (3 * P) * (W ^ P * W ^ 2 * X) * R) := by ring
      _ ≤ W ^ 3 * (W ^ (3 * P) * (W ^ P * W ^ 2 * X) * R) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  rw [e1, e2, e3]
  calc _ ≤ W ^ k * W ^ P * (W ^ (q * P) * s ^ (p / 2)) * (W ^ (3 * P) * (W ^ (P + 5) * X) * R) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hk hNp (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right (hpow _) (by positivity)) (by positivity) (by positivity)) hin (by positivity) (by positivity)
    _ = _ := by ring

/-- **The upper moment bound with one loss.** -/
theorem exists_cellAvg_meanEnergy_le_pow (d : ℕ) [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) : ∃ K : ℕ,
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d), vecNorm ξ = 1 → ∀ {n v : ℤ}, n + 2 ≤ v → v + 2 ≤ 0 → ∀ z : Fin d → ℤ,
    cube (latticePt v z) (v + 4) ⊆ cube 0 0 → ∀ (Cδ W E β₂ x : ℝ) (m N : ℕ), 3 ≤ W → 0 < E → 0 ≤ x → x ≤ 1 / 3 → (N : ℝ) + 1 ≤ W →
    (∀ i ∈ lowCellsOf n v z, 1 + homogErrorS (1 / 32) 1 (latticePt n i) (n + 2) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt n i) (n + 2)) (shellBand ω (n + 2) 0)) (sigmaBar M (n + 2)) ≤ W) →
    (∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v →
      1 + homogErrorS (1 / 32) 1 (latticePt v z') (v + 2) (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt v z') (v + 2)) (shellBand ω (v + 2) 0)) (sigmaBar M (v + 2)) ≤ W ∧
      meanEnergy M ω ξ (latticePt v z') (v + 2) ≤ W * E ∧
      ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (n - r) (Pi.single a 1) p 0 (boxWindow v z') ω ≤
        ENNReal.ofReal (W * (3 : ℝ) ^ (x * ((v + 2 - n : ℤ) + r)))) →
    HolderTest M β₂ m ω → ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2))) ^ 2 ≤ E / sigmaBar M (v + 2) →
    (cellAvg (lowCellsOf n v z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2)) ≤
      W ^ K * (sigmaBar M (n + 2) / sigmaBar M (v + 2) * E) ^ (p / 2) * (3 : ℝ) ^ (x * (v - n : ℤ)) := by
  obtain ⟨C, hC, H⟩ := exists_cellAvg_meanEnergy_rpow_le d hd hp
  obtain ⟨k, hk⟩ := exists_le_pow C
  obtain ⟨P, hP⟩ := exists_nat_ge p
  refine ⟨k + P + (4 * d + 4) * P + 3 * P + (P + 5), fun M ω ξ hξ n v hnv hv z hz Cδ W E β₂ x m N hW hE hx0 hx hN hZn hZv hH ht ↦ ?_⟩
  have hW0 : 0 < W := by linarith
  have h := H M ω ξ hξ hnv hv z hz Cδ W (W * E) β₂ m N (fun r ↦ W * (3 : ℝ) ^ (x * ((v + 2 - n : ℤ) + r))) (by positivity)
    (fun r ↦ by positivity) hZn hZv hH
  have hX1 : 1 ≤ (3 : ℝ) ^ (x * (v - n : ℤ)) := Real.one_le_rpow (by norm_num) (mul_nonneg hx0 (by exact_mod_cast (by omega : 0 ≤ v - n)))
  have hX2 : (3 : ℝ) ^ (x * (v + 2 - n : ℤ)) ≤ W * (3 : ℝ) ^ (x * (v - n : ℤ)) := by
    have e : x * ((v + 2 - n : ℤ) : ℝ) = 2 * x + x * (v - n : ℤ) := by push_cast; ring
    rw [e, Real.rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * x ≤ 1)).trans ?_
    rwa [Real.rpow_one]
  have hsum := sum_levels_le (D := (v + 2 - n : ℤ)) hp hx hW0.le N
  refine h.trans (collect_losses hW hp hP (hk W hW) (Annealed.sigmaBar M _).2 (Annealed.sigmaBar M _).2 hE hX1 (by positivity) hN
    (by positivity) ht (Finset.sum_nonneg fun r _ ↦ by positivity) (hsum.trans ?_))
  gcongr

end ScalarMultifractal.Levels.OneParent
