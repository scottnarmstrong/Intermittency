module

public import IntermittentField.Exponents.Existence.Perp
public import IntermittentField.Exponents.Existence.Assemble
public import IntermittentField.Exponents.Existence.Holder

/-!
# The exponent `ξ` and its properties from the limits at every order (08:230-236, 08:271-278)

Given, for every order `p ∈ [2, p_*]`, the common limit `L_p` of `n⁻¹ log 𝒮⁰_p(n)[e']` over the unit
vectors `e'`, the function `ξ p = L_p / log 3` is convex, `ξ p / p` is nondecreasing, and
(e.B.bounds) and the bound at `2 + x` hold. Convexity and monotonicity of `p ↦ log₃ 𝒮⁰_p(N)` at every
depth are Hölder's and Lyapunov's inequalities (`exexistMom_convex`, `exexistMom_mono`) for the cell average.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Hölder in the order `p`, for the logarithms in base `3` at depth `k + 2`. -/
private theorem exexist_conv_mono (M : ABKModel d) (e : Vec d) {pstar : ℝ}
    (hcells : ∀ (N : ℤ) (hN : 2 ≤ N), ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
        (g : ι → (ℤ → ShellField d) → ℝ), (∀ i ω, 0 ≤ g i ω) ∧
        (∀ i, AEMeasurable (g i) M.P.toMeasure) ∧
        ∀ p : ℝ, inviscidStructureFn M e p N hN = exexistMom M.P.toMeasure g p)
    (hfin : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℕ, 2 ≤ n →
      0 < exexistSeq M e p n ∧ exexistSeq M e p n < ⊤) :
    (∀ p q t : ℝ, 2 ≤ p → p ≤ pstar → 2 ≤ q → q ≤ pstar → 0 < t → t < 1 → ∀ k : ℕ,
      Real.logb 3 (exexistSeq M e (t * p + (1 - t) * q) (k + 2)).toReal ≤
        t * Real.logb 3 (exexistSeq M e p (k + 2)).toReal +
          (1 - t) * Real.logb 3 (exexistSeq M e q (k + 2)).toReal) ∧
    (∀ p q : ℝ, 2 ≤ p → p ≤ q → q ≤ pstar → ∀ k : ℕ,
      Real.logb 3 (exexistSeq M e p (k + 2)).toReal / p ≤
        Real.logb 3 (exexistSeq M e q (k + 2)).toReal / q) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have key : ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (g : ι → (ℤ → ShellField d) → ℝ), (∀ i ω, 0 ≤ g i ω) ∧
      (∀ i, AEMeasurable (g i) M.P.toMeasure) ∧
      ∀ r : ℝ, exexistSeq M e r (k + 2) = exexistMom M.P.toMeasure g r := by
    intro k
    obtain ⟨ι, i1, i2, g, h0, hm, hS⟩ := hcells ((k : ℤ) + 2) (by omega)
    exact ⟨ι, i1, i2, g, h0, hm, fun r ↦ by
      rw [← exexistSeq_eq M e r (N := (k : ℤ) + 2) (n := k + 2) (by omega) (by push_cast; rfl), hS r]⟩
  refine ⟨fun p q t hp1 hp2 hq1 hq2 ht0 ht1 k ↦ ?_, fun p q hp1 hpq hq2 k ↦ ?_⟩
  · obtain ⟨ι, _, _, g, h0, hm, hS⟩ := key k
    have hr1 : 2 ≤ t * p + (1 - t) * q := by nlinarith
    have hr2 : t * p + (1 - t) * q ≤ pstar := by nlinarith
    have h := exexistMom_convex (μ := M.P.toMeasure) g h0 hm (p := p) (q := q) (by linarith)
      (by linarith) ht0 ht1
    rw [← hS, ← hS, ← hS] at h
    have := exexist_log_convex ht0 ht1 (hfin p hp1 hp2 (k + 2) (by omega))
      (hfin q hq1 hq2 (k + 2) (by omega)) (hfin _ hr1 hr2 (k + 2) (by omega)) h
    unfold Real.logb
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this hl3.le
  · obtain ⟨ι, _, _, g, h0, hm, hS⟩ := key k
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have h := exexistMom_mono (μ := M.P.toMeasure) g h0 hm hp0 hpq
    rw [← hS, ← hS] at h
    have := exexist_log_mono (div_pos hp0 hq0) (hfin q (by linarith) hq2 (k + 2) (by omega))
      (hfin p hp1 (hpq.trans hq2) (k + 2) (by omega)) h
    unfold Real.logb
    rw [div_right_comm _ (Real.log 3) p, div_right_comm _ (Real.log 3) q]
    refine div_le_div_of_nonneg_right ?_ hl3.le
    rw [div_le_div_iff₀ hp0 hq0]
    have h2 : Real.log (exexistSeq M e p (k + 2)).toReal * q ≤
        p / q * Real.log (exexistSeq M e q (k + 2)).toReal * q := mul_le_mul_of_nonneg_right this hq0.le
    have h3 : p / q * Real.log (exexistSeq M e q (k + 2)).toReal * q =
        p * Real.log (exexistSeq M e q (k + 2)).toReal := by field_simp
    linarith

/-- The assembly of the conclusions of `exists_inviscidExponent` from the limits `L_p`. -/
theorem exexist_core (M : ABKModel d) (e₀ : Vec d) (he₀ : vecNorm e₀ = 1) {γ CL h pstar : ℝ}
    (Cf : ℝ → ℝ) (hγ : 0 < γ) (hCL : 0 ≤ CL) (hh : 1 ≤ h) (hp4 : 4 ≤ pstar)
    (hCf : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → 0 ≤ Cf p)
    (Hp : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃ L : ℝ, ∀ e : {e : Vec d // vecNorm e = 1},
      Tendsto (fun n : ℕ ↦ Real.log (exexistSeq M e.1 p n).toReal / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 ≤ n → (n : ℝ) * L - Cf p * Real.log (n + 3) ≤
        Real.log (exexistSeq M e.1 p n).toReal)
    (hfin : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℕ, 2 ≤ n →
      0 < exexistSeq M e₀ p n ∧ exexistSeq M e₀ p n < ⊤)
    (hlog : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℕ, 2 ≤ n →
      |Real.log (exexistSeq M e₀ p n).toReal - γ * growthExponent d p * (n - 2) * Real.log 3| ≤
        CL * p * Real.sqrt γ + CL / h * γ * growthExponent d p * (n - 2))
    (hcells : ∀ (N : ℤ) (hN : 2 ≤ N), ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
        (g : ι → (ℤ → ShellField d) → ℝ), (∀ i ω, 0 ≤ g i ω) ∧
        (∀ i, AEMeasurable (g i) M.P.toMeasure) ∧
        ∀ p : ℝ, inviscidStructureFn M e₀ p N hN = exexistMom M.P.toMeasure g p)
    (h2 : Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e₀ 2 (k + 2) (by omega)).toReal /
      ((k : ℝ) + 2)) atTop (𝓝 γ)) :
    ∃ ξ : ℝ → ℝ,
      (∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N), N * ξ p * Real.log 3 - 2 * Cf p * Real.log (N + 2) ≤
          Real.log (inviscidStructureFn M e' p N hN).toReal) ∧
      ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧ MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
      (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        max (p * γ / 2) (γ * growthExponent d p * (1 - (1 + 3 * CL) / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + (1 + 3 * CL) / h)) ∧
      ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
        ξ (2 + x) - γ * growthExponent d (2 + x) ≤ (1 + 3 * CL) * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  choose! L hL using Hp
  have hfirst := fun p (hp1 : 2 ≤ p) (hp2 : p ≤ pstar) (e : {e : Vec d // vecNorm e = 1}) ↦
    exexist_first M e.1 p (L p) (Cf p) (hCf p hp1 hp2) (hL p hp1 hp2 e).1 (hL p hp1 hp2 e).2
  obtain ⟨hconv, hmono⟩ := exexist_conv_mono M e₀ hcells hfin
  have hlim : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → Tendsto (fun k : ℕ ↦
      Real.logb 3 (exexistSeq M e₀ p (k + 2)).toReal / ((k : ℝ) + 2)) atTop (𝓝 (L p / Real.log 3)) :=
    fun p hp1 hp2 ↦ by
      simpa only [exexist_logb_seq] using (hfirst p hp1 hp2 ⟨e₀, he₀⟩).1
  have hbd : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ k : ℕ,
      |Real.logb 3 (exexistSeq M e₀ p (k + 2)).toReal - γ * growthExponent d p * k| ≤
        CL * p * Real.sqrt γ + CL / h * γ * growthExponent d p * k := by
    intro p hp1 hp2 k
    have h1 := hlog p hp1 hp2 (k + 2) (by omega)
    have hk : ((k + 2 : ℕ) : ℝ) - 2 = k := by push_cast; ring
    rw [hk] at h1
    have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have hE : 0 ≤ CL * p * Real.sqrt γ + CL / h * γ * growthExponent d p * k := by
      have : 0 < h := by linarith
      positivity
    have e1 : Real.logb 3 (exexistSeq M e₀ p (k + 2)).toReal - γ * growthExponent d p * k =
        (Real.log (exexistSeq M e₀ p (k + 2)).toReal - γ * growthExponent d p * k * Real.log 3) /
          Real.log 3 := by
      unfold Real.logb
      field_simp
    rw [e1, abs_div, abs_of_pos (by linarith : 0 < Real.log 3), div_le_iff₀ (by linarith)]
    nlinarith
  have h2' : L 2 / Real.log 3 = γ := by
    refine tendsto_nhds_unique (hlim 2 le_rfl (by linarith)) ?_
    simpa only [exexist_logb_seq] using h2
  obtain ⟨hcv, hmo, hbn, hx2⟩ := exexist_assemble hγ hCL hh hp4
    (G := fun p k ↦ Real.logb 3 (exexistSeq M e₀ p (k + 2)).toReal) (ξ := fun p ↦ L p / Real.log 3)
    hlim hconv hmono hbd h2'
  exact ⟨fun p ↦ L p / Real.log 3, fun e' he' p hp1 hp2 ↦ hfirst p hp1 hp2 ⟨e', he'⟩, hcv, hmo, hbn, hx2⟩

end IntermittentField
