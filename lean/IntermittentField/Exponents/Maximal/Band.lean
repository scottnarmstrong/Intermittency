module

public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Weighted.Shells.Tails

/-!
# A Gaussian moment for a band of shells

`sections/08-exponents.tex:170`: the weighted sums `x'` and `3^{(1-γ)g}x''` of the proof of Lemma
8.4 are sums `∑_{a<k≤b} 3^{-(1-γ)(k-a)} ζ_k(w)` with weights of sum at most one; their sub-Gaussian
moment follows from the one for series `∑' α_k ζ_k(w)` of AZ Lemma 8.6(c).
-/

public section

open MeasureTheory AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The band `a < k ≤ b` above the scale of `w`, with the weights `3^{-(1-γ)(k-a)}`, has the
sub-Gaussian moment of AZ Lemma 8.6(c). -/
theorem exmax_gauss_band {csg : ℝ} (M : ABKModel d) (w : Window d)
    (hα : ∀ α : {k : ℤ // w.scale < k} → ℝ, (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure ≤ 2)
    {a b : ℤ} (ha : w.scale ≤ a) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * (∑ k ∈ Finset.Ioc a b,
      (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - a))) * windowShellSize M.gamma k w (ω k)) ^ 2))
      ∂M.P.toMeasure ≤ 2 := by
  classical
  have key (f : ℤ → ℝ) : ∑' k : {k : ℤ // w.scale < k},
      (if k.1 ∈ Finset.Ioc a b then f k.1 else 0) = ∑ k ∈ Finset.Ioc a b, f k := by
    have hsupp : Function.support (fun k : ℤ ↦ if k ∈ Finset.Ioc a b then f k else 0) ⊆
        Set.Ioi w.scale := fun k hk ↦ by
      by_contra hk'
      exact hk (ite_eq_right fun hm ↦ hk' (ha.trans_lt (Finset.mem_Ioc.1 hm).1))
    have h := tsum_subtype_eq_of_support_subset (s := Set.Ioi w.scale) hsupp
    refine h.trans ?_
    rw [tsum_eq_sum (s := Finset.Ioc a b) fun k hk ↦ ite_eq_right hk]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
  let α : {k : ℤ // w.scale < k} → ℝ := fun k ↦
    if k.1 ∈ Finset.Ioc a b then (3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - a))) else 0
  have hα0 (k) : 0 ≤ α k := by
    dsimp only [α]
    split_ifs
    · exact Real.rpow_nonneg (by norm_num) _
    · exact le_rfl
  have hsum : Summable α := by
    have h : Summable fun k : ℤ ↦ if k ∈ Finset.Ioc a b then
        (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - a))) else 0 :=
      summable_of_ne_finset_zero (s := Finset.Ioc a b) fun k hk ↦ ite_eq_right hk
    exact h.subtype (Set.Ioi w.scale)
  have h1 := hα α hα0 hsum (by
    rw [show (∑' k, α k) = _ from key fun k ↦ (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - a)))]
    exact shellWeights_sum_le_one M.shellPrefix.gamma_le_quarter a b)
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) h1
  congr 4
  simp only [α, ite_mul, zero_mul]
  exact (key fun k ↦ (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - a))) *
    windowShellSize M.gamma k w (ω k)).symm

end IntermittentField
