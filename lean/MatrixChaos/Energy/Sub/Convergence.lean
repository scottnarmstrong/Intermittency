module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! Convergence of a real martingale from geometric bounds on its integer increments. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem tendsto_eLpNorm_martingale_of_nat {p : ℝ≥0∞} (hp : 1 ≤ p)
    {G : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : Martingale F G P) {L : Ω → ℝ}
    (hL : MemLp L p P)
    (h : Tendsto (fun n : ℕ => eLpNorm (F n - L) p P) atTop (𝓝 0)) :
    Tendsto (fun t => eLpNorm (F t - L) p P) atTop (𝓝 0) := by
  have hLi := hL.integrable hp
  have hcond (t : ℝ≥0) : F t =ᵐ[P] P[L | G t] := by
    have H : Tendsto (fun n : ℕ => eLpNorm (P[F n - L | G t]) p P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        (fun _ => eLpNorm_condExp_le_eLpNorm _ hp)
    have hEq : ∀ᶠ n : ℕ in atTop,
        eLpNorm (P[F n - L | G t]) p P = eLpNorm (F t - P[L | G t]) p P := by
      refine (eventually_ge_atTop ⌈t⌉₊).mono fun n hn => eLpNorm_congr_ae ?_
      refine (condExp_sub (hF.integrable n) hLi _).trans ?_
      filter_upwards [hF.2 t n ((Nat.le_ceil t).trans (Nat.cast_le.mpr hn))] with ω hω
      simp only [Pi.sub_apply, hω]
    have hZero := tendsto_nhds_unique H (tendsto_const_nhds.congr' (hEq.mono fun _ hh => hh.symm))
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff (by positivity : p ≠ 0)]
    exact hZero.symm
  have hle (n : ℕ) (t : ℝ≥0) (hnt : (n : ℝ≥0) ≤ t) :
      eLpNorm (F t - L) p P ≤ 2 * eLpNorm (F n - L) p P := by
    have hSm := (hF.1 n).mono (G.mono hnt)
    have he := condExp_of_stronglyMeasurable (G.le t) hSm (hF.integrable n)
    have he' : P[(F n - L) | G t] =ᵐ[P] F n - F t := by
      filter_upwards [condExp_sub (hF.integrable n) hLi (G t), hcond t] with ω hω hω'
      simp only [hω, he, Pi.sub_apply, hω']
    have hnorm := eLpNorm_condExp_le_eLpNorm (F n - L) hp (m := G t) (μ := P)
    rw [eLpNorm_congr_ae he', eLpNorm_sub_comm] at hnorm
    rw [show F t - L = (F t - F n) + (F n - L) by abel, two_mul]
    exact (eLpNorm_add_le hp).trans (add_le_add_left hnorm _)
  have htwo : Tendsto (fun n : ℕ => 2 * eLpNorm (F n - L) p P) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ENNReal.tendsto_atTop_zero.1 htwo ε hε
  exact (eventually_ge_atTop (n : ℝ≥0)).mono fun t ht => (hle n t ht).trans (hn n le_rfl)

/-- Geometric decay of the L^q increments gives L^q convergence at real times and almost-sure
convergence along the integers. -/
theorem exists_tendsto_of_martingale_geometric_increments
    {G : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : Martingale F G P)
    {q : ℝ} (hq : 1 ≤ q) (hLp : ∀ n : ℕ, MemLp (F n) (ENNReal.ofReal q) P)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hΔ : ∀ n : ℕ, (∫ ω, |F (n + 1 : ℕ) ω - F n ω| ^ q ∂P) ≤
      C * Real.exp (-a * n)) :
    ∃ L : Ω → ℝ, MemLp L (ENNReal.ofReal q) P ∧
      Tendsto (fun t => eLpNorm (F t - L) (ENNReal.ofReal q) P) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => F n ω) atTop (𝓝 (L ω)) := by
  let p := ENNReal.ofReal q
  have hp : 1 ≤ p := by simpa only [p, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let r := Real.exp (-a / q)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hq0)
  let K := C ^ q⁻¹ + 1
  let B (n : ℕ) := ENNReal.ofReal (K / (1 - r) * r ^ n)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK' : ∀ n : ℕ, (eLpNorm (F (n + 1 : ℕ) - F n) p P).toReal ≤ C ^ q⁻¹ * r ^ n := by
    intro n
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by positivity : p ≠ 0)
      ENNReal.ofReal_ne_top ((hLp (n + 1)).sub (hLp n)).aestronglyMeasurable]
    rw [show p.toReal = q from ENNReal.toReal_ofReal hq0.le]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (hΔ n) (inv_nonneg.mpr hq0.le)).trans_eq ?_
    rw [Real.mul_rpow hC (Real.exp_nonneg _), ← Real.exp_mul]
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.exp_mul]
    congr 2
    ring
  have hB : ∑' n, B n ≠ ⊤ := by
    let V (n : ℕ) : ℝ≥0 := ⟨K / (1 - r) * r ^ n, by positivity⟩
    have hV : B = fun n => (V n : ℝ≥0∞) := by
      funext n
      exact ENNReal.ofReal_eq_coe_nnreal (V n).property
    rw [hV, ENNReal.tsum_coe_ne_top_iff_summable]
    exact (NNReal.summable_coe.1 ((summable_geometric_of_lt_one hr0 hr1).mul_left _))
  have hCau (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm (F n - F m) p P < B N := by
    wlog hnm : n ≤ m generalizing n m
    · rw [eLpNorm_sub_comm]
      exact this _ _ hm hn (le_of_not_ge hnm)
    let : Fact (1 ≤ p) := ⟨hp⟩
    let u (k : ℕ) := (hLp k).toLp (F k)
    have hdist (k : ℕ) : dist (u k) (u (k + 1)) ≤ C ^ q⁻¹ * r ^ k := by
      rw [Lp.dist_def, eLpNorm_sub_comm, eLpNorm_congr_ae
        (((hLp (k + 1)).coeFn_toLp).sub ((hLp k).coeFn_toLp))]
      exact hK' k
    have hD := dist_le_Ico_sum_of_dist_le (f := u) hnm fun {k} _ _ => hdist k
    rw [Lp.dist_def, eLpNorm_congr_ae (((hLp n).coeFn_toLp).sub ((hLp m).coeFn_toLp)),
      ← Finset.mul_sum] at hD
    have hsum : ∑ k ∈ Finset.Ico n m, r ^ k ≤ r ^ N / (1 - r) :=
      (geom_sum_Ico_le_of_lt_one hr0 hr1).trans
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hn) (by linarith))
    refine (ENNReal.lt_ofReal_iff_toReal_lt ((hLp n).sub (hLp m)).eLpNorm_ne_top).2 ?_
    refine hD.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hC _)).trans_lt ?_
    dsimp only [B, K]
    have hpos : 0 < r ^ N := pow_pos (Real.exp_pos _) _
    calc
      _ < (C ^ q⁻¹ + 1) * (r ^ N / (1 - r)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hpos (by linarith))
      _ = _ := by ring
  have hmeas (n : ℕ) := (hLp n).aestronglyMeasurable
  obtain ⟨L, _, hL⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hmeas
    (Lp.ae_tendsto_of_cauchy_eLpNorm hmeas hp hB hCau)
  have ht := Lp.cauchy_tendsto_of_tendsto hmeas L hB hCau hL
  have hLpL := Lp.memLp_of_cauchy_tendsto hp hLp L ht
  exact ⟨L, hLpL, tendsto_eLpNorm_martingale_of_nat hp hF hLpL ht, hL⟩

end MatrixChaos.Energy
