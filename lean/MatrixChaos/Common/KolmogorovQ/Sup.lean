module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# A quantitative Kolmogorov supremum bound

If a process with continuous paths satisfies `E|Y y - Y z|^p ≤ M |y - z|^(n+α)` on a ball of
`ℝⁿ` of radius `r`, then `E sup |Y y - Y x|^p ≤ C(n,p,α) M r^(n+α)`. The proof is dyadic chaining
on the cube `[-1,1]ⁿ`, which is mapped into the ball by the radial retraction; the levels are
added with Minkowski's inequality. The power of `r` is `n + α`, the one dictated by scaling: a
bound `C M r^α` is false for large `r` (take `n = α = 1`, `p = 2`, `Y y = y`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixChaos.KolmogorovQ

/-- The radial retraction onto the ball of radius `r` is `2`-Lipschitz. -/
private theorem norm_retract_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (a b : F) :
    ‖(r / max r ‖a‖) • a - (r / max r ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := by
  set s := max r ‖a‖ with hs
  set t := max r ‖b‖ with ht
  have hs0 : 0 < s := hr.trans_le (le_max_left _ _)
  have ht0 : 0 < t := hr.trans_le (le_max_left _ _)
  have hst : |t - s| ≤ ‖a - b‖ := by
    rw [hs, ht, max_comm r, max_comm r, norm_sub_rev]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  have hrs : r / s ≤ 1 := (div_le_one hs0).2 (le_max_left _ _)
  have h₁ : ‖(r / s) • (a - b)‖ ≤ ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hs0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hrs
  have h₂ : ‖(r / s - r / t) • b‖ ≤ ‖a - b‖ := by
    have hdiff : r / s - r / t = r / s * ((t - s) / t) := by field_simp
    have hb : |(t - s) / t| * ‖b‖ ≤ ‖a - b‖ := by
      rw [abs_div, abs_of_pos ht0, div_mul_eq_mul_div, div_le_iff₀ ht0]
      exact mul_le_mul hst (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul, hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hr.le hs0.le),
      mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hrs).trans hb
  calc ‖(r / s) • a - (r / t) • b‖ = ‖(r / s) • (a - b) + (r / s - r / t) • b‖ := by
        congr 1
        module
    _ ≤ 2 * ‖a - b‖ := by
        rw [two_mul]
        exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- Minkowski's inequality for a series of nonnegative functions. -/
private theorem lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) {p : ℝ} (hp : 1 ≤ p) {c : ℕ → ℝ≥0∞}
    (hc : ∀ k, (∫⁻ ω, f k ω ^ p ∂P) ^ (1 / p) ≤ c k) :
    ∫⁻ ω, (∑' k, f k ω) ^ p ∂P ≤ (∑' k, c k) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS (N : ℕ) : Measurable fun ω => ∑ k ∈ Finset.range N, f k ω :=
    Finset.measurable_sum _ fun k _ => hf k
  have hfin (N : ℕ) : (∫⁻ ω, (∑ k ∈ Finset.range N, f k ω) ^ p ∂P) ^ (1 / p) ≤
      ∑ k ∈ Finset.range N, c k := by
    induction N with
    | zero => simp [ENNReal.zero_rpow_of_pos hp0, hp0]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact (ENNReal.lintegral_Lp_add_le (hS N).aemeasurable (hf N).aemeasurable hp).trans
        (add_le_add ih (hc N))
  have hsup (ω : Ω) : (∑' k, f k ω) ^ p = ⨆ N, (∑ k ∈ Finset.range N, f k ω) ^ p := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  simp only [hsup]
  rw [lintegral_iSup (fun N => (hS N).pow_const p) fun N M h ω =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hp0.le]
  refine iSup_le fun N => ?_
  have h := ENNReal.rpow_le_rpow ((hfin N).trans (ENNReal.sum_le_tsum _)) hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h

/-- The dyadic point of level `k` with integer coordinates `a`. -/
private noncomputable def dyad {n : ℕ} (k : ℕ) (a : Fin n → ℤ) : Fin n → ℝ :=
  fun i => a i / 2 ^ k

/-- The point of level `k - 1` below `dyad k a` (the origin if `k = 0`). -/
private noncomputable def parent {n : ℕ} : ℕ → (Fin n → ℤ) → (Fin n → ℝ)
  | 0, _ => 0
  | k + 1, a => dyad k fun i => a i / 2

/-- The integer coordinates of the level-`k` dyadic approximation of `u`. -/
private noncomputable def index {n : ℕ} (k : ℕ) (u : Fin n → ℝ) : Fin n → ℤ :=
  fun i => ⌊u i * 2 ^ k⌋

/-- The integer coordinates of the level-`k` dyadic points of the cube `[-1,1]ⁿ`. -/
private def box (n k : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ => -2 ^ k) (fun _ => 2 ^ k)

private theorem card_box_le (n k : ℕ) : (box n k).card ≤ (3 * 2 ^ k) ^ n := by
  have h : ((2 : ℤ) ^ k + 1 - -2 ^ k).toNat = 2 * 2 ^ k + 1 := by
    rw [show (2 : ℤ) ^ k + 1 - -2 ^ k = ((2 * 2 ^ k + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  simp only [box, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, h]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact Nat.pow_le_pow_left (by omega) _

private theorem index_mem_box {n : ℕ} (k : ℕ) {u : Fin n → ℝ} (hu : ‖u‖ ≤ 1) :
    index k u ∈ box n k := by
  have h (i : Fin n) : -1 ≤ u i ∧ u i ≤ 1 := abs_le.1 ((norm_le_pi_norm u i).trans hu)
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  refine Finset.mem_Icc.2 ⟨fun i => Int.le_floor.2 ?_, fun i => Int.floor_le_iff.2 ?_⟩
  · push_cast
    nlinarith [(h i).1]
  · push_cast
    nlinarith [(h i).2]

private theorem parent_index {n : ℕ} (k : ℕ) (u : Fin n → ℝ) :
    parent (k + 1) (index (k + 1) u) = dyad k (index k u) := by
  have h (i : Fin n) : index (k + 1) u i / 2 = index k u i := by
    have := Int.floor_div_natCast (u i * 2 ^ (k + 1)) 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat, pow_succ, ← mul_assoc,
      mul_div_cancel_right₀ _ (two_ne_zero' ℝ)] at this
    simp only [index, pow_succ, ← mul_assoc]
    exact this.symm
  simp only [parent, h]

private theorem dist_dyad_parent_le {n k : ℕ} {a : Fin n → ℤ} (ha : a ∈ box n k) :
    dist (dyad k a) (parent k a) ≤ (1 / 2) ^ k := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  cases k with
  | zero =>
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 ha
    simpa [dyad, parent, abs_le] using
      And.intro (show (-1 : ℝ) ≤ a i by exact_mod_cast h₁ i)
        (show (a i : ℝ) ≤ 1 by exact_mod_cast h₂ i)
  | succ k =>
    have hsplit : (a i : ℝ) = 2 * ((a i / 2 : ℤ) : ℝ) + ((a i % 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod (a i) 2).symm
    have hdiff : dyad (k + 1) a i - parent (k + 1) a i = ((a i % 2 : ℤ) : ℝ) / 2 ^ (k + 1) := by
      simp only [dyad, parent, pow_succ]
      rw [hsplit]
      simp only [← hsplit]
      field_simp
      linarith only [hsplit]
    have h₀ : (0 : ℝ) ≤ ((a i % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg (a i) two_ne_zero
    have h₁ : ((a i % 2 : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast Int.le_of_lt_add_one (Int.emod_lt_of_pos (a i) two_pos)
    rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity), div_pow, one_pow]
    gcongr

private theorem tendsto_dyad_index {n : ℕ} (u : Fin n → ℝ) :
    Tendsto (fun k => dyad k (index k u)) atTop (𝓝 u) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun k => (dist_pi_le_iff (by positivity)).2 fun i => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hdiff : dyad k (index k u) i - u i = -(Int.fract (u i * 2 ^ k) / 2 ^ k) := by
    simp only [dyad, index, Int.fract]
    field_simp
    ring
  rw [Real.dist_eq, hdiff, abs_neg, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) h2.le),
    div_pow, one_pow]
  gcongr
  exact (Int.fract_lt_one _).le

/-- Chaining on the cube `[-1,1]ⁿ`. -/
private theorem lintegral_iSup_cube_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {p α : ℝ} (hp : 1 ≤ p)
    (hα : 0 < α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : (Fin n → ℝ) → Ω → E}
    (hZm : ∀ u, Measurable (Z u)) (hZc : ∀ ω, Continuous fun u => Z u ω) {K : ℝ≥0∞}
    (hmom : ∀ (k : ℕ) (u v : Fin n → ℝ), dist u v ≤ (1 / 2) ^ k →
      ∫⁻ ω, ‖Z u ω - Z v ω‖ₑ ^ p ∂P ≤ K * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) + α))) :
    ∫⁻ ω, ⨆ (u : Fin n → ℝ) (_ : ‖u‖ ≤ 1), ‖Z u ω - Z 0 ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (3 ^ n * ((1 - (1 / 2 : ℝ) ^ (α / p))⁻¹) ^ p) * K := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hip : (0 : ℝ) ≤ 1 / p := by positivity
  set τ : ℝ := (1 / 2 : ℝ) ^ (α / p) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos hα hp0)
  let D (k : ℕ) (a : Fin n → ℤ) (ω : Ω) : ℝ≥0∞ := ‖Z (dyad k a) ω - Z (parent k a) ω‖ₑ ^ p
  let F (k : ℕ) (ω : Ω) : ℝ≥0∞ := (∑ a ∈ box n k, D k a ω) ^ (1 / p)
  have hD (k : ℕ) (a : Fin n → ℤ) : Measurable (D k a) := by
    have h : Measurable fun ω => edist (Z (dyad k a) ω) (Z (parent k a) ω) :=
      (hZm _).edist (hZm _)
    simp only [edist_eq_enorm_sub] at h
    exact h.pow_const p
  have hF (k : ℕ) : Measurable (F k) :=
    (Finset.measurable_sum _ fun a _ => hD k a).pow_const _
  have hFp (k : ℕ) (ω : Ω) : F k ω ^ p = ∑ a ∈ box n k, D k a ω := by
    simp only [F, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hedge (k : ℕ) (a : Fin n → ℤ) (ha : a ∈ box n k) (ω : Ω) :
      ‖Z (dyad k a) ω - Z (parent k a) ω‖ₑ ≤ F k ω := by
    have h := ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f := fun b => D k b ω) (fun _ _ => zero_le) ha) hip
    simpa only [D, F, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using h
  have hlevel (k : ℕ) : (∫⁻ ω, F k ω ^ p ∂P) ^ (1 / p) ≤
      (ENNReal.ofReal (3 ^ n) * K) ^ (1 / p) * ENNReal.ofReal τ ^ k := by
    have hsum : ∫⁻ ω, F k ω ^ p ∂P ≤
        ENNReal.ofReal (3 ^ n) * K * ENNReal.ofReal (τ ^ k) ^ p := by
      simp only [hFp]
      rw [lintegral_finsetSum _ fun a _ => hD k a]
      refine (Finset.sum_le_card_nsmul _ _ _ fun a ha =>
        hmom k _ _ (dist_dyad_parent_le ha)).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_left (Nat.cast_le.2 (card_box_le n k)) _).trans_eq ?_
      have hreal : (((3 * 2 ^ k) ^ n : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) + α) =
          3 ^ n * (τ ^ k) ^ p := by
        have h2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
        have hτp : τ ^ p = (1 / 2 : ℝ) ^ α := by
          rw [hτ, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hp0.ne']
        have hτk : (τ ^ k) ^ p = ((1 / 2 : ℝ) ^ k) ^ α := by
          rw [← Real.rpow_pow_comm hτ0, hτp, Real.rpow_pow_comm (by norm_num)]
        rw [Real.rpow_add (by positivity), Real.rpow_natCast, hτk]
        push_cast
        rw [← mul_assoc, ← mul_pow, mul_assoc (3 : ℝ), h2, mul_one]
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hτ0 _) hp0.le, mul_left_comm,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hreal,
        ENNReal.ofReal_mul (by positivity)]
      ring
    refine (ENNReal.rpow_le_rpow hsum hip).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_pow hτ0]
  have hpath (ω : Ω) (u : Fin n → ℝ) (hu : ‖u‖ ≤ 1) : ‖Z u ω - Z 0 ω‖ₑ ≤ ∑' k, F k ω := by
    have hpartial (N : ℕ) :
        ‖Z (dyad N (index N u)) ω - Z 0 ω‖ₑ ≤ ∑ k ∈ Finset.range (N + 1), F k ω := by
      induction N with
      | zero => simpa [parent] using hedge 0 _ (index_mem_box 0 hu) ω
      | succ N ih =>
        have h := hedge (N + 1) _ (index_mem_box (N + 1) hu) ω
        rw [parent_index] at h
        rw [Finset.sum_range_succ _ (N + 1), ← sub_add_sub_cancel _ (Z (dyad N (index N u)) ω)]
        exact (enorm_add_le _ _).trans ((add_le_add h ih).trans_eq (add_comm _ _))
    have hlim : Tendsto (fun N => ‖Z (dyad N (index N u)) ω - Z 0 ω‖ₑ) atTop
        (𝓝 ‖Z u ω - Z 0 ω‖ₑ) :=
      ((((hZc ω).tendsto u).comp (tendsto_dyad_index u)).sub_const _).enorm
    exact le_of_tendsto' hlim fun N => (hpartial N).trans (ENNReal.sum_le_tsum _)
  calc ∫⁻ ω, ⨆ (u : Fin n → ℝ) (_ : ‖u‖ ≤ 1), ‖Z u ω - Z 0 ω‖ₑ ^ p ∂P
      ≤ ∫⁻ ω, (∑' k, F k ω) ^ p ∂P := lintegral_mono fun ω =>
        iSup₂_le fun u hu => ENNReal.rpow_le_rpow (hpath ω u hu) hp0.le
    _ ≤ (∑' k, (ENNReal.ofReal (3 ^ n) * K) ^ (1 / p) * ENNReal.ofReal τ ^ k) ^ p :=
        lintegral_tsum_rpow_le hF hp hlevel
    _ = _ := by
        have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ hτ0, ← ENNReal.ofReal_inv_of_pos h1τ,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 h1τ.le) hp0.le,
          ENNReal.ofReal_mul (p := (3 : ℝ) ^ n) (by positivity)]
        ring

/-- **Quantitative Kolmogorov supremum bound.** Let `Y` have continuous paths and satisfy
`E‖Y y - Y z‖^p ≤ M ‖y - z‖^(n+α)` for `y, z` in the closed ball of radius `r` about `x`. Then
`E sup_{y ∈ B(x,r)} ‖Y y - Y x‖^p ≤ C M r^(n+α)`, where `C` depends only on `n`, `p`, `α`. -/
theorem lintegral_iSup_dist_rpow_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {p α : ℝ} (hp : 1 ≤ p)
    (hα : 0 < α) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (Y : EuclideanSpace ℝ (Fin n) → Ω → E) (M : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r → (∀ y, Measurable (Y y)) → (∀ ω, Continuous fun y => Y y ω) →
      (∀ y z, y ∈ Metric.closedBall x r → z ∈ Metric.closedBall x r →
        ∫⁻ ω, ‖Y y ω - Y z ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ ((n : ℝ) + α))) →
      ∫⁻ ω, ⨆ y ∈ Metric.ball x r, ‖Y y ω - Y x ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (C * M * r ^ ((n : ℝ) + α)) := by
  let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L e := ⟨_, PiLp.lipschitzWith_toLp 2 _⟩
  set A : ℝ := 3 ^ n * ((1 - (1 / 2 : ℝ) ^ (α / p))⁻¹) ^ p with hA
  have hq : 0 ≤ (n : ℝ) + α := add_nonneg (Nat.cast_nonneg n) hα.le
  have hτ1 : (1 / 2 : ℝ) ^ (α / p) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos hα (zero_lt_one.trans_le hp))
  have hA0 : 0 ≤ A := mul_nonneg (by positivity)
    (Real.rpow_nonneg (inv_nonneg.2 (sub_pos.2 hτ1).le) _)
  refine ⟨A * (2 * L) ^ ((n : ℝ) + α), fun {Ω} _ P Y M x r hr hYm hYc hmom => ?_⟩
  let ρ (a : EuclideanSpace ℝ (Fin n)) := (r / max r ‖a‖) • a
  let g (u : Fin n → ℝ) := x + ρ (r • e u)
  have hρc : Continuous ρ :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun a => (hr.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hgc : Continuous g :=
    continuous_const.add (hρc.comp (hL.continuous.const_smul r))
  have hg (u : Fin n → ℝ) : g u ∈ Metric.closedBall x r := by
    have h0 : 0 < max r ‖r • e u‖ := hr.trans_le (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le h0.le), div_mul_eq_mul_div, div_le_iff₀ h0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hg0 : g 0 = x := by simp [g, ρ, e]
  have hgdist (u v : Fin n → ℝ) : ‖g u - g v‖ ≤ 2 * L * r * dist u v := by
    rw [add_sub_add_left_eq_sub]
    refine (norm_retract_sub_le hr _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL.dist_le_mul u v) hr.le)
      zero_le_two).trans_eq (by ring)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hcube := lintegral_iSup_cube_le (n := n) (P := P) (Z := fun u => Y (g u)) hp hα
    (fun u => hYm (g u)) (fun ω => (hYc ω).comp hgc)
    (K := ENNReal.ofReal (M' * (2 * L * r) ^ ((n : ℝ) + α))) fun k u v huv => by
      refine (hmom _ _ (hg u) (hg v)).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hM'0 (Real.rpow_nonneg (by positivity) _)),
        mul_assoc M', ← Real.mul_rpow (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (norm_nonneg _) ?_ hq) (Real.rpow_nonneg (norm_nonneg _) _) hM'0)
      exact (hgdist u v).trans (mul_le_mul_of_nonneg_left huv (by positivity))
  rw [← hA, ← ENNReal.ofReal_mul hA0, hg0] at hcube
  have hconst : ENNReal.ofReal (A * (M' * (2 * L * r) ^ ((n : ℝ) + α))) =
      ENNReal.ofReal (A * (2 * L) ^ ((n : ℝ) + α) * M * r ^ ((n : ℝ) + α)) := by
    rw [Real.mul_rpow (by positivity) hr.le]
    rcases le_total 0 M with hM | hM
    · rw [hM', max_eq_left hM]
      congr 1
      ring
    · rw [hM', max_eq_right hM, zero_mul, mul_zero, ENNReal.ofReal_zero, eq_comm,
        ENNReal.ofReal_eq_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hA0 (Real.rpow_nonneg (by positivity) _)) hM) (Real.rpow_nonneg hr.le _)
  refine le_trans (lintegral_mono fun ω => iSup₂_le fun y hy => ?_) (hcube.trans_eq hconst)
  let u : Fin n → ℝ := WithLp.ofLp (r⁻¹ • (y - x))
  have heu : e u = r⁻¹ • (y - x) := WithLp.toLp_ofLp 2 _
  have hyx : ‖y - x‖ ≤ r := (mem_ball_iff_norm.1 hy).le
  have hu : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    refine (PiLp.norm_apply_le (r⁻¹ • (y - x)) i).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
    exact hyx
  have hgu : g u = y := by
    simp only [g, ρ, heu, smul_inv_smul₀ hr.ne', max_eq_left hyx, div_self hr.ne', one_smul,
      add_sub_cancel]
  exact le_iSup₂_of_le u hu (by rw [hgu])

end MatrixChaos.KolmogorovQ
