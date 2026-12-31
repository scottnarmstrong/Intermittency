module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Mass of a slab from the mass of small balls (Step 2 of Theorem 3.1(d), the counting argument)

`sections/07-inviscid.tex:260-262`. If `g ≥ 0` has mass at most `E` on every ball of radius `r ≤ 1/2` about a
point of `D = (-1/2, 1/2)^d` (intersected with `D`), then the mass of `{y ∈ D : |y_k - c| < δ}` is at most
`2(δ + r) E / r^d`: integrate the hypothesis over the thickened slab and use Tonelli. This replaces the count
of the cells of `𝒞_{-j}(D)` meeting a neighbourhood of a face.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The slab `{y ∈ D : |y_k - c| < δ}` of the open cube `D = ball 0 (1/2)`. -/
@[expose] def ivmeasA_slab (d : ℕ) (k : Fin d) (c δ : ℝ) : Set (Fin d → ℝ) :=
  {y | y ∈ ball (0 : Fin d → ℝ) (1 / 2) ∧ |y k - c| < δ}

private theorem ivmeasA_measurableSet_slab (k : Fin d) (c δ : ℝ) :
    MeasurableSet (ivmeasA_slab d k c δ) :=
  measurableSet_ball.inter (measurableSet_lt (f := fun y : Fin d → ℝ ↦ |y k - c|)
    (by fun_prop) measurable_const)

/-- The volume of a slab is at most `2δ`. -/
theorem ivmeasA_volume_slab_le (k : Fin d) (c δ : ℝ) :
    volume (ivmeasA_slab d k c δ) ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : ivmeasA_slab d k c δ ⊆ Set.pi univ fun i ↦
      if i = k then Ioo (c - δ) (c + δ) else Ioo (-1 / 2) (1 / 2) := by
    intro y ⟨hy, hk⟩ i _
    have hyi : |y i| < 1 / 2 := by
      have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 (mem_ball.1 hy) i
      simpa [Real.dist_eq] using this
    by_cases h : i = k
    · subst h; simp only [ite_true, mem_Ioo]; rw [abs_lt] at hk; constructor <;> linarith [hk.1, hk.2]
    · simp only [h, ite_false, mem_Ioo]; rw [abs_lt] at hyi; constructor <;> linarith [hyi.1, hyi.2]
  refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi]
  have hv (i : Fin d) : volume (if i = k then Ioo (c - δ) (c + δ) else Ioo (-1 / 2 : ℝ) (1 / 2)) =
      if i = k then ENNReal.ofReal (2 * δ) else 1 := by
    split_ifs
    · rw [Real.volume_Ioo]; congr 1; ring
    · rw [Real.volume_Ioo]; norm_num
  simp only [hv, Finset.prod_ite_eq', Finset.mem_univ, ite_true, le_refl]

/-- A ball of radius `r ≤ 1/2` about a point of `D` meets `D` in a set of volume at least `r^d`. -/
private theorem ivmeasA_volume_ball_inter {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) {y : Fin d → ℝ}
    (hy : y ∈ ball (0 : Fin d → ℝ) (1 / 2)) :
    ENNReal.ofReal r ^ d ≤ volume (ball y r ∩ ball (0 : Fin d → ℝ) (1 / 2)) := by
  have hy' (i : Fin d) : |y i| < 1 / 2 := by
    have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 (mem_ball.1 hy) i
    simpa [Real.dist_eq] using this
  let a (i : Fin d) : ℝ := if y i ≤ 0 then y i else y i - r
  have hsub : Set.pi univ (fun i ↦ Ioo (a i) (a i + r)) ⊆ ball y r ∩ ball (0 : Fin d → ℝ) (1 / 2) := by
    intro x hx
    simp only [mem_pi, mem_univ, true_implies, mem_Ioo] at hx
    refine ⟨mem_ball.2 ((dist_pi_lt_iff hr).2 fun i ↦ ?_), mem_ball.2 ((dist_pi_lt_iff (by norm_num)).2 fun i ↦ ?_)⟩
    · have := hx i; have h := abs_lt.1 (hy' i); simp only [a] at this; split_ifs at this <;>
        rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith [this.1, this.2]
    · have := hx i; have h := abs_lt.1 (hy' i); simp only [a] at this; split_ifs at this with h0 <;>
        rw [Real.dist_eq, abs_lt, Pi.zero_apply, sub_zero] <;> constructor <;> linarith [this.1, this.2]
  refine le_trans ?_ (measure_mono hsub)
  rw [volume_pi_pi]
  simp [Real.volume_Ioo]

private theorem ivmeasA_lintegral_slab_le_aux {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) {E : ℝ≥0∞}
    (hE : ∀ x ∈ ball (0 : Fin d → ℝ) (1 / 2), ∫⁻ y in ball x r ∩ ball (0 : Fin d → ℝ) (1 / 2), g y ≤ E)
    (k : Fin d) (c : ℝ) (δ : ℝ) :
    ∫⁻ y in ivmeasA_slab d k c δ, g y ≤ ENNReal.ofReal (2 * (δ + r)) * E / ENNReal.ofReal r ^ d := by
  set B : Set (Fin d → ℝ) := ball 0 (1 / 2) with hB
  set S := ivmeasA_slab d k c δ with hS
  set T := ivmeasA_slab d k c (δ + r) with hT
  have hTm : MeasurableSet T := ivmeasA_measurableSet_slab k c _
  have hSm : MeasurableSet S := ivmeasA_measurableSet_slab k c _
  have hTB : T ⊆ B := fun x hx ↦ hx.1
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ :=
    {p | p.1 ∈ T ∧ dist p.2 p.1 < r ∧ p.2 ∈ B}.indicator fun p ↦ g p.2
  have hΦm : Measurable Φ := by
    refine Measurable.indicator (hg.comp measurable_snd) ?_
    refine (measurable_fst hTm).inter ((measurableSet_lt (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ dist p.2 p.1) (by fun_prop)
      measurable_const).inter
      (measurable_snd measurableSet_ball))
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun x y ↦ Φ (x, y)) hΦm.aemeasurable
  -- the inner integral in `y` for fixed `x`
  have hin (x : Fin d → ℝ) : ∫⁻ y, Φ (x, y) = T.indicator (fun x ↦ ∫⁻ y in ball x r ∩ B, g y) x := by
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, ← lintegral_indicator
        ((measurableSet_ball.inter measurableSet_ball) : MeasurableSet (ball x r ∩ B))]
      refine lintegral_congr fun y ↦ ?_
      have hiff : ((x, y) ∈ {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 ∈ T ∧ dist p.2 p.1 < r ∧ p.2 ∈ B}) ↔
          y ∈ ball x r ∩ B := by
        simp [hx, mem_ball, dist_comm]
      by_cases h : y ∈ ball x r ∩ B
      · rw [Set.indicator_of_mem h]; exact Set.indicator_of_mem (hiff.2 h) _
      · rw [Set.indicator_of_notMem h]; exact Set.indicator_of_notMem (mt hiff.1 h) _
    · rw [Set.indicator_of_notMem hx]
      simp [Φ, hx]
  -- a lower bound for the inner integral in `x` for `y ∈ S`
  have hlow (y : Fin d → ℝ) (hy : y ∈ S) :
      g y * ENNReal.ofReal r ^ d ≤ ∫⁻ x, Φ (x, y) := by
    calc g y * ENNReal.ofReal r ^ d ≤ g y * volume (ball y r ∩ B) :=
          by gcongr; exact ivmeasA_volume_ball_inter hr hr2 hy.1
      _ = ∫⁻ x in ball y r ∩ B, g y := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x, Φ (x, y) := by
          rw [← lintegral_indicator ((measurableSet_ball.inter measurableSet_ball) : MeasurableSet (ball y r ∩ B))]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ ball y r ∩ B
          · have hxT : x ∈ T := by
              refine ⟨hx.2, ?_⟩
              have h1 := hy.2
              have h2 : |x k - y k| < r := by
                have := (dist_pi_lt_iff hr).1 (mem_ball.1 hx.1) k
                rwa [Real.dist_eq] at this
              rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
            rw [Set.indicator_of_mem hx]
            have : (x, y) ∈ {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 ∈ T ∧ dist p.2 p.1 < r ∧ p.2 ∈ B} :=
              ⟨hxT, by simpa [dist_comm] using mem_ball.1 hx.1, hy.1⟩
            simp [Φ, Set.indicator_of_mem this]
          · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hmain : ∫⁻ y in S, g y * ENNReal.ofReal r ^ d ≤ E * volume T := by
    calc ∫⁻ y in S, g y * ENNReal.ofReal r ^ d ≤ ∫⁻ y in S, ∫⁻ x, Φ (x, y) :=
          setLIntegral_mono' hSm hlow
      _ ≤ ∫⁻ y, ∫⁻ x, Φ (x, y) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, ∫⁻ y, Φ (x, y) := hswap.symm
      _ = ∫⁻ x, T.indicator (fun x ↦ ∫⁻ y in ball x r ∩ B, g y) x := lintegral_congr hin
      _ ≤ ∫⁻ x, T.indicator (fun _ ↦ E) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ T
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hE x (hTB hx)
          · simp [hx]
      _ = E * volume T := by rw [lintegral_indicator_const hTm]
  have hvol : volume T ≤ ENNReal.ofReal (2 * (δ + r)) := ivmeasA_volume_slab_le k c _
  have hrd : ENNReal.ofReal r ^ d ≠ 0 := pow_ne_zero _ (by simpa using hr)
  have hrt : ENNReal.ofReal r ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hrd) (Or.inl hrt), ← lintegral_mul_const' _ _ hrt]
  exact hmain.trans (by rw [mul_comm]; gcongr)

/-- **The mass of a slab** (Step 2, 07:260-262): if `∫_{B(x,r) ∩ D} g ≤ E` for every `x ∈ D`, `r ≤ 1/2`, then
`∫_{slab} g ≤ 2(δ + r) E / r^d`. -/
theorem ivmeasA_lintegral_slab_le {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (ball (0 : Fin d → ℝ) (1 / 2)))) {r : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) {E : ℝ≥0∞}
    (hE : ∀ x ∈ ball (0 : Fin d → ℝ) (1 / 2), ∫⁻ y in ball x r ∩ ball (0 : Fin d → ℝ) (1 / 2), g y ≤ E)
    (k : Fin d) (c δ : ℝ) :
    ∫⁻ y in ivmeasA_slab d k c δ, g y ≤ ENNReal.ofReal (2 * (δ + r)) * E / ENNReal.ofReal r ^ d := by
  have hg' : AEMeasurable ((ball (0 : Fin d → ℝ) (1 / 2)).indicator g) volume :=
    (aemeasurable_indicator_iff measurableSet_ball).2 hg
  have h (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) (hsB : s ⊆ ball (0 : Fin d → ℝ) (1 / 2)) :
      ∫⁻ y in s, g y = ∫⁻ y in s, hg'.mk _ y := by
    rw [← lintegral_congr_ae (ae_restrict_of_ae hg'.ae_eq_mk)]
    exact setLIntegral_congr_fun hs fun y hy ↦ (Set.indicator_of_mem (hsB hy) g).symm
  rw [h _ (ivmeasA_measurableSet_slab k c δ) fun y hy ↦ hy.1]
  refine ivmeasA_lintegral_slab_le_aux hg'.measurable_mk hr hr2 (fun x hx ↦ ?_) k c δ
  rw [← h _ (measurableSet_ball.inter measurableSet_ball) inter_subset_right]
  exact hE x hx

/-- The part of `D̄` within `δ` of the boundary of the sup-ball `Q = B(c, r)`: `N_δ(∂Q)` of Step 2
(its trace on `D` is all that matters for the measures, which are carried by `D`). -/
@[expose] def ivmeasA_nbhd (c : Fin d → ℝ) (r δ : ℝ) : Set (Fin d → ℝ) :=
  Metric.thickening δ (frontier (ball c r))

/-- `N_δ(∂Q)` is covered by the `2d` slabs around the hyperplanes through the faces of `Q`. -/
theorem ivmeasA_nbhd_subset {c : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    ivmeasA_nbhd c r δ ∩ ball (0 : Fin d → ℝ) (1 / 2) ⊆
      ⋃ p : Fin d × Bool, ivmeasA_slab d p.1 (c p.1 + if p.2 then r else -r) δ := by
  rintro y ⟨hy, hyB⟩
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
  have hzs : dist z c = r := by
    have := frontier_ball_subset_sphere hz
    rwa [mem_sphere] at this
  obtain ⟨⟨k, hk⟩, -⟩ := (dist_pi_eq_iff hr).1 hzs
  rw [Real.dist_eq] at hk
  have hyk : |y k - z k| < δ := by
    have := (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hyz)).1 hyz k
    rwa [Real.dist_eq] at this
  refine mem_iUnion.2 ⟨(k, decide (0 ≤ z k - c k)), hyB, ?_⟩
  by_cases h : 0 ≤ z k - c k
  · rw [abs_of_nonneg h] at hk
    simp only [h, decide_true, ite_true]
    have : y k - (c k + r) = y k - z k := by linarith
    rw [this]; exact hyk
  · rw [abs_of_neg (not_le.1 h)] at hk
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have : y k - (c k + -r) = y k - z k := by linarith
    rw [this]; exact hyk

/-- **Step 2 of Theorem 3.1(d), deterministic form**: if `∫_{B(x,ρ/2) ∩ D} g ≤ E` for all `x ∈ D` then the
mass near the boundary of any sup-ball `Q` is at most `6 d 2^d ρ^{-(d-1)} E` for `δ ≤ ρ ≤ 1`. -/
theorem ivmeasA_nbhd_lintegral_le [NeZero d] {g : (Fin d → ℝ) → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (ball (0 : Fin d → ℝ) (1 / 2))))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {E : ℝ≥0∞}
    (hE : ∀ x ∈ ball (0 : Fin d → ℝ) (1 / 2), ∫⁻ y in ball x (ρ / 2) ∩ ball (0 : Fin d → ℝ) (1 / 2), g y ≤ E)
    {c : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : δ ≤ ρ) :
    ∫⁻ y in ivmeasA_nbhd c r δ ∩ ball (0 : Fin d → ℝ) (1 / 2), g y ≤
      ENNReal.ofReal (6 * d * 2 ^ d / ρ ^ (d - 1)) * E := by
  have hρ2 : 0 < ρ / 2 := by positivity
  have hslab (p : Fin d × Bool) :
      ∫⁻ y in ivmeasA_slab d p.1 (c p.1 + if p.2 then r else -r) δ, g y ≤
        ENNReal.ofReal (3 * 2 ^ d / ρ ^ (d - 1)) * E := by
    refine (ivmeasA_lintegral_slab_le hg hρ2 (by linarith) hE _ _ _).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
    rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_pow hρ2.le,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) E
    subst hn
    rw [Nat.add_sub_cancel, div_pow, inv_div]
    calc 2 * (δ + ρ / 2) * (2 ^ (n + 1) / ρ ^ (n + 1)) ≤ 3 * ρ * (2 ^ (n + 1) / ρ ^ (n + 1)) := 
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3 * 2 ^ (n + 1) / ρ ^ n := by field_simp; ring
  calc ∫⁻ y in ivmeasA_nbhd c r δ ∩ ball (0 : Fin d → ℝ) (1 / 2), g y
      ≤ ∫⁻ y in ⋃ p : Fin d × Bool, ivmeasA_slab d p.1 (c p.1 + if p.2 then r else -r) δ, g y :=
        lintegral_mono_set (ivmeasA_nbhd_subset hr δ)
    _ ≤ ∑' p : Fin d × Bool, ∫⁻ y in ivmeasA_slab d p.1 (c p.1 + if p.2 then r else -r) δ, g y :=
        lintegral_iUnion_le _ _
    _ ≤ ∑ p : Fin d × Bool, ENNReal.ofReal (3 * 2 ^ d / ρ ^ (d - 1)) * E := by
        rw [tsum_fintype]; exact Finset.sum_le_sum fun p _ ↦ hslab p
    _ = ENNReal.ofReal (6 * d * 2 ^ d / ρ ^ (d - 1)) * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [show (6 * d * 2 ^ d / ρ ^ (d - 1) : ℝ) = (d * 2 : ℕ) * (3 * 2 ^ d / ρ ^ (d - 1)) by
          push_cast; ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end IntermittentField
