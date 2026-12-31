module

public import AnomalousScaling.Prelim.HomogDet.Besov
public import AnomalousScaling.Frozen.Defs.cube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Pi
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Face bubbles: a smooth profile, its translates and its averages over grid cubes

`faceHat` (τ) and `faceBump` (β) are smooth profiles; `faceBubble ℓ a s lo` is the tensor bubble of the
face `{x a = s}` of a grid cell of mesh `ℓ`. Main results: `volumeAverage_faceBubble_update` (its
face average over a grid cube), `faceBubble_sum_le` and `exists_faceBubble_fderiv_sum_le` (overlap
bounds, by factorization over the grid translates).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Set
open scoped ContDiff

namespace IntermittentField

noncomputable section

/-- The profile `τ`: smooth, `τ(0) = 1`, `τ(k) = 0` for `k ∈ ℤ∖{0}`, supported in `(-1, 1)`. -/
@[expose] def faceHat : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 + t) - Real.smoothTransition t

/-- The profile `β`: smooth, supported in `(0, 1)`, with `∫₀¹ β = 1`. -/
@[expose] def faceBump : ℝ → ℝ := fun t ↦ 4 * faceHat (4 * t - 2)

theorem contDiff_faceHat : ContDiff ℝ ∞ faceHat :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).sub
    Real.smoothTransition.contDiff

theorem faceHat_zero : faceHat 0 = 1 := by simp [faceHat]

theorem faceHat_eq_zero_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) : faceHat t = 0 := by
  rcases le_abs'.1 h with h | h
  · simp [faceHat, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : 1 + t ≤ 0)]
  · simp [faceHat, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + t)]

theorem faceHat_int {k : ℤ} (hk : k ≠ 0) : faceHat k = 0 :=
  faceHat_eq_zero_of_one_le_abs (by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk)

theorem faceHat_nonneg (t : ℝ) : 0 ≤ faceHat t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem faceHat_le_one (t : ℝ) : faceHat t ≤ 1 := by
  unfold faceHat
  linarith [Real.smoothTransition.le_one (1 + t), Real.smoothTransition.nonneg t]

theorem contDiff_faceBump : ContDiff ℝ ∞ faceBump :=
  contDiff_const.mul (contDiff_faceHat.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem faceBump_nonneg (t : ℝ) : 0 ≤ faceBump t := by
  unfold faceBump; linarith [faceHat_nonneg (4 * t - 2)]

theorem faceBump_le_four (t : ℝ) : faceBump t ≤ 4 := by
  unfold faceBump; linarith [faceHat_le_one (4 * t - 2)]

theorem faceBump_eq_zero_of_not_mem_Ioo {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) : faceBump t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  unfold faceBump
  rw [faceHat_eq_zero_of_one_le_abs (by rcases h with h | h <;> rw [le_abs'] <;> [left; right] <;> linarith),
    mul_zero]

theorem faceBump_int (k : ℤ) : faceBump k = 0 := by
  refine faceBump_eq_zero_of_not_mem_Ioo fun h ↦ ?_
  have h0 : (0 : ℤ) < k := by exact_mod_cast h.1
  have h1 : k < (1 : ℤ) := by exact_mod_cast h.2
  omega

theorem integral_faceBump (k : ℤ) :
    ∫ t in (k : ℝ)..k + 1, faceBump t = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    have : ∫ t in (0:ℝ)..1, faceBump t = ∫ t in (-2:ℝ)..2, faceHat t := by
      simp only [faceBump, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_mul_sub (fun t ↦ faceHat t) (by norm_num) (2:ℝ)]
      norm_num
      ring
    simp only [Int.cast_zero, zero_add]
    rw [this]
    have h1 : ∫ t in (-2:ℝ)..2, faceHat t =
        (∫ t in (-1:ℝ)..3, Real.smoothTransition t) - ∫ t in (-2:ℝ)..2, Real.smoothTransition t := by
      unfold faceHat
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_comp_add_left
        (fun t ↦ Real.smoothTransition t) (1:ℝ)]
      · norm_num
      · exact (Real.smoothTransition.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
      · exact Real.smoothTransition.continuous.intervalIntegrable _ _
    have hc := Real.smoothTransition.continuous
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 2)
      (hc.intervalIntegrable 2 3), ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-2) (-1)) (hc.intervalIntegrable (-1) 2)]
    have e1 : ∫ t in (2:ℝ)..3, Real.smoothTransition t = 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1:ℝ))
        (fun t ht ↦ Real.smoothTransition.one_of_one_le (by
          rw [uIcc_of_le (by norm_num)] at ht; linarith [ht.1]))]
      norm_num
    have e2 : ∫ t in (-2:ℝ)..-1, Real.smoothTransition t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ))
        (fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by
          rw [uIcc_of_le (by norm_num)] at ht; linarith [ht.2]))]
      simp
    rw [e1, e2]; ring
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun t ht ↦ ?_)]
    · simp
    · rw [uIcc_of_le (by linarith)] at ht
      refine faceBump_eq_zero_of_not_mem_Ioo fun h ↦ ?_
      have : (k : ℝ) < 1 := by linarith [h.2, ht.1]
      have : (0 : ℝ) < k + 1 := by linarith [h.1, ht.2]
      have h1 : k < (1 : ℤ) := by exact_mod_cast ‹(k:ℝ) < 1›
      have h2 : (-1 : ℤ) < k := by
        have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        exact_mod_cast this
      omega

/-- A function bounded by `B` whose nonvanishing translates `k` lie in `P t` has translate sums
`≤ #P · B`. -/
private theorem sum_abs_comp_sub_le {g : ℝ → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B)
    {P : ℝ → Finset ℤ} (hP : ∀ t (k : ℤ), g (t - k) ≠ 0 → k ∈ P t) (T : Finset ℤ) (t : ℝ) :
    ∑ k ∈ T, |g (t - k)| ≤ (P t).card * B := by
  classical
  calc ∑ k ∈ T, |g (t - k)| = ∑ k ∈ T ∩ P t, |g (t - k)| := by
        refine (Finset.sum_subset Finset.inter_subset_left fun k hk hk' ↦ ?_).symm
        by_contra h
        exact hk' (Finset.mem_inter.2 ⟨hk, hP t k (fun h0 ↦ h (by simp [h0]))⟩)
    _ ≤ ∑ k ∈ P t, B := (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ abs_nonneg _).trans (Finset.sum_le_sum fun k _ ↦ hB _)
    _ = (P t).card * B := by simp

theorem sum_faceHat_le (T : Finset ℤ) (t : ℝ) : ∑ k ∈ T, |faceHat (t - k)| ≤ 2 := by
  have := sum_abs_comp_sub_le (g := faceHat) (B := 1) (P := fun t ↦ {⌊t⌋, ⌊t⌋ + 1})
    (fun t ↦ by rw [abs_of_nonneg (faceHat_nonneg t)]; exact faceHat_le_one t)
    (fun t k hk ↦ ?_) T t
  · refine this.trans ?_
    simp
  · have h : |t - k| < 1 := by
      by_contra h; exact hk (faceHat_eq_zero_of_one_le_abs (not_lt.1 h))
    rw [abs_lt] at h
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    have : (⌊t⌋ : ℝ) - 1 < k := by linarith
    have : (k : ℝ) < ⌊t⌋ + 2 := by linarith
    have h3 : ⌊t⌋ - 1 < k := by exact_mod_cast ‹(⌊t⌋ : ℝ) - 1 < k›
    have h4 : k < ⌊t⌋ + 2 := by exact_mod_cast this
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem sum_faceBump_le (T : Finset ℤ) (t : ℝ) : ∑ k ∈ T, |faceBump (t - k)| ≤ 4 := by
  have := sum_abs_comp_sub_le (g := faceBump) (B := 4) (P := fun t ↦ {⌊t⌋})
    (fun t ↦ by rw [abs_of_nonneg (faceBump_nonneg t)]; exact faceBump_le_four t)
    (fun t k hk ↦ ?_) T t
  · simpa using this
  · have h : t - k ∈ Ioo (0:ℝ) 1 := by
      by_contra h; exact hk (faceBump_eq_zero_of_not_mem_Ioo h)
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    have h3 : ⌊t⌋ - 1 < k := by
      have : (⌊t⌋ : ℝ) - 1 < k := by linarith [h.2]
      exact_mod_cast this
    have h4 : k < ⌊t⌋ + 1 := by
      have : (k : ℝ) < ⌊t⌋ + 1 := by linarith [h.1]
      exact_mod_cast this
    simp only [Finset.mem_singleton]; omega

/-- Factorization of a sum of products over distinct integer translates. -/
private theorem sum_prod_translate_le {d : ℕ} {ι : Type*} (S : Finset ι) (z : ι → Fin d → ℤ)
    (hz : Set.InjOn z S) (φ : Fin d → ℝ → ℝ) (B : Fin d → ℝ) (h0 : ∀ b t, 0 ≤ φ b t)
    (hB : ∀ b t (T : Finset ℤ), ∑ k ∈ T, φ b (t - k) ≤ B b) (t : Fin d → ℝ) :
    ∑ i ∈ S, ∏ b, φ b (t b - z i b) ≤ ∏ b, B b := by
  classical
  calc ∑ i ∈ S, ∏ b, φ b (t b - z i b) = ∑ w ∈ S.image z, ∏ b, φ b (t b - w b) :=
        (Finset.sum_image (f := fun w ↦ ∏ b, φ b (t b - w b)) hz).symm
    _ ≤ ∑ w ∈ Fintype.piFinset (fun b ↦ (S.image z).image (· b)), ∏ b, φ b (t b - w b) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ Fintype.mem_piFinset.2 fun b ↦
          Finset.mem_image_of_mem _ hw) fun _ _ _ ↦ Finset.prod_nonneg fun b _ ↦ h0 _ _
    _ = ∏ b, ∑ k ∈ (S.image z).image (· b), φ b (t b - k) := (Finset.prod_univ_sum (fun b ↦ (S.image z).image (· b)) fun b k ↦ φ b (t b - k)).symm
    _ ≤ ∏ b, B b := Finset.prod_le_prod₀ (fun b _ ↦ Finset.sum_nonneg fun k _ ↦ h0 _ _)
        fun b _ ↦ hB b _ _

/-- Fubini over the cube `c + □_n`: the average of a product of one-variable functions is the
product of the one-dimensional averages. -/
theorem volumeAverage_cube_prod {d : ℕ} (c : Vec d) (n : ℤ) (g : Fin d → ℝ → ℝ) :
    volumeAverage (cube c n) (fun x ↦ ∏ b, g b (x b)) =
      ∏ b, ((3 : ℝ) ^ n)⁻¹ * ∫ t in (c b - (3 : ℝ) ^ n / 2)..(c b + (3 : ℝ) ^ n / 2), g b t := by
  have hl : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  unfold volumeAverage
  rw [TwoLevel.chain_cube_eq_pi, Real.volume_pi_Ioo_toReal (fun i ↦ by linarith), volume_pi,
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun b t ↦ g b t)]
  simp only [add_sub_sub_cancel, ← Finset.prod_inv_distrib, ←
    Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  congr 2; ring

/-- The bubble of the face `{x a = s}` of the grid cell `∏_{b≠a} [lo b, lo b + ℓ]`:
`τ((x a - s)/ℓ) ∏_{b≠a} β((x b - lo b)/ℓ)`. -/
@[expose] def faceBubble {d : ℕ} (ℓ : ℝ) (a : Fin d) (s : ℝ) (lo : Vec d) : Vec d → ℝ :=
  fun x ↦ faceHat ((x a - s) / ℓ) * ∏ b ∈ Finset.univ.erase a, faceBump ((x b - lo b) / ℓ)

theorem contDiff_faceBubble {d : ℕ} (ℓ : ℝ) (a : Fin d) (s : ℝ) (lo : Vec d) :
    ContDiff ℝ ∞ (faceBubble ℓ a s lo) := by
  refine (contDiff_faceHat.comp (((contDiff_apply ℝ ℝ a).sub contDiff_const).div_const ℓ)).mul
    (contDiff_prod fun b _ ↦ contDiff_faceBump.comp
      (((contDiff_apply ℝ ℝ b).sub contDiff_const).div_const ℓ))

/-- The average over a grid interval of a translated bump. -/
private theorem avg_faceBump {ℓ c lo : ℝ} (hℓ : 0 < ℓ) {m m' : ℤ} (hc : c = m * ℓ)
    (hlo : lo = (m' + 1 / 2) * ℓ) :
    ℓ⁻¹ * ∫ t in (c - ℓ / 2)..(c + ℓ / 2), faceBump ((t - lo) / ℓ) =
      if lo = c - ℓ / 2 then 1 else 0 := by
  have h1 : ∀ t, (t - lo) / ℓ = t / ℓ - lo / ℓ := fun t ↦ sub_div _ _ _
  simp only [h1]
  rw [intervalIntegral.integral_comp_div_sub (fun t ↦ faceBump t) hℓ.ne' (lo / ℓ)]
  have e1 : (c - ℓ / 2) / ℓ - lo / ℓ = ((m - m' - 1 : ℤ) : ℝ) := by
    subst hc hlo; push_cast; field_simp; ring
  have e2 : (c + ℓ / 2) / ℓ - lo / ℓ = ((m - m' - 1 : ℤ) : ℝ) + 1 := by
    subst hc hlo; push_cast; field_simp; ring
  rw [e1, e2, integral_faceBump, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have : lo = c - ℓ / 2 ↔ m - m' - 1 = 0 := by
    subst hc hlo
    constructor
    · intro h
      have : (m' : ℝ) = m - 1 := by nlinarith
      have : m' = m - 1 := by exact_mod_cast this
      omega
    · intro h
      have : (m' : ℝ) = m - 1 := by
        have : m' = m - 1 := by omega
        exact_mod_cast this
      rw [this]; ring
  simp only [this]

/-- **The face-bubble average.** On a grid cube `c + □_n` (`3^n = ℓ`, faces on `ℓ(ℤ + 1/2)`), the
average of the bubble of the face `(a, s, lo)`, with coordinate `a'` frozen at the grid plane `s'`,
is `1` for the cell's own face in direction `a` at `s` and `0` otherwise. -/
theorem volumeAverage_faceBubble_update {d : ℕ} {ℓ : ℝ} {n : ℤ} (hℓ : (3 : ℝ) ^ n = ℓ)
    {c : Vec d} (hc : ∀ b, ∃ m : ℤ, c b = m * ℓ) (a a' : Fin d) {s s' : ℝ}
    (hs : ∃ m : ℤ, s = (m + 1 / 2) * ℓ) (hs' : ∃ m : ℤ, s' = (m + 1 / 2) * ℓ) {lo : Vec d}
    (hlo : ∀ b, ∃ m : ℤ, lo b = (m + 1 / 2) * ℓ) :
    volumeAverage (cube c n) (fun x ↦ faceBubble ℓ a s lo (Function.update x a' s')) =
      if a' = a ∧ s' = s ∧ ∀ b, b ≠ a → lo b = c b - ℓ / 2 then 1 else 0 := by
  classical
  have hpos : 0 < ℓ := hℓ ▸ by positivity
  by_cases ha : a' = a
  · subst ha
    set g : Fin d → ℝ → ℝ := fun b t ↦
      if b = a' then faceHat ((s' - s) / ℓ) else faceBump ((t - lo b) / ℓ) with hg
    have hfun : (fun x ↦ faceBubble ℓ a' s lo (Function.update x a' s')) =
        fun x ↦ ∏ b, g b (x b) := by
      funext x
      rw [faceBubble, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a'), hg]
      simp only [Function.update_self, ite_true]
      congr 1
      exact Finset.prod_congr rfl fun b hb ↦ by
        simp [Finset.ne_of_mem_erase hb]
    rw [hfun, volumeAverage_cube_prod]
    have hF : ∀ b, ((3 : ℝ) ^ n)⁻¹ * ∫ t in (c b - (3 : ℝ) ^ n / 2)..(c b + (3 : ℝ) ^ n / 2), g b t
        = if b = a' then (if s' = s then 1 else 0)
          else if lo b = c b - ℓ / 2 then 1 else 0 := by
      intro b
      rw [hℓ]
      by_cases hb : b = a'
      · subst hb
        obtain ⟨m, rfl⟩ := hs
        obtain ⟨m', rfl⟩ := hs'
        simp only [hg, ite_true, intervalIntegral.integral_const, smul_eq_mul]
        have : (c b + ℓ / 2 - (c b - ℓ / 2)) = ℓ := by ring
        rw [this, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        by_cases hmm : m' = m
        · subst hmm; simp [faceHat_zero]
        · have : ((m' + 1 / 2) * ℓ - (m + 1 / 2) * ℓ) / ℓ = ((m' - m : ℤ) : ℝ) := by
            push_cast; field_simp; ring
          rw [this, faceHat_int (by omega)]
          have : (m' : ℝ) + 1 / 2 ≠ m + 1 / 2 := by
            intro h; apply hmm; exact_mod_cast (by linarith : (m' : ℝ) = m)
          simp [mul_left_inj' hpos.ne', hmm]
      · simp only [hg, hb, ite_false]
        obtain ⟨m, hm⟩ := hc b
        obtain ⟨m', hm'⟩ := hlo b
        exact avg_faceBump hpos hm hm'
    simp only [hF]
    simp only [true_and]
    by_cases hcond : s' = s ∧ ∀ b, b ≠ a' → lo b = c b - ℓ / 2
    · rw [show (if s' = s ∧ ∀ b, b ≠ a' → lo b = c b - ℓ / 2 then (1 : ℝ) else 0) = 1 by simpa [hcond.1] using hcond.2]
      exact Finset.prod_eq_one fun b _ ↦ by
        by_cases hb : b = a'
        · simp [hb, hcond.1]
        · simp [hb, hcond.2 b hb]
    · rw [show (if s' = s ∧ ∀ b, b ≠ a' → lo b = c b - ℓ / 2 then (1 : ℝ) else 0) = 0 by simp [hcond]]
      by_cases h1 : s' = s
      · obtain ⟨b, hb, hb'⟩ : ∃ b, b ≠ a' ∧ lo b ≠ c b - ℓ / 2 := by
          by_contra h; push Not at h; exact hcond ⟨h1, h⟩
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, hb'])
      · exact Finset.prod_eq_zero (Finset.mem_univ a') (by simp [h1])
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h.1 ha)]
    have : (fun x ↦ faceBubble ℓ a s lo (Function.update x a' s')) = fun _ ↦ 0 := by
      funext x
      obtain ⟨m, hm⟩ := hs'
      obtain ⟨m', hm'⟩ := hlo a'
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := a') (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩) ?_)
      have : (Function.update x a' s' a' - lo a') / ℓ = ((m - m' - 1 : ℤ) + 1 : ℝ) := by
        rw [Function.update_self, hm, hm']; push_cast; field_simp; ring
      rw [this]
      simpa using faceBump_int (m - m')
    rw [this]; simp [volumeAverage]

/-- The one-variable profile of the bubble of a face in direction `a`, coordinate `b`. -/
private def faceProf {d : ℕ} (a : Fin d) (b : Fin d) : ℝ → ℝ :=
  if b = a then faceHat else faceBump

private theorem faceBubble_eq_prod {d : ℕ} (ℓ : ℝ) (a : Fin d) (s : ℝ) (lo x : Vec d) :
    faceBubble ℓ a s lo x = ∏ b, faceProf a b ((x b - Function.update lo a s b) / ℓ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), faceBubble]
  simp only [faceProf, Function.update_self, ite_true]
  congr 1
  exact Finset.prod_congr rfl fun b hb ↦ by
    simp [Finset.ne_of_mem_erase hb]

private theorem grid_arg {ℓ o : ℝ} (hℓ : 0 < ℓ) {m : ℤ} (ho : o = (m + 1 / 2) * ℓ) (y : ℝ) :
    (y - o) / ℓ = (y / ℓ - 1 / 2) - (⌊o / ℓ⌋ : ℤ) := by
  have : ⌊o / ℓ⌋ = m := by
    rw [Int.floor_eq_iff, ho, mul_div_cancel_right₀ _ hℓ.ne']
    constructor <;> linarith
  rw [this, ho]; field_simp; ring

/-- The sum over a fiber `{a i = a₀}` of a family of grid faces of a product of nonnegative
profiles with bounded translate sums is bounded by the product of the bounds. -/
private theorem fiber_sum_le {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {ι : Type*} (S : Finset ι)
    (a : ι → Fin d) (s : ι → ℝ) (lo : ι → Vec d) (hs : ∀ i ∈ S, ∃ m : ℤ, s i = (m + 1 / 2) * ℓ)
    (hlo : ∀ i ∈ S, ∀ b, ∃ m : ℤ, lo i b = (m + 1 / 2) * ℓ)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, a i = a j → s i = s j → (∀ b, b ≠ a i → lo i b = lo j b) → i = j)
    (a₀ : Fin d) (φ : Fin d → ℝ → ℝ) (B : Fin d → ℝ) (h0 : ∀ b t, 0 ≤ φ b t)
    (hB : ∀ b t (T : Finset ℤ), ∑ k ∈ T, φ b (t - k) ≤ B b) (x : Vec d) :
    ∑ i ∈ S.filter (fun i ↦ a i = a₀),
      ∏ b, φ b ((x b - Function.update (lo i) (a i) (s i) b) / ℓ) ≤ ∏ b, B b := by
  classical
  have hgrid : ∀ i ∈ S, ∀ b, ∃ m : ℤ, Function.update (lo i) (a i) (s i) b = (m + 1 / 2) * ℓ := by
    intro i hi b
    by_cases hb : b = a i
    · subst hb; simpa using hs i hi
    · simpa [Function.update_of_ne hb] using hlo i hi b
  set z : ι → Fin d → ℤ := fun i b ↦ ⌊Function.update (lo i) (a i) (s i) b / ℓ⌋ with hz
  have hrw : ∀ i ∈ S.filter (fun i ↦ a i = a₀), ∏ b, φ b ((x b - Function.update (lo i) (a i) (s i) b) / ℓ)
      = ∏ b, φ b ((fun b ↦ x b / ℓ - 1 / 2) b - z i b) := fun i hi ↦
    Finset.prod_congr rfl fun b _ ↦ by
      rw [grid_arg hℓ (hgrid i (Finset.mem_filter.1 hi).1 b).choose_spec]
  rw [Finset.sum_congr rfl hrw]
  refine sum_prod_translate_le _ z (fun i hi j hj hij ↦ ?_) φ B h0 hB _
  obtain ⟨hi, hia⟩ := Finset.mem_filter.1 hi
  obtain ⟨hj, hja⟩ := Finset.mem_filter.1 hj
  have hO : ∀ b, Function.update (lo i) (a i) (s i) b = Function.update (lo j) (a j) (s j) b := by
    intro b
    obtain ⟨m, hm⟩ := hgrid i hi b
    obtain ⟨m', hm'⟩ := hgrid j hj b
    have := congrFun hij b
    simp only [hz] at this
    rw [hm, hm', mul_div_cancel_right₀ _ hℓ.ne', mul_div_cancel_right₀ _ hℓ.ne'] at this
    have e1 : ⌊(m : ℝ) + 1 / 2⌋ = m := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have e2 : ⌊(m' : ℝ) + 1 / 2⌋ = m' := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [e1, e2] at this
    rw [hm, hm', this]
  have haij : a i = a j := hia.trans hja.symm
  refine hinj i hi j hj haij ?_ fun b hb ↦ ?_
  · simpa [haij] using hO (a j)
  · simpa [Function.update_of_ne hb, Function.update_of_ne (haij ▸ hb)] using hO b

/-- **Overlap bound.** For any finite family of distinct grid faces, the bubbles overlap at most
`2d · 4^{d-1}` times (`4 = ‖faceBump‖_∞`). -/
theorem faceBubble_sum_le {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {ι : Type*} (S : Finset ι)
    (a : ι → Fin d) (s : ι → ℝ) (lo : ι → Vec d) (hs : ∀ i ∈ S, ∃ m : ℤ, s i = (m + 1 / 2) * ℓ)
    (hlo : ∀ i ∈ S, ∀ b, ∃ m : ℤ, lo i b = (m + 1 / 2) * ℓ)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, a i = a j → s i = s j → (∀ b, b ≠ a i → lo i b = lo j b) → i = j)
    (x : Vec d) : ∑ i ∈ S, |faceBubble ℓ (a i) (s i) (lo i) x| ≤ d * (2 * 4 ^ (d - 1)) := by
  classical
  rw [← Finset.sum_fiberwise S a]
  refine (Finset.sum_le_card_nsmul _ _ (2 * 4 ^ (d - 1)) fun a₀ _ ↦ ?_).trans (by simp)
  have hB : ∀ b t (T : Finset ℤ), ∑ k ∈ T, |faceProf a₀ b (t - k)| ≤ if b = a₀ then 2 else 4 := by
    intro b t T
    by_cases hb : b = a₀
    · simpa [faceProf, hb] using sum_faceHat_le T t
    · simpa [faceProf, hb] using sum_faceBump_le T t
  have := fiber_sum_le hℓ S a s lo hs hlo hinj a₀ (fun b t ↦ |faceProf a₀ b t|) _
    (fun _ _ ↦ abs_nonneg _) hB x
  calc _ = ∑ i ∈ S.filter (fun i ↦ a i = a₀),
        ∏ b, |faceProf a₀ b ((x b - Function.update (lo i) (a i) (s i) b) / ℓ)| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [faceBubble_eq_prod, Finset.abs_prod, (Finset.mem_filter.1 hi).2]
    _ ≤ _ := this
    _ = 2 * 4 ^ (d - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
        rw [Finset.prod_congr rfl (g := fun _ ↦ (4 : ℝ))
          fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]]
        simp [Finset.card_erase_of_mem]

/-- The one-variable profiles of the derivative of a bubble (derivative in coordinate `c`). -/
private def faceProfD {d : ℕ} (a c b : Fin d) (t : ℝ) : ℝ :=
  if b = c then |deriv (faceProf a b) t| else |faceProf a b t|

private theorem contDiff_faceProf {d : ℕ} (a b : Fin d) : ContDiff ℝ ∞ (faceProf a b) := by
  unfold faceProf; split_ifs
  exacts [contDiff_faceHat, contDiff_faceBump]

private theorem faceProf_eq_zero {d : ℕ} (a b : Fin d) {t : ℝ} (ht : 1 < |t|) : faceProf a b t = 0 := by
  unfold faceProf; split_ifs
  · exact faceHat_eq_zero_of_one_le_abs ht.le
  · exact faceBump_eq_zero_of_not_mem_Ioo fun h ↦ by
      rw [abs_of_pos h.1] at ht; linarith [h.2]

private theorem deriv_faceProf_eq_zero {d : ℕ} (a b : Fin d) {t : ℝ} (ht : 1 < |t|) :
    deriv (faceProf a b) t = 0 := by
  have : faceProf a b =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
    exact faceProf_eq_zero a b hu
  rw [this.deriv_eq]; simp

private theorem exists_abs_deriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ t, 1 < |t| → g t = 0) : ∃ D : ℝ, ∀ u, |deriv g u| ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, fun u ↦ ?_⟩
  by_cases hu : 1 < |u|
  · have : g =ᶠ[nhds u] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv using h0 v hv
    simp [this.deriv_eq]
  · exact (hC u (mem_Icc.2 (abs_le.1 (not_lt.1 hu)))).trans (le_max_left _ _)

private theorem sum_faceProfD_le {d : ℕ} : ∃ K : ℝ, ∀ (a c b : Fin d) (T : Finset ℤ) (t : ℝ),
    ∑ k ∈ T, faceProfD a c b (t - k) ≤ K := by
  obtain ⟨D1, hD1⟩ := exists_abs_deriv_le contDiff_faceHat
    fun t ht ↦ faceHat_eq_zero_of_one_le_abs ht.le
  obtain ⟨D2, hD2⟩ := exists_abs_deriv_le contDiff_faceBump fun t ht ↦
    faceBump_eq_zero_of_not_mem_Ioo fun h ↦ by rw [abs_of_pos h.1] at ht; linarith [h.2]
  have hD : ∀ (a b : Fin d) u, |deriv (faceProf a b) u| ≤ max D1 D2 := by
    intro a b u; unfold faceProf; split_ifs
    exacts [(hD1 u).trans (le_max_left _ _), (hD2 u).trans (le_max_right _ _)]
  have hD0 : 0 ≤ max D1 D2 := (abs_nonneg _).trans ((hD1 0).trans (le_max_left _ _))
  refine ⟨3 * max D1 D2 + 4, fun a c b T t ↦ ?_⟩
  unfold faceProfD
  split_ifs
  · have := sum_abs_comp_sub_le (g := deriv (faceProf a b)) (hD a b)
      (P := fun t ↦ {⌊t⌋ - 1, ⌊t⌋, ⌊t⌋ + 1}) (fun t k hk ↦ ?_) T t
    · refine this.trans ?_
      have : (({⌊t⌋ - 1, ⌊t⌋, ⌊t⌋ + 1} : Finset ℤ).card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_three)
      nlinarith
    · have h : |t - k| ≤ 1 := by
        by_contra h; exact hk (deriv_faceProf_eq_zero a b (not_le.1 h))
      rw [abs_le] at h
      have h1 := Int.floor_le t
      have h2 := Int.lt_floor_add_one t
      have h3 : ⌊t⌋ - 1 ≤ k := by
        have : (⌊t⌋ : ℝ) - 1 ≤ k := by linarith
        exact_mod_cast this
      have h4 : k < ⌊t⌋ + 2 := by
        have : (k : ℝ) < ⌊t⌋ + 2 := by linarith
        exact_mod_cast this
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · have := sum_faceHat_le T t
    have := sum_faceBump_le T t
    unfold faceProf; split_ifs
    · linarith
    · linarith

private theorem norm_fderiv_faceBubble_le {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Fin d) (s : ℝ)
    (lo x : Vec d) : ‖fderiv ℝ (faceBubble ℓ a s lo) x‖ ≤
      ℓ⁻¹ * ∑ c, ∏ b, faceProfD a c b ((x b - Function.update lo a s b) / ℓ) := by
  classical
  set o := Function.update lo a s with ho
  have hfun : faceBubble ℓ a s lo = fun y ↦ ∏ b ∈ Finset.univ, faceProf a b ((y b - o b) / ℓ) :=
    funext fun y ↦ faceBubble_eq_prod ℓ a s lo y
  have hp : ∀ b ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt
      (fun y : Vec d ↦ faceProf a b ((y b - o b) / ℓ))
      (deriv (faceProf a b) ((x b - o b) / ℓ) • (ℓ⁻¹ • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) b)) x := by
    intro b _
    have h1 : HasFDerivAt (fun y : Fin d → ℝ ↦ (y b - o b) / ℓ)
        (ℓ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b) x := by
      have := ((hasFDerivAt_sub_const_iff (o b)).2 (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) b x)).const_smul ℓ⁻¹
      have e : (fun y : Fin d → ℝ ↦ (y b - o b) / ℓ) = ℓ⁻¹ • fun y ↦ y b - o b := by
        funext y; simp [div_eq_inv_mul]
      rw [e]; exact this
    exact (((contDiff_faceProf a b).differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x h1
  have := (HasFDerivAt.finsetProd hp).fderiv
  rw [hfun, this]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using norm_le_pi_norm v c
  calc _ ≤ |∏ j ∈ Finset.univ.erase c, faceProf a j ((x j - o j) / ℓ)| *
        (|deriv (faceProf a c) ((x c - o c) / ℓ)| * (ℓ⁻¹ * 1)) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos hℓ]
        gcongr
    _ = ℓ⁻¹ * ∏ b, faceProfD a c b ((x b - o b) / ℓ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ faceProfD a c b ((x b - o b) / ℓ))
          (Finset.mem_univ c)]
        have hprod : ∏ j ∈ Finset.univ.erase c, faceProfD a c j ((x j - o j) / ℓ) =
            ∏ j ∈ Finset.univ.erase c, |faceProf a j ((x j - o j) / ℓ)| :=
          Finset.prod_congr rfl fun j hj ↦ by simp [faceProfD, Finset.ne_of_mem_erase hj]
        rw [hprod, Finset.abs_prod]
        simp [faceProfD]; ring

/-- **Gradient overlap bound.** There is `C` (depending only on `d`) such that for any finite
family of distinct grid faces of mesh `ℓ`, `∑_F ‖∇ faceBubble F (x)‖ ≤ C / ℓ`. -/
theorem exists_faceBubble_fderiv_sum_le (d : ℕ) : ∃ C : ℝ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {ι : Type}
    (S : Finset ι) (a : ι → Fin d) (s : ι → ℝ) (lo : ι → Vec d)
    (_ : ∀ i ∈ S, ∃ m : ℤ, s i = (m + 1 / 2) * ℓ)
    (_ : ∀ i ∈ S, ∀ b, ∃ m : ℤ, lo i b = (m + 1 / 2) * ℓ)
    (_ : ∀ i ∈ S, ∀ j ∈ S, a i = a j → s i = s j → (∀ b, b ≠ a i → lo i b = lo j b) → i = j)
    (x : Vec d), ∑ i ∈ S, ‖fderiv ℝ (faceBubble ℓ (a i) (s i) (lo i)) x‖ ≤ C / ℓ := by
  classical
  obtain ⟨K, hK⟩ := sum_faceProfD_le (d := d)
  refine ⟨d * (d * |K| ^ d), fun {ℓ} hℓ {ι} S a s lo hs hlo hinj x ↦ ?_⟩
  calc ∑ i ∈ S, ‖fderiv ℝ (faceBubble ℓ (a i) (s i) (lo i)) x‖
      ≤ ∑ i ∈ S, ℓ⁻¹ * ∑ c, ∏ b, faceProfD (a i) c b
          ((x b - Function.update (lo i) (a i) (s i) b) / ℓ) :=
        Finset.sum_le_sum fun i _ ↦ norm_fderiv_faceBubble_le hℓ _ _ _ _
    _ = ℓ⁻¹ * ∑ a₀, ∑ c, ∑ i ∈ S.filter (fun i ↦ a i = a₀), ∏ b, faceProfD a₀ c b
          ((x b - Function.update (lo i) (a i) (s i) b) / ℓ) := by
        rw [← Finset.mul_sum]; congr 1
        rw [← Finset.sum_fiberwise S a (fun i ↦ ∑ c, ∏ b, faceProfD (a i) c b
          ((x b - Function.update (lo i) (a i) (s i) b) / ℓ))]
        refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.1 hi).2]
    _ ≤ ℓ⁻¹ * ∑ a₀ : Fin d, ∑ c : Fin d, |K| ^ d := by
        gcongr with a₀ _ c _
        have := fiber_sum_le hℓ S a s lo hs hlo hinj a₀ (faceProfD a₀ c) (fun _ ↦ |K|)
          (fun b t ↦ by unfold faceProfD; split_ifs <;> exact abs_nonneg _)
          (fun b t T ↦ (hK a₀ c b T t).trans (le_abs_self K)) x
        simpa using this
    _ = d * (d * |K| ^ d) / ℓ := by simp; ring

end

end IntermittentField
