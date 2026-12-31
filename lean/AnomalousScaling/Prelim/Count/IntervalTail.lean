module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.HighOrder.Count.ClippedColumns
public import Algsuperdiff.Section4.Probability.ScalesConcentration.Defs
public import Algsuperdiff.Section4.Probability.ScalesConcentration.Chernoff
import AnomalousScaling.Prelim.Count.ArrayConcentration
import AnomalousScaling.Prelim.Count.MomentOrder
import AnomalousScaling.Prelim.Count.WhitneyError
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments

/-! # The unrotated path bound of AZ 05:222–224 -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Probability.ScalesConcentration
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

theorem count_normalize_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {q B : ℝ} (hq : 0 < q) (hB : 0 < B)
    (h : (∫⁻ ω, X ω ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ((ENNReal.ofReal B)⁻¹ * X ω) ^ q ∂μ ≤ 1 := by
  have hh := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hh
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hX.pow_const q), ENNReal.inv_rpow]
  refine (mul_le_mul_right hh _).trans_eq ?_
  exact ENNReal.inv_mul_cancel
    ((ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hB) ENNReal.ofReal_ne_top).ne')
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)

theorem count_tsum_past (g : ℤ → ℝ≥0∞) (l : ℤ) :
    (∑' j : ℤ, if j ≤ l then g j else 0) = ∑' n : ℕ, g (l - n) := by
  classical
  let e : ℕ ≃ Set.Iic l :=
    { toFun := fun n ↦ ⟨l - n, by change l - (n : ℤ) ≤ l; omega⟩
      invFun := fun j ↦ (l - (j : ℤ)).toNat
      left_inv := fun n ↦ by change (l - (l - (n : ℤ))).toNat = n; omega
      right_inv := fun j ↦ Subtype.ext (by
        have hj : (j : ℤ) ≤ l := j.2
        change l - ((l - (j : ℤ)).toNat : ℤ) = j
        omega) }
  have he := (e.tsum_eq (fun j : Set.Iic l ↦ g j)).symm
  change (∑' j : Set.Iic l, g j) = ∑' n : ℕ, g (l - n) at he
  simpa only [tsum_subtype, Set.indicator, Set.mem_Iic] using he

theorem count_row_translate_weight (s : ℝ) (a k j : ℤ) :
    wt s k j = wt s (a + k) (a + j) := by
  unfold wt idist
  push_cast
  rw [add_sub_add_left_eq_sub]

theorem count_bad_filter_le {ι : Type*} (I : Finset ι) (P Q R : ι → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h : ∀ i ∈ I, P i → Q i ∨ R i) :
    (I.filter P).card ≤ (I.filter Q).card + (I.filter R).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro k hk
  obtain ⟨hI, hk⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_union.2 ((h k hI hk).imp (fun hq ↦ Finset.mem_filter.2 ⟨hI, hq⟩)
    (fun hr ↦ Finset.mem_filter.2 ⟨hI, hr⟩))

open Classical in
/-- The interval count bound for a bad event covered by threshold exceedances of two arrays. -/
theorem pre_count_interval_tail_of_columns {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F G : ℤ → ℤ → Ω → ℝ≥0∞)
    {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s) (hs₁ : s ≤ 1) (hsq : 1 ≤ s * q)
    (hF : ∀ k j, Measurable (F k j)) (hG : ∀ k j, Measurable (G k j))
    (hFm : ∀ k j, ∫⁻ ω, F k j ω ^ q ∂μ ≤ 1) (hGm : ∀ k j, ∫⁻ ω, G k j ω ^ q ∂μ ≤ 1)
    (hFi : ∀ b : ℤ, iIndepFun (fun (j : ℤ) (ω : Ω) k ↦ F k (j * 3 + b) ω) μ)
    (hGi : ∀ b : ℤ, iIndepFun (fun (j : ℤ) (ω : Ω) k ↦ G k (j * 3 + b) ω) μ)
    (n : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hu : 9 * s⁻¹ * Cstar ^ (1 / q) * (θ / 4) ^ (-1 / q) ≤ u)
    (P : ℤ → Ω → Prop)
    (hP : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), P k ω →
      ENNReal.ofReal u < (∑' j : ℤ, ENNReal.ofReal (wt s k j) * F k j ω) ∨
      ENNReal.ofReal u < (∑' j : ℤ, ENNReal.ofReal (wt s k j) * G k j ω)) :
    μ {ω | 2 * θ * ((n : ℝ) + 1) <
      ((Finset.Icc (0 : ℤ) (n : ℤ)).filter fun k ↦ P k ω).card} ≤
      ENNReal.ofReal (2 * Real.exp (-(s * q * θ) / 48 * ((n : ℝ) + 1))) := by
  classical
  let I := Finset.Icc (0 : ℤ) (n : ℤ)
  let bad (A : ℤ → ℤ → Ω → ℝ≥0∞) (k : ℤ) (ω : Ω) :=
    ENNReal.ofReal u < ∑' j : ℤ, ENNReal.ofReal (wt s k j) * A k j ω
  let E (A : ℤ → ℤ → Ω → ℝ≥0∞) :=
    {ω | θ * ((n : ℝ) + 1) < ((I.filter fun k ↦ bad A k ω).card : ℝ)}
  have hsub : {ω | 2 * θ * ((n : ℝ) + 1) < ((I.filter fun k ↦ P k ω).card : ℝ)}
      ≤ᵐ[μ] E F ∪ E G := by
    filter_upwards [hP] with ω hω hlarge
    have hcard := count_bad_filter_le I (fun k ↦ P k ω) (fun k ↦ bad F k ω) (fun k ↦ bad G k ω) hω
    by_contra! hsmall
    have hX : ¬ ω ∈ E F := fun hh ↦ hsmall (Or.inl hh)
    have hY : ¬ ω ∈ E G := fun hh ↦ hsmall (Or.inr hh)
    change ¬ θ * ((n : ℝ) + 1) < _ at hX hY
    have hh := add_le_add (le_of_not_gt hX) (le_of_not_gt hY)
    have hcard' := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_add] at hcard'
    change 2 * θ * ((n : ℝ) + 1) < _ at hlarge
    linarith only [hh, hcard', hlarge]
  have h₁ := pre_count_array_concentration μ F hq hs hs₁ hsq hF hFm hFi n hθ hθ₁ hu
  have h₂ := pre_count_array_concentration μ G hq hs hs₁ hsq hG hGm hGi n hθ hθ₁ hu
  refine ((measure_mono_ae hsub).trans (measure_union_le _ _)).trans ?_
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

open Classical in
/-- The probability of a density of bad scales exceeding ϑ, for a window
starting at a and ending at a+n. The bounds are uniform in the marked scales. -/
theorem pre_count_interval_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar ε : ℝ)
    (hcstar : 0 < cstar) (hε : 0 < ε) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (T : Finset ℤ) (x : Vec d) (a : ℤ) (n : ℕ) (ϑ : ℝ), ϑ ∈ Set.Icc (C * γ) 1 →
        M.P.toMeasure {ω | ϑ * ((n : ℝ) + 1) <
          ((Finset.Icc (0 : ℤ) (n : ℤ)).filter
            fun k ↦ ∃ m ≥ a + k, ε < pathError M.nu (sigmaBar M) T 1 ω x (a + k) m).card} ≤
          ENNReal.ofReal (2 * Real.exp (-(ϑ * ((n : ℝ) + 1)) / (C * γ))) := by
  classical
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (show (1 : ℝ) < 3 by norm_num)
  let Cd := max 100 ((3 : ℝ) ^ N)
  have hCd : 100 ≤ Cd := le_max_left ..
  obtain ⟨t, δ₀, ht, hδ₀, hbad⟩ := pre_count_bad_scale_event d hd cstar hcstar ε hε Cd hCd
  obtain ⟨H, A₁, δ₁, hH, hA₁, hδ₁, hZ⟩ := pre_count_annular_column_moment d cstar hcstar
  obtain ⟨A₂, hA₂, hshell⟩ := pre_count_shell_column_moment d
  let A := max A₁ A₂
  have hA : 0 < A := hA₁.trans_le (le_max_left ..)
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨Cq, C, δ₂, _hCq, hC, hδ₂, horder⟩ :=
    pre_count_moment_order d (one_le_two.trans hd) H A t hH₀ hA ht.1
  refine ⟨C, min δ₀ (min δ₁ δ₂), hC, lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
  intro γ M hM hR hγ₀ T x a n ϑ hϑ
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₁ := (hγ₀.trans (min_le_right ..)).trans (min_le_left δ₁ δ₂)
  have hγ₂ := (hγ₀.trans (min_le_right ..)).trans (min_le_right δ₁ δ₂)
  let q := (⌊(Cq * γ)⁻¹⌋₊ : ℝ)
  let s : ℝ := 1 / 256
  let B := A * q * γ
  have hs : 0 < s := by norm_num [s]
  obtain ⟨hqd, hqH, horder'⟩ := horder γ hγ hγ₂
  change 2 * d / s ≤ q at hqd
  change 2 * q ≤ (H * γ)⁻¹ at hqH
  have hsq : 1 ≤ s * q := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h := (div_le_iff₀ hs).1 hqd
    nlinarith only [h, hd']
  have hq : 1 ≤ q := by dsimp only [s] at hsq; linarith only [hsq]
  have hq₀ := zero_lt_one.trans_le hq
  have hB : 0 < B := by dsimp [B]; positivity
  let θ := ϑ / 2
  have hϑ₀ := (mul_pos (zero_lt_one.trans_le hC) hγ).trans_le hϑ.1
  have hθ : 0 < θ := half_pos hϑ₀
  have hθ₁ : θ ≤ 1 := by dsimp only [θ]; linarith only [hϑ.2]
  let Z (j : ℤ) (ω : ℤ → ShellField d) := countZ Cd M.nu (sigmaBar M) T ω x j
  let X (k : ℤ) (ω : ℤ → ShellField d) := countXi Cd M.nu (sigmaBar M) T ω x (a + k)
  let Y (k : ℤ) (ω : ℤ → ShellField d) := countPsi γ T ω x (a + k)
  let F₁ (k j : ℤ) (ω : ℤ → ShellField d) :=
    (ENNReal.ofReal B)⁻¹ * (if j ≤ k then Z (a + j) ω else 0)
  let F₂ (k j : ℤ) (ω : ℤ → ShellField d) :=
    (ENNReal.ofReal B)⁻¹ * (ENNReal.ofReal (γ * wt s k j) *
      countZeta γ T ω x (a + k) (a + j) ^ (2 : ℕ))
  have hmeas₁ (k j : ℤ) : Measurable (F₁ k j) := by
    apply Measurable.mul measurable_const
    split_ifs
    · exact measurable_countZ M hCd T x _
    · exact measurable_const
  have hbase₂ (k j : ℤ) : Measurable (fun ω : ℤ → ShellField d ↦
      ENNReal.ofReal (γ * wt s k j) * countZeta γ T ω x (a + k) (a + j) ^ (2 : ℕ)) :=
    measurable_const.mul ((measurable_countZeta γ T x (a + k) (a + j)).pow_const (2 : ℕ))
  have hmeas₂ (k j : ℤ) : Measurable (F₂ k j) := measurable_const.mul (hbase₂ k j)
  have hm₁ (k j : ℤ) : ∫⁻ ω, F₁ k j ω ^ q ∂M.P.toMeasure ≤ 1 := by
    by_cases hj : j ≤ k
    · change ∫⁻ ω, ((ENNReal.ofReal B)⁻¹ * (if j ≤ k then Z (a + j) ω else 0)) ^ q ∂M.P.toMeasure ≤ 1
      simp only [ite_eq_left hj]
      exact count_normalize_moment (measurable_countZ M hCd T x _) hq₀ hB
        ((hZ γ M hM hR hγ₁ Cd hCd T x (a + j) q hq hqd hqH).trans
          (ENNReal.ofReal_le_ofReal (by dsimp only [B]; gcongr; exact le_max_left ..)))
    · simp only [F₁, ite_eq_right hj, mul_zero, ENNReal.zero_rpow_of_pos hq₀, lintegral_zero, zero_le]
  have hm₂ (k j : ℤ) : ∫⁻ ω, F₂ k j ω ^ q ∂M.P.toMeasure ≤ 1 := by
    apply count_normalize_moment (hbase₂ k j) hq₀ hB
    rw [count_row_translate_weight s a k j, ← hM.1]
    exact (hshell M T x (a + k) (a + j) q hq).trans
      (ENNReal.ofReal_le_ofReal (by rw [hM.1]; dsimp only [B]; gcongr; exact le_max_right ..))
  have hi₁ (b : ℤ) : iIndepFun (fun (j : ℤ) (ω : ℤ → ShellField d) k ↦ F₁ k (j * 3 + b) ω)
      M.P.toMeasure := by
    have hind := iIndepFun_countZ_mod_three M hCd (le_max_right ..) hN.le T x (a + b)
    have h := hind.comp
      (fun j (z : ℝ≥0∞) (k : ℤ) ↦ (ENNReal.ofReal B)⁻¹ * (if j * 3 + b ≤ k then z else 0))
      (fun j ↦ Measurable.of_eval fun k ↦ measurable_const.mul (by
        split_ifs
        · exact measurable_id
        · exact measurable_const))
    have he (j : ℤ) : j * 3 + (a + b) = a + (j * 3 + b) := by omega
    simpa only [F₁, Z, Function.comp_def, he] using h
  have hi₂ (b : ℤ) : iIndepFun (fun (j : ℤ) (ω : ℤ → ShellField d) k ↦ F₂ k (j * 3 + b) ω)
      M.P.toMeasure := by
    have h := (iIndepFun_countZeta_columns M γ T x).precomp
      (g := fun j : ℤ ↦ a + (j * 3 + b)) (by
        intro i j h
        change a + (i * 3 + b) = a + (j * 3 + b) at h
        omega)
    exact h.comp
      (fun j (z : ℤ → ℝ≥0∞) (k : ℤ) ↦ (ENNReal.ofReal B)⁻¹ *
        (ENNReal.ofReal (γ * wt s k (j * 3 + b)) * z (a + k) ^ (2 : ℕ)))
      (fun _ ↦ Measurable.of_eval fun k ↦ measurable_const.mul
        (measurable_const.mul ((measurable_pi_apply (a + k)).pow_const (2 : ℕ))))
  have hx (k : ℤ) (ω : ℤ → ShellField d) :
      (∑' j : ℤ, ENNReal.ofReal (wt s k j) * F₁ k j ω) = (ENNReal.ofReal B)⁻¹ * X k ω := by
    simp only [F₁, mul_left_comm (ENNReal.ofReal (wt s k _)), ENNReal.tsum_mul_left]
    congr 1
    have he := (Equiv.addLeft a).tsum_eq (fun j : ℤ ↦
      if j ≤ a + k then ENNReal.ofReal (wt s (a + k) j) * Z j ω else 0)
    change (∑' j : ℤ, _) = _
    trans ∑' j : ℤ, if j ≤ a + k then ENNReal.ofReal (wt s (a + k) j) * Z j ω else 0
    · refine (tsum_congr fun j ↦ ?_).trans he
      change _ = (if a + j ≤ a + k then ENNReal.ofReal (wt s (a + k) (a + j)) * Z (a + j) ω else 0)
      simp only [add_le_add_iff_left]
      rw [count_row_translate_weight s a k j]
      split_ifs <;> simp
    rw [count_tsum_past]
    refine tsum_congr fun j ↦ ?_
    unfold wt idist
    have he : |((a + k : ℤ) : ℝ) - ((a + k - (j : ℤ) : ℤ) : ℝ)| = (j : ℝ) := by
      push_cast
      rw [sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [he]
    rfl
  have hy (k : ℤ) (ω : ℤ → ShellField d) :
      (∑' j : ℤ, ENNReal.ofReal (wt s k j) * F₂ k j ω) = (ENNReal.ofReal B)⁻¹ * Y k ω := by
    simp only [F₂, mul_left_comm (ENNReal.ofReal (wt s k _)), ENNReal.tsum_mul_left]
    congr 1
    have he := (Equiv.addLeft a).tsum_eq (fun j : ℤ ↦
      ENNReal.ofReal γ * (ENNReal.ofReal (wt (2 * s) (a + k) j) *
        countZeta γ T ω x (a + k) j ^ (2 : ℕ)))
    refine (tsum_congr (fun j ↦ ?_)).trans (he.trans ?_)
    · change _ = ENNReal.ofReal γ * (ENNReal.ofReal (wt (2 * s) (a + k) (a + j)) * _)
      rw [← count_row_translate_weight (2 * s) a k j, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hγ.le (wt_nonneg s k j)), ← ENNReal.ofReal_mul hγ.le]
      have hewt : wt s k j * wt s k j = wt (2 * s) k j := by
        unfold wt
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      rw [mul_assoc, hewt]
      rfl
    · rw [ENNReal.tsum_mul_left]
      rfl
  have hu : 9 * s⁻¹ * Cstar ^ (1 / q) * (θ / 4) ^ (-1 / q) ≤ t / B := by
    apply (le_div_iff₀ hB).2
    rw [show θ / 4 = ϑ / 8 by dsimp only [θ]; ring]
    exact (horder' ϑ hϑ).2.1
  have hscale {z : ℝ≥0∞} : ENNReal.ofReal (t / B) < (ENNReal.ofReal B)⁻¹ * z ↔ ENNReal.ofReal t < z := by
    rw [ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, mul_comm (ENNReal.ofReal t)]
    exact ENNReal.mul_lt_mul_iff_right (a := (ENNReal.ofReal B)⁻¹)
      (by simp) (by simpa using hB)
  have he : 2 * θ = ϑ := by dsimp only [θ]; ring
  have hh := pre_count_interval_tail_of_columns M.P.toMeasure F₁ F₂ hq hs (by norm_num [s]) hsq
    hmeas₁ hmeas₂ hm₁ hm₂ hi₁ hi₂ n (u := t / B) hθ hθ₁ hu
    (fun k ω ↦ ∃ m ≥ a + k, ε < pathError M.nu (sigmaBar M) T 1 ω x (a + k) m) (by
      filter_upwards [hbad γ M hM (hγ₀.trans (min_le_left ..))] with ω hω k _ hk
      simpa only [hx, hy, hscale] using hω T x (a + k) hk)
  rw [he] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
  have hr := mul_le_mul_of_nonneg_right (horder' ϑ hϑ).2.2 (show 0 ≤ (n : ℝ) + 1 by positivity)
  dsimp only [θ]
  calc
    _ = -(s * q * ϑ / 96 * ((n : ℝ) + 1)) := by ring
    _ ≤ -(ϑ / (C * γ) * ((n : ℝ) + 1)) := neg_le_neg hr
    _ = _ := by ring

end AnomalousScaling
