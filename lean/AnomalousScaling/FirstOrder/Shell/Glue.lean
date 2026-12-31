module

public import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Gagliardo
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoRadial

/-!
# The amplitude of a forcing from its cells

AZ §13, proof of Lemma `l.fo.shell`(a), `sections/13-first-order.tex:101-102`: for a cube `U` of
scale `t ≥ k`, the pairs `(x,x')` at distance at most `3^{k-1}` lie in a common cube of
`Q̃_k(U)`, and the other pairs contribute at most `C 3^{-2sk} ‖g‖²_{L̲²(U)}` to `𝔥_s(g;U)²`.
So the amplitude of `g` at the shell `k` on `U` follows from the quadratic mean of its sizes on
the cells. The two kernel integrals used here and for the cells are proved first.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The kernel integral near the diagonal: for `x` in a set `A` of a cube of scale `n`,
`∫_A |x - x'|^{2-d-2s} dx' ≤ C 3^{(2-2s)n}` (`13:96`). -/
theorem foShell_lintegral_near (d : ℕ) [NeZero d] {s : ℝ} (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d) (n : ℤ) (A : Set (Vec d)), MeasurableSet A → A ⊆ cube w n →
      ∀ x ∈ A, (∫⁻ x' in A, ENNReal.ofReal (vecNorm (x - x') ^ 2) *
          ENNReal.ofReal (vecNorm (x - x')) ^ (-((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((2 - 2 * s) * n)) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set β : ℝ := d - 1 / 2 with hβ
  have hβ0 : 0 < β := by linarith only [hd, hβ]
  have hβd : β < d := by linarith only [hβ]
  set R := Algsuperdiff.Section4.Provider.Regularity.radialKernelConst d β with hR
  have hR0 : 0 < R := by
    have h := Algsuperdiff.Section4.Provider.Regularity.one_sub_annulusRatio_pos hβd
    rw [hR, Algsuperdiff.Section4.Provider.Regularity.radialKernelConst]
    positivity
  have hγ : 0 ≤ 3 / 2 - 2 * s := by linarith only [hs2]
  refine ⟨(d : ℝ) ^ (3 / 2 - 2 * s) * R, by positivity, fun w n A hA hAw x hx ↦ ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have hball : A ⊆ Metric.ball x ((3 : ℝ) ^ n) := fun x' hx' ↦ by
    have h1 := mem_cube_iff_norm_sub_lt.1 (hAw hx)
    have h2 := mem_cube_iff_norm_sub_lt.1 (hAw hx')
    have h := norm_sub_le_norm_sub_add_norm_sub x' w x
    rw [norm_sub_rev w x] at h
    rw [Metric.mem_ball, dist_eq_norm]
    linarith only [h, h1, h2]
  have hpt : ∀ x' ∈ A, ENNReal.ofReal (vecNorm (x - x') ^ 2) *
        ENNReal.ofReal (vecNorm (x - x')) ^ (-((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (((d : ℝ) * (3 : ℝ) ^ n) ^ (3 / 2 - 2 * s)) * ‖x - x'‖ₑ ^ (-β) := by
    intro x' hx'
    rcases (vecNorm_nonneg (x - x')).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    have h0' : ENNReal.ofReal (vecNorm (x - x')) ≠ 0 := (ENNReal.ofReal_pos.2 h0).ne'
    have hdist : ‖x - x'‖ ≤ (3 : ℝ) ^ n := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (Metric.mem_ball.1 (hball hx')).le
    have hv : vecNorm (x - x') ≤ (d : ℝ) * (3 : ℝ) ^ n := by
      refine (AnomalousScaling.TwoLevel.chain_vecNorm_le_sum _).trans ((Finset.sum_le_sum fun i _ ↦
        (norm_le_pi_norm (x - x') i).trans hdist).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_pow h0.le, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_add _ _ h0' ENNReal.ofReal_ne_top,
      show ((2 : ℕ) : ℝ) + -((d : ℝ) + 2 * s) = (3 / 2 - 2 * s) + -β by
        rw [hβ]; push_cast; ring,
      ENNReal.rpow_add _ _ h0' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg d) h3.le) hγ]
    refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hv) hγ) ?_
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ofReal_norm]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (AnomalousScaling.norm_le_vecNorm _)) hβ0.le)
  refine (setLIntegral_mono' hA hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl
    (Algsuperdiff.Section4.Provider.Regularity.lintegral_enorm_sub_rpow_neg_le_of_subset_ball
      hball h3 hβ0 hβd)).trans_eq ?_
  rw [← hR, ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg d) h3.le) _),
    Real.mul_rpow (Nat.cast_nonneg d) h3.le]
  have e : ((3 : ℝ) ^ n) ^ (3 / 2 - 2 * s) * (((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ n) ^ (-β)) =
      (3 : ℝ) ^ ((2 - 2 * s) * n) := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_add h3, ← Real.rpow_add h3, ← Real.rpow_intCast 3 n,
      ← Real.rpow_mul zero_le_three]
    congr 1
    rw [hβ]
    ring
  rw [← e]
  congr 1
  ring

/-- The kernel integral away from the diagonal: `∫_{|x - x'|_∞ > r} |x - x'|^{-d-2s} dx' ≤
C r^{-2s}`. -/
private theorem foShell_lintegral_far (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (r : ℝ), 0 < r →
      (∫⁻ x' in {x' | r < ‖x - x'‖},
          ENNReal.ofReal (vecNorm (x - x')) ^ (-((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (C * r ^ (-(2 * s))) := by
  set q : ℝ := (3 : ℝ) ^ (-(2 * s)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  have hq1 : 0 < 1 - q :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs]))
  refine ⟨6 ^ d * (1 - q)⁻¹, by positivity, fun x r hr ↦ ?_⟩
  set e : ℝ := (d : ℝ) + 2 * s with he
  have he0 : 0 ≤ e := by positivity
  set A : ℕ → Set (Vec d) := fun n ↦ {x' | r * 3 ^ n ≤ ‖x - x'‖ ∧ ‖x - x'‖ < r * 3 ^ (n + 1)}
  have hsub : {x' | r < ‖x - x'‖} ⊆ ⋃ n, A n := fun x' hx' ↦ by
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := ‖x - x'‖ / r) (y := (3 : ℝ))
      ((one_le_div hr).2 hx'.le) (by norm_num)
    rw [le_div_iff₀ hr, mul_comm] at h1
    rw [div_lt_iff₀ hr, mul_comm] at h2
    exact Set.mem_iUnion.2 ⟨n, h1, h2⟩
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ by
    have hm : Measurable fun x' : Vec d ↦ ‖x - x'‖ := (measurable_const.sub measurable_id).norm
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hterm : ∀ n, (∫⁻ x' in A n, ENNReal.ofReal (vecNorm (x - x')) ^ (-e)) ≤
      ENNReal.ofReal (6 ^ d * r ^ (-(2 * s))) * ENNReal.ofReal q ^ n := by
    intro n
    have hrn : 0 < r * 3 ^ n := mul_pos hr (pow_pos three_pos n)
    have hpt : ∀ x' ∈ A n, ENNReal.ofReal (vecNorm (x - x')) ^ (-e) ≤
        ENNReal.ofReal ((r * 3 ^ n) ^ (-e)) := fun x' hx' ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos hrn, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (hx'.1.trans (AnomalousScaling.norm_le_vecNorm _))) he0)
    have hvol : volume (A n) ≤ ENNReal.ofReal ((2 * (r * 3 ^ (n + 1))) ^ d) := by
      have h : A n ⊆ Metric.closedBall x (r * 3 ^ (n + 1)) := fun x' hx' ↦ by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact hx'.2.le
      refine (measure_mono h).trans_eq ?_
      rw [Real.volume_pi_closedBall x (mul_pos hr (pow_pos three_pos _)).le, Fintype.card_fin]
    refine (setLIntegral_mono' (hAm n) hpt).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul' le_rfl hvol).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hrn.le _), ← ENNReal.ofReal_pow hq0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h6 : (2 * (r * 3 ^ (n + 1))) ^ d = 6 ^ d * (r * 3 ^ n) ^ d := by
      rw [← mul_pow]
      congr 1
      rw [pow_succ]
      ring
    have h7 : (r * 3 ^ n) ^ (-e) * (r * 3 ^ n) ^ d = r ^ (-(2 * s)) * q ^ n := by
      rw [← Real.rpow_natCast (r * 3 ^ n) d, ← Real.rpow_add hrn,
        show -e + (d : ℝ) = -(2 * s) by rw [he]; ring,
        Real.mul_rpow hr.le (pow_nonneg zero_le_three _), hq,
        ← Real.rpow_natCast_mul zero_le_three, ← Real.rpow_mul_natCast zero_le_three, mul_comm
          (n : ℝ)]
    rw [h6]
    linear_combination (6 : ℝ) ^ d * h7
  refine ((lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)).trans
    ((ENNReal.tsum_le_tsum hterm).trans_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_inv_of_pos hq1,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _))]
  congr 1
  ring

/-- The double integral of `𝔥_s` in terms of the seminorm. -/
theorem foShell_lintegral_eq_fracSeminorm {U : Set (Vec d)} (hU : volume U ≠ 0)
    (hU' : volume U ≠ ∞) (s : ℝ) (g : Vec d → Vec d) :
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) =
      volume U * fracSeminorm s U g ^ 2 := by
  rw [fracSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
    ENNReal.mul_inv_cancel hU hU', one_mul]

/-- The splitting of the pairs into those in a common cell and the far ones (`13:101`). -/
private theorem foShell_lintegral_split (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t k : ℤ) (h : k ≤ t) (G : Vec d → Vec d), Measurable G →
      (∫⁻ p in cube x t, ∫⁻ p' in cube x t, ENNReal.ofReal (vecNormSq (G p - G p')) *
          ENNReal.ofReal (vecNorm (p - p')) ^ (-((d : ℝ) + 2 * s))) ≤
        (∑ z ∈ (finite_foCentres (d := d) h).toFinset,
          ∫⁻ p in cube (x + latticePt (k - 1) z) k,
            ∫⁻ p' in cube (x + latticePt (k - 1) z) k,
              ENNReal.ofReal (vecNormSq (G p - G p')) *
                ENNReal.ofReal (vecNorm (p - p')) ^ (-((d : ℝ) + 2 * s))) +
          ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * s * k))) *
            ∫⁻ p in cube x t, ENNReal.ofReal (vecNormSq (G p)) := by
  obtain ⟨C0, hC0, hfar⟩ := foShell_lintegral_far d hs
  refine ⟨4 * C0 * (3 : ℝ) ^ (2 * s), mul_pos (mul_pos (by norm_num) hC0)
    (Real.rpow_pos_of_pos three_pos _), fun x t k h G hG ↦ ?_⟩
  set Z := (finite_foCentres (d := d) h).toFinset with hZ
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦ cube (x + latticePt (k - 1) z) k with hQ
  set U := cube x t with hU
  have hUm : MeasurableSet U := (compare_cube_domain x t).1.isOpen.measurableSet
  have hQm : ∀ z, MeasurableSet (Q z) := fun z ↦
    (compare_cube_domain _ k).1.isOpen.measurableSet
  set r : ℝ := (3 : ℝ) ^ (k - 1) with hr
  have hr0 : 0 < r := zpow_pos three_pos _
  obtain ⟨w, hw⟩ : ∃ w : Vec d → Vec d → ℝ≥0∞,
      w = fun p p' ↦
    ENNReal.ofReal (vecNorm (p - p')) ^ (-((d : ℝ) + 2 * s)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Vec d → Vec d → ℝ≥0∞,
      K = fun p p' ↦
    ENNReal.ofReal (vecNormSq (G p - G p')) * w p p' := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Set (Vec d × Vec d),
      F = {q | r < ‖q.1 - q.2‖} := ⟨_, rfl⟩
  have hFm : MeasurableSet F := by
    have hm : Measurable fun q : Vec d × Vec d ↦ ‖q.1 - q.2‖ :=
      (measurable_fst.sub measurable_snd).norm
    rw [hF]
    exact measurableSet_lt measurable_const hm
  have hvn : Continuous fun v : Vec d ↦ vecNorm v := by
    unfold Homogenization.Book.Ch02.vecNorm
    fun_prop
  have hwm : Measurable fun q : Vec d × Vec d ↦ w q.1 q.2 := by
    have hm : Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal (vecNorm (q.1 - q.2)) :=
      (hvn.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    rw [hw]
    exact hm.pow_const _
  have hGm : Measurable fun p ↦ ENNReal.ofReal (vecNormSq (G p)) :=
    (AnomalousScaling.TwoLevel.chain_continuous_vecNormSq.measurable.comp hG).ennreal_ofReal
  have hKm : Measurable fun q : Vec d × Vec d ↦ K q.1 q.2 := by
    have hm : Measurable fun q : Vec d × Vec d ↦
        ENNReal.ofReal (vecNormSq (G q.1 - G q.2)) :=
      (AnomalousScaling.TwoLevel.chain_continuous_vecNormSq.measurable.comp
        ((hG.comp measurable_fst).sub (hG.comp measurable_snd))).ennreal_ofReal
    rw [hK]
    exact hm.mul hwm
  obtain ⟨E, hE⟩ : ∃ E : (Fin d → ℤ) → Vec d → Vec d → ℝ≥0∞,
      E = fun z p p' ↦
    (Q z).indicator (fun p ↦ (Q z).indicator (K p) p') p := ⟨_, rfl⟩
  have hEm : ∀ z, Measurable fun q : Vec d × Vec d ↦ E z q.1 q.2 := fun z ↦ by
    have e : (fun q : Vec d × Vec d ↦ E z q.1 q.2) =
        (Q z ×ˢ Q z).indicator fun q ↦ K q.1 q.2 := by
      funext q
      by_cases h1 : q.1 ∈ Q z <;> by_cases h2 : q.2 ∈ Q z <;>
        simp [hE, h1, h2]
    rw [e]
    exact hKm.indicator ((hQm z).prod (hQm z))
  obtain ⟨a, ha⟩ : ∃ a : Vec d → Vec d → ℝ≥0∞,
      a = fun p p' ↦
    F.indicator (fun q ↦ 2 * ENNReal.ofReal (vecNormSq (G q.1)) * w q.1 q.2) (p, p') := ⟨_, rfl⟩
  have ham : Measurable fun q : Vec d × Vec d ↦ a q.1 q.2 := by
    have hm : Measurable fun q : Vec d × Vec d ↦ 2 * ENNReal.ofReal (vecNormSq (G q.1)) :=
      (hGm.comp measurable_fst).const_mul 2
    rw [ha]
    exact (hm.mul hwm).indicator hFm
  have hsq : ∀ u v : Vec d, ENNReal.ofReal (vecNormSq (u - v)) ≤
      2 * ENNReal.ofReal (vecNormSq u) + 2 * ENNReal.ofReal (vecNormSq v) := fun u v ↦ by
    have hn : ∀ y : Vec d, 0 ≤ vecNormSq y := vecNormSq_nonneg
    have hle : vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
      simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith only [sq_nonneg (u i + v i)]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (hn u)) (mul_nonneg zero_le_two (hn v)),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hpt : ∀ p ∈ U, ∀ p' ∈ U, K p p' ≤ (∑ z ∈ Z, E z p p') + (a p p' + a p' p) := by
    intro p hp p' hp'
    rcases le_or_gt ‖p - p'‖ r with hnear | hfarp
    · refine le_add_right ?_
      obtain ⟨z, hz, hsub⟩ := exists_foCentres_superset (x := x) h (S := {p, p'})
        (Set.insert_subset hp (Set.singleton_subset_iff.2 hp')) (fun u hu v hv ↦ by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · rw [sub_self, norm_zero]; exact hr0.le
          · exact hnear
          · rw [norm_sub_rev]; exact hnear
          · rw [sub_self, norm_zero]; exact hr0.le)
      have hzZ : z ∈ Z := (Set.Finite.mem_toFinset _).2 hz
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le) hzZ)
      have h1 : p ∈ Q z := hsub (Set.mem_insert _ _)
      have h2 : p' ∈ Q z := hsub (Set.mem_insert_of_mem _ rfl)
      simp only [hE, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · refine le_add_left ?_
      have h1 : (p, p') ∈ F := by
        rw [hF]
        exact hfarp
      have h2 : (p', p) ∈ F := by
        rw [hF]
        change r < ‖p' - p‖
        rwa [norm_sub_rev]
      have hsym : w p' p = w p p' := by
        have e : vecNorm (p' - p) = vecNorm (p - p') := by
          rw [← neg_sub, ← neg_one_smul ℝ (p - p'), AnomalousScaling.TwoLevel.chain_vecNorm_smul, abs_neg,
            abs_one, one_mul]
        simp only [hw, e]
      simp only [ha, Set.indicator_of_mem h1, Set.indicator_of_mem h2, hsym, hK, ← add_mul]
      exact mul_le_mul' (hsq _ _) le_rfl
  have hfarint : (∫⁻ p in U, ∫⁻ p' in U, a p p') ≤
      ENNReal.ofReal (2 * C0 * r ^ (-(2 * s))) *
        ∫⁻ p in U, ENNReal.ofReal (vecNormSq (G p)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p ↦ ?_
    have e : (fun p' ↦ a p p') = {p' | r < ‖p - p'‖}.indicator
        fun p' ↦ 2 * ENNReal.ofReal (vecNormSq (G p)) * w p p' := by
      funext p'
      by_cases h' : r < ‖p - p'‖
      · have h1 : (p, p') ∈ F := by
          rw [hF]
          exact h'
        have h2 : p' ∈ {p' | r < ‖p - p'‖} := h'
        simp only [ha, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (p, p') ∉ F := by
          rw [hF]
          exact h'
        have h2 : p' ∉ {p' | r < ‖p - p'‖} := h'
        simp only [ha, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hm : MeasurableSet {p' : Vec d | r < ‖p - p'‖} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [e]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator hm, lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]
    simp only [hw]
    refine (mul_le_mul' le_rfl (hfar p r hr0)).trans_eq ?_
    rw [mul_assoc (2 : ℝ), ENNReal.ofReal_mul (p := 2) zero_le_two, ENNReal.ofReal_ofNat]
    ring
  have hswap : (∫⁻ p in U, ∫⁻ p' in U, a p' p) = ∫⁻ p in U, ∫⁻ p' in U, a p p' :=
    lintegral_lintegral_swap (f := fun p p' ↦ a p' p) (ham.comp measurable_swap).aemeasurable
  have hnear : ∀ z ∈ Z, (∫⁻ p in U, ∫⁻ p' in U, E z p p') ≤
      ∫⁻ p in Q z, ∫⁻ p' in Q z, K p p' := by
    intro z _
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← lintegral_indicator (hQm z)]
    refine lintegral_mono fun p ↦ ?_
    by_cases h1 : p ∈ Q z
    · simp only [hE, Set.indicator_of_mem h1]
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [lintegral_indicator (hQm z)]
    · simp [hE, Set.indicator_of_notMem h1]
  have haL : Measurable fun p ↦ ∫⁻ p' in U, a p p' := ham.lintegral_prod_right'
  have hEL : ∀ z, Measurable fun p ↦ ∫⁻ p' in U, E z p p' := fun z ↦
    (hEm z).lintegral_prod_right'
  have hsplit : (∫⁻ p in U, ∫⁻ p' in U, K p p') ≤
      (∑ z ∈ Z, ∫⁻ p in U, ∫⁻ p' in U, E z p p') +
        ((∫⁻ p in U, ∫⁻ p' in U, a p p') + ∫⁻ p in U, ∫⁻ p' in U, a p' p) := by
    have hin : ∀ p ∈ U, (∫⁻ p' in U, K p p') ≤
        (∑ z ∈ Z, ∫⁻ p' in U, E z p p') +
          ((∫⁻ p' in U, a p p') + ∫⁻ p' in U, a p' p) := fun p hp ↦ by
      have hE' : ∀ z, Measurable fun p' ↦ E z p p' := fun z ↦
        (hEm z).comp measurable_prodMk_left
      have ha' : Measurable fun p' ↦ a p p' := ham.comp measurable_prodMk_left
      refine (setLIntegral_mono' hUm fun p' hp' ↦ hpt p hp p' hp').trans_eq ?_
      rw [lintegral_add_left (Finset.measurable_fun_sum _ fun z _ ↦ hE' z),
        lintegral_finsetSum _ fun z _ ↦ hE' z, lintegral_add_left ha']
    refine (setLIntegral_mono' hUm hin).trans_eq ?_
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun z _ ↦ hEL z),
      lintegral_finsetSum _ fun z _ ↦ hEL z, lintegral_add_left haL]
  simp only [hK, hw, hQ] at hsplit hnear
  refine hsplit.trans (add_le_add (Finset.sum_le_sum hnear) ?_)
  rw [hswap]
  refine (add_le_add hfarint hfarint).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  have e : r ^ (-(2 * s)) = (3 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (-(2 * s * k)) := by
    rw [hr, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- `|Q̃_k(U)| 3^{kd} ≤ 3^d |U|`. -/
private theorem foShell_ncard_mul_le {k t : ℤ} (h : k ≤ t) :
    ((foCentres d k t).ncard : ℝ) * ((3 : ℝ) ^ k) ^ d ≤ 3 ^ d * ((3 : ℝ) ^ t) ^ d := by
  have hcard : (cellIndex d k t).ncard = 3 ^ (d * (t - k).toNat) := by
    rw [ncard_cellIndex_eq h, descendantsAtScale_eq_descendantsAtDepth (originCube d t)
      (by exact h), descendantsAtDepth_card, pow_mul]
    rfl
  have h1 : ((foCentres d k t).ncard : ℝ) ≤ 3 ^ d * 3 ^ (d * (t - k).toNat) := by
    exact_mod_cast hcard ▸ ncard_foCentres_le (d := d) h
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  have e : (3 : ℝ) ^ (t - k).toNat * (3 : ℝ) ^ k = (3 : ℝ) ^ t := by
    rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    lia
  rw [mul_assoc, mul_comm d, pow_mul, ← mul_pow, e]

/-- `Q̃_k(U)` is nonempty. -/
theorem foShell_ncard_pos {k t : ℤ} (h : k ≤ t) : 0 < (foCentres d k t).ncard := by
  obtain ⟨z, hz, -⟩ := exists_foCentres_superset (d := d) (x := 0) h (S := ∅)
    (Set.empty_subset _) (fun p hp ↦ hp.elim)
  exact (Set.ncard_pos (finite_foCentres h)).2 ⟨z, hz⟩

/-- `∫_W |G|² = |W| ‖G‖²_{L̲²(W)}`. -/
private theorem foShell_lintegral_vecNormSq {W : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemVectorL2 W G) (hW : (volume W).toReal ≠ 0) :
    (∫⁻ p in W, ENNReal.ofReal (vecNormSq (G p))) =
      ENNReal.ofReal ((volume W).toReal * normalizedL2On W (fun p ↦ vecNorm (G p)) ^ 2) := by
  have h0 : 0 ≤ volumeAverage W fun p ↦ vecNormSq (G p) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq]
  rw [Real.sq_sqrt h0, volumeAverage, mul_inv_cancel_left₀ hW]
  exact (ofReal_integral_eq_lintegral_ofReal (AnomalousScaling.TwoLevel.chain_integrable_vecNormSq hG)
    (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)).symm

/-- The norm on a cube of scale `t ≥ k` from the quadratic mean of the norms on the cells
`Q̃_k(U)`, which cover `U`. -/
theorem foShell_foNorm_le_of_cells {x : Vec d} {t k : ℤ} (h : k ≤ t) {G : Vec d → Vec d}
    (hG : Measurable G) (hGL : MemVectorL2 (cube x t) G) {A : ℝ} (hA : 0 ≤ A)
    (hmean : ∑ z ∈ (finite_foCentres (d := d) h).toFinset,
        normalizedL2On (cube (x + latticePt (k - 1) z) k) (fun p ↦ vecNorm (G p)) ^ 2 ≤
          (foCentres d k t).ncard * A ^ 2) :
    normalizedL2On (cube x t) (fun p ↦ vecNorm (G p)) ≤ Real.sqrt (3 ^ d) * A := by
  set Z := (finite_foCentres (d := d) h).toFinset with hZ
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦ cube (x + latticePt (k - 1) z) k with hQ
  set v : ℝ := ((3 : ℝ) ^ k) ^ d with hv
  set V : ℝ := ((3 : ℝ) ^ t) ^ d with hV
  have hv0 : 0 < v := by positivity
  have hV0 : 0 < V := by positivity
  have hQvol : ∀ z, (volume (Q z)).toReal = v := fun z ↦ (compare_cube_domain _ k).2.2.2
  have hUvol : (volume (cube x t)).toReal = V := (compare_cube_domain x t).2.2.2
  have hQm : ∀ z, MeasurableSet (Q z) := fun z ↦
    (compare_cube_domain _ k).1.isOpen.measurableSet
  have hGm : Measurable fun p ↦ ENNReal.ofReal (vecNormSq (G p)) :=
    (AnomalousScaling.TwoLevel.chain_continuous_vecNormSq.measurable.comp hG).ennreal_ofReal
  have hcover : (∫⁻ p in cube x t, ENNReal.ofReal (vecNormSq (G p))) ≤
      ∑ z ∈ Z, ∫⁻ p in Q z, ENNReal.ofReal (vecNormSq (G p)) := by
    have e : ∑ z ∈ Z, ∫⁻ p in Q z, ENNReal.ofReal (vecNormSq (G p)) =
        ∫⁻ p, ∑ z ∈ Z, (Q z).indicator (fun p ↦ ENNReal.ofReal (vecNormSq (G p))) p := by
      rw [lintegral_finsetSum _ fun z _ ↦ hGm.indicator (hQm z)]
      exact Finset.sum_congr rfl fun z _ ↦ (lintegral_indicator (hQm z) _).symm
    rw [e, ← lintegral_indicator (compare_cube_domain x t).1.isOpen.measurableSet]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ cube x t
    swap
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
    rw [Set.indicator_of_mem hp]
    obtain ⟨z, hz, hsub⟩ := exists_foCentres_superset (x := x) h (S := {p})
      (Set.singleton_subset_iff.2 hp) (fun u hu u' hu' ↦ by
        rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hu', sub_self, norm_zero]
        exact zpow_nonneg zero_le_three _)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ ↦ zero_le)
      ((Set.Finite.mem_toFinset _).2 hz : z ∈ Z))
    rw [Set.indicator_of_mem (show p ∈ Q z from hsub rfl)]
  have hZ' : ∀ z ∈ Z, (∫⁻ p in Q z, ENNReal.ofReal (vecNormSq (G p))) =
      ENNReal.ofReal (v * normalizedL2On (Q z) (fun p ↦ vecNorm (G p)) ^ 2) := fun z hz ↦ by
    have hsub : Q z ⊆ cube x t := foCentres_cube_subset ((Set.Finite.mem_toFinset _).1 hz) x
    rw [foShell_lintegral_vecNormSq (hGL.mono_measure (Measure.restrict_mono hsub le_rfl))
      (by rw [hQvol]; exact hv0.ne'), hQvol]
  rw [foShell_lintegral_vecNormSq hGL (by rw [hUvol]; exact hV0.ne'), hUvol,
    Finset.sum_congr rfl hZ', ← ENNReal.ofReal_sum_of_nonneg
      fun z _ ↦ mul_nonneg hv0.le (sq_nonneg _), ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg hv0.le (sq_nonneg _)), ← Finset.mul_sum] at hcover
  have hNv : ((foCentres d k t).ncard : ℝ) * v ≤ 3 ^ d * V := foShell_ncard_mul_le h
  have hle : V * normalizedL2On (cube x t) (fun p ↦ vecNorm (G p)) ^ 2 ≤ V * (3 ^ d * A ^ 2) := by
    refine hcover.trans ((mul_le_mul_of_nonneg_left hmean hv0.le).trans ?_)
    refine le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right hNv (sq_nonneg A)).trans_eq (by ring))
  refine (pow_le_pow_iff_left₀ (normalizedL2On_nonneg _ _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_mul_le_mul_left hle hV0

/-- **`13:101-102`**: the amplitude of a forcing on a cube of scale `t ≥ k` from the quadratic
mean of its sizes on the cells `Q̃_k(U)`. -/
theorem foShell_amplitude_of_cells (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ), 0 < σ → ∀ (x : Vec d) (t k : ℤ), k ≤ t →
      ∀ G : Vec d → Vec d, Measurable G → MemVectorL2 (cube x t) G →
      (∀ z ∈ foCentres d k t, fracSeminorm s (cube (x + latticePt (k - 1) z) k) G ≠ ∞) →
      ∀ A : ℝ, 0 ≤ A → (∑ᶠ z ∈ foCentres d k t,
          foCellSize σ s (x + latticePt (k - 1) z) k G ^ 2) / (foCentres d k t).ncard ≤ A ^ 2 →
        HasFoAmplitude σ s (C * A) x t k G := by
  obtain ⟨C0, hC0, hsplit⟩ := foShell_lintegral_split d hs
  set c1 : ℝ := Real.sqrt (3 ^ d) with hc1
  set c2 : ℝ := Real.sqrt (3 ^ d * (1 + C0)) with hc2
  have hc10 : 0 ≤ c1 := Real.sqrt_nonneg _
  have hc20 : 0 ≤ c2 := Real.sqrt_nonneg _
  refine ⟨c1 + c2 + 1, by positivity, fun σ hσ x t k h G hG hGL hfin A hA hmean ↦ ?_⟩
  set Z := (finite_foCentres (d := d) h).toFinset with hZ
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦ cube (x + latticePt (k - 1) z) k with hQ
  set a : (Fin d → ℤ) → ℝ := fun z ↦ foCellSize σ s (x + latticePt (k - 1) z) k G with ha
  set U := cube x t with hU
  set N := (foCentres d k t).ncard with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast foShell_ncard_pos (d := d) h
  set v : ℝ := ((3 : ℝ) ^ k) ^ d with hv
  set V : ℝ := ((3 : ℝ) ^ t) ^ d with hV
  have hv0 : 0 < v := by positivity
  have hV0 : 0 < V := by positivity
  have hNv : (N : ℝ) * v ≤ 3 ^ d * V := foShell_ncard_mul_le h
  have hQvol : ∀ z, (volume (Q z)).toReal = v := fun z ↦ (compare_cube_domain _ k).2.2.2
  have hUvol : (volume U).toReal = V := (compare_cube_domain x t).2.2.2
  have hsum : ∑ z ∈ Z, a z ^ 2 ≤ N * A ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres (d := d) h),
      div_le_iff₀ hN0] at hmean
    exact hmean.trans_eq (mul_comm _ _)
  have hkey : ∑ z ∈ Z, v * (σ * a z) ^ 2 ≤ 3 ^ d * V * (σ * A) ^ 2 := by
    have e : ∑ z ∈ Z, v * (σ * a z) ^ 2 = v * σ ^ 2 * ∑ z ∈ Z, a z ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hNv (sq_nonneg (σ * A)))
  have hnorm0 : ∀ z, 0 ≤ normalizedL2On (Q z) (fun p ↦ vecNorm (G p)) := fun z ↦
    normalizedL2On_nonneg _ _
  have h3sk : (0 : ℝ) < (3 : ℝ) ^ (s * k) := Real.rpow_pos_of_pos three_pos _
  have hcell : ∀ z, σ * a z = normalizedL2On (Q z) (fun p ↦ vecNorm (G p)) +
      (3 : ℝ) ^ (s * k) * (fracSeminorm s (Q z) G).toReal := fun z ↦ by
    simp only [ha, foCellSize, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, hQ]
  -- the norm on `U`
  have hnormU : normalizedL2On U (fun p ↦ vecNorm (G p)) ≤ c1 * (σ * A) := by
    refine foShell_foNorm_le_of_cells h hG hGL (mul_nonneg hσ.le hA) ?_
    have h1 : ∑ z ∈ Z, normalizedL2On (Q z) (fun p ↦ vecNorm (G p)) ^ 2 ≤ ∑ z ∈ Z, (σ * a z) ^ 2 :=
      Finset.sum_le_sum fun z _ ↦ pow_le_pow_left₀ (hnorm0 z) (by
        rw [hcell]
        exact le_add_of_nonneg_right (mul_nonneg h3sk.le ENNReal.toReal_nonneg)) 2
    refine h1.trans ?_
    simp only [mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg σ)).trans_eq (by ring)
  have hUlint : (∫⁻ p in U, ENNReal.ofReal (vecNormSq (G p))) ≤
      ENNReal.ofReal (3 ^ d * V * (σ * A) ^ 2) := by
    rw [foShell_lintegral_vecNormSq hGL (by rw [hUvol]; exact hV0.ne'), hUvol]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (normalizedL2On_nonneg _ _) hnormU 2) hV0.le).trans_eq ?_
    rw [mul_pow c1, hc1, Real.sq_sqrt (by positivity)]
    ring
  -- the seminorm on `U`
  set τ : ℝ := (3 : ℝ) ^ (-(s * k)) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos three_pos _
  have hτsq : (3 : ℝ) ^ (-(2 * s * k)) = τ ^ 2 := by
    rw [hτ, ← Real.rpow_mul_natCast zero_le_three]
    congr 1
    push_cast
    ring
  have hτk : (3 : ℝ) ^ (s * k) * τ = 1 := by
    rw [hτ, ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
  have hUv : volume U ≠ 0 ∧ volume U ≠ ∞ := ⟨(volume_cube_pos x t).ne', (volume_cube_lt_top x t).ne⟩
  have hUofReal : volume U = ENNReal.ofReal V := by rw [← hUvol, ENNReal.ofReal_toReal hUv.2]
  have hnear : ∀ z ∈ Z, (∫⁻ p in Q z, ∫⁻ p' in Q z, ENNReal.ofReal (vecNormSq (G p - G p')) *
        ENNReal.ofReal (vecNorm (p - p')) ^ (-((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal (v * (σ * a z) ^ 2 * τ ^ 2) := by
    intro z hz
    have hQ0 : volume (Q z) ≠ 0 := (volume_cube_pos _ _).ne'
    have hQt : volume (Q z) ≠ ∞ := (volume_cube_lt_top _ _).ne
    have hf : fracSeminorm s (Q z) G ≠ ∞ := hfin z ((Set.Finite.mem_toFinset _).1 hz)
    have hle : (fracSeminorm s (Q z) G).toReal ≤ σ * a z * τ := by
      have h1 : (3 : ℝ) ^ (s * k) * (fracSeminorm s (Q z) G).toReal ≤ σ * a z := by
        rw [hcell]
        exact le_add_of_nonneg_left (hnorm0 z)
      have h2 := mul_le_mul_of_nonneg_right h1 hτ0.le
      rwa [mul_right_comm, hτk, one_mul] at h2
    rw [foShell_lintegral_eq_fracSeminorm hQ0 hQt, ← ENNReal.ofReal_toReal hQt, hQvol,
      ← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hv0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2) hv0.le
  have hdouble := hsplit x t k h G hG
  have hbound : volume U * fracSeminorm s U G ^ 2 ≤
      ENNReal.ofReal (V * (c2 * (σ * A) * τ) ^ 2) := by
    rw [← foShell_lintegral_eq_fracSeminorm hUv.1 hUv.2]
    refine hdouble.trans ?_
    refine (add_le_add (Finset.sum_le_sum hnear) (mul_le_mul' le_rfl hUlint)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ by positivity,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun z _ ↦ by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_mul, hτsq]
    refine (add_le_add (mul_le_mul_of_nonneg_right hkey (sq_nonneg τ)) le_rfl).trans_eq ?_
    rw [show (c2 * (σ * A) * τ) ^ 2 = c2 ^ 2 * (σ * A) ^ 2 * τ ^ 2 by ring, hc2,
      Real.sq_sqrt (by positivity)]
    ring
  have hfr : fracSeminorm s U G ≤ ENNReal.ofReal (c2 * (σ * A) * τ) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [ENNReal.ofReal_mul hV0.le, ← hUofReal] at hbound
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact (ENNReal.mul_le_mul_iff_right hUv.1 hUv.2).1 hbound
  have hfrfin : fracSeminorm s U G ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfr
  have hfr' : (fracSeminorm s U G).toReal ≤ c2 * (σ * A) * τ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hfr
  refine ⟨hGL, hfrfin, ?_, fun _ ↦ ?_⟩
  · have hmax : max ((t : ℝ) - k) 0 = (t : ℝ) - k :=
      max_eq_left (sub_nonneg.2 (by exact_mod_cast h))
    have e : (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) * foForcing σ s x t G =
        σ⁻¹ * ((3 : ℝ) ^ (s * k) * (fracSeminorm s U G).toReal) := by
      have e1 : (3 : ℝ) ^ (-(s * ((t : ℝ) - k))) * (3 : ℝ) ^ (s * t) = (3 : ℝ) ^ (s * k) := by
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      rw [hmax, foForcing, ← e1]
      ring
    rw [e]
    have h1 : σ⁻¹ * normalizedL2On U (fun p ↦ vecNorm (G p)) ≤ c1 * A := by
      rw [inv_mul_le_iff₀ hσ]
      exact hnormU.trans_eq (by ring)
    have h2 : σ⁻¹ * ((3 : ℝ) ^ (s * k) * (fracSeminorm s U G).toReal) ≤ c2 * A := by
      rw [inv_mul_le_iff₀ hσ]
      refine (mul_le_mul_of_nonneg_left hfr' h3sk.le).trans_eq ?_
      linear_combination (c2 * σ * A) * hτk
    refine (add_le_add h1 h2).trans ?_
    linarith only [hA]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, hmean.trans (pow_le_pow_left₀ hA ?_ 2)⟩
    exact le_mul_of_one_le_left hA (le_add_of_nonneg_left (add_nonneg hc10 hc20))

end AnomalousScaling.FirstOrder
