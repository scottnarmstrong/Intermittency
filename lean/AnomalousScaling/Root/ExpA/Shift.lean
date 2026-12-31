module

public import AnomalousScaling.Root.ExpA.Far
public import AnomalousScaling.Root.ExpA.ShellMean
public import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.LocalStability.Defs.Field
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The constant shift in the near-root expansion (07:299–305) -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- The shift θ used in the near comparison. -/
@[expose] noncomputable def rootShiftSize (M : ABKModel d) (V : Window d)
    (x : Vec d) (i L : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal ((Annealed.sigmaBar M V.scale : ℝ)⁻¹ * matrixOperatorNorm
    (rootCutoffShift M.nu (V.rot : Mat d) x i L ω - volumeAverageMat V.bigCube
      (fun z ↦ coeffField M.nu L ω z - coeffField M.nu V.scale ω z)))

theorem measurable_rootShiftSize_outside (M : ABKModel d) (V : Window d) (x : Vec d)
    {i L : ℤ} (hi : V.scale ≤ i) (hL : V.scale ≤ L) :
    Measurable[outsideSigma M V] (rootShiftSize M V x i L) := by
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V
  have h₁ : Measurable fun ω ↦ rootCutoffShift M.nu (V.rot : Mat d) x i L ω :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
      measurable_rootCutoffShift_outside M V x hi L M.nu a b
  have hG := rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)
  have h₂ : Measurable fun ω ↦ volumeAverageMat V.bigCube
      (fun z ↦ coeffField M.nu L ω z - coeffField M.nu V.scale ω z) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
      measurable_rootCutoffDiff_average_outside M V le_rfl hL M.nu hG.1.measurableSet hG.2.1 a b
  have hsub : Measurable fun ω ↦ rootCutoffShift M.nu (V.rot : Mat d) x i L ω -
      volumeAverageMat V.bigCube (fun z ↦ coeffField M.nu L ω z - coeffField M.nu V.scale ω z) :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp h₁)).sub
        ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp h₂))
  exact ENNReal.measurable_ofReal.comp
    ((continuous_matrixOperatorNorm.measurable.comp hsub).const_mul _)

private theorem expA_shift_box [NeZero d] (V : Window d) :
    let p := matVecMul (V.rot : Mat d) V.centre
    let A := (2 * (rhoC d + 1) + 2) * Real.sqrt d
    0 ≤ A ∧ V.bigCube ⊆ Metric.closedBall p (A * (3 : ℝ) ^ V.scale) ∧
      ∀ (x : Vec d) (i : ℤ), V.scale ≤ i → V.IsNear (rotCube (V.rot : Mat d) x i) →
        rotCube (V.rot : Mat d) x i ⊆ Metric.closedBall p (A * (3 : ℝ) ^ i) := by
  intro p A
  have hρ : 0 < rhoC d + 1 := by unfold rhoC rho2; positivity
  have hρ' : rho2 d ≤ rhoC d + 1 := by unfold rhoC; linarith
  have hp : p ∈ V.nbhd (rhoC d + 1) := by
    refine ⟨p, V.centre_mem_carrier, ?_⟩
    rw [sub_self]
    have h : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    rw [h]
    exact mul_pos (mul_pos hρ (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)))
      (zpow_pos three_pos _)
  have hbound (y : Vec d) (hy : y ∈ V.nbhd (rhoC d + 1)) :
      ‖y - p‖ ≤ (2 * (rhoC d + 1) + 1) * Real.sqrt d * (3 : ℝ) ^ V.scale :=
    (norm_vec_le_vecNorm _).trans (rootNear_vecNorm_sub_le_of_mem_nbhd V hy hp)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨hA, fun y hy ↦ Metric.mem_closedBall.2 ?_, fun x i hi hnear y hy ↦ Metric.mem_closedBall.2 ?_⟩
  · refine (hbound y (V.bigCube_subset hy)).trans ?_
    dsimp only [A]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg d) (zpow_nonneg zero_le_three V.scale)]
  · obtain ⟨u, hu, hun⟩ := hnear
    have hdiam : ‖y - u‖ ≤ Real.sqrt d * (3 : ℝ) ^ i := by
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨u', hu', rfl⟩ := hu
      refine (norm_vec_le_vecNorm _).trans ?_
      rw [show matVecMul (V.rot : Mat d) y' - matVecMul (V.rot : Mat d) u' =
        matVecMul (V.rot : Mat d) (y' - u') from (Matrix.mulVec_sub _ _ _).symm,
        vecNorm_matVecMul_orthogonal V.rot.2]
      refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d))
      rw [show y' - u' = (y' - x) - (u' - x) by abel]
      exact (norm_sub_le _ _).trans (by
        linarith only [mem_cube_iff_norm_sub_lt.1 hy', mem_cube_iff_norm_sub_lt.1 hu'])
    have hu' := hbound u (V.nbhd_mono hρ' hun)
    have hscale : (3 : ℝ) ^ V.scale ≤ (3 : ℝ) ^ i := zpow_le_zpow_right₀ (by norm_num) hi
    have hscale' := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ (2 * (rhoC d + 1) + 1) * Real.sqrt d by positivity)
    have ht := norm_add_le (y - u) (u - p)
    rw [sub_add_sub_cancel] at ht
    dsimp only [A]
    rw [dist_eq_norm]
    linarith only [ht, hdiam, hu', hscale']

private theorem expA_band_average {ν : ℝ} {a b : ℤ} (hab : a ≤ b) {G : Set (Vec d)}
    (hG : Bornology.IsBounded G) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) :
    volumeAverageMat G (fun z ↦ coeffField ν b ω z - coeffField ν a ω z) =
      ∑ k ∈ Finset.Ioc a b, volumeAverageMat G (fun z ↦ ω k z) := by
  ext i j
  simp only [volumeAverageMat, volumeAverage, Matrix.sum_apply,
    AnomalousScaling.LocalStability.coeffField_sub_coeffField hω hab]
  rw [integral_finsetSum, Finset.mul_sum]
  intro k _
  have hc : Continuous (fun z ↦ ω k z) := (ω k).1.1.continuous
  exact ((hc.matrix_elem i j).continuousOn.integrableOn_compact
    hG.isCompact_closure).mono_set subset_closure

open scoped Matrix.Norms.L2Operator in
private theorem expA_shift_norm_le (M : ABKModel d) (V : Window d) (x : Vec d) {i L : ℤ}
    (hi : V.scale ≤ i) (hL : V.scale ≤ L) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) :
    let Q := rotCube (V.rot : Mat d) x i
    let G := V.bigCube
    let j := min i L
    matrixOperatorNorm (rootCutoffShift M.nu (V.rot : Mat d) x i L ω - volumeAverageMat G
        (fun z ↦ coeffField M.nu L ω z - coeffField M.nu V.scale ω z)) ≤
      (∑ k ∈ Finset.Ioc V.scale j, matrixOperatorNorm (volumeAverageMat G (fun z ↦ ω k z))) +
      ∑ k ∈ Finset.Ioc j L,
        matrixOperatorNorm (volumeAverageMat Q (fun z ↦ ω k z) -
          volumeAverageMat G (fun z ↦ ω k z)) := by
  intro Q G j
  have hGb : Bornology.IsBounded G := (rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)).2.1
  have hQb : Bornology.IsBounded Q := (rotCube_isDomain V.rot.2 x i).2.1
  rw [expA_band_average (ν := M.nu) hL hGb hω]
  rcases le_or_gt i L with h | h
  · dsimp only [j]
    rw [min_eq_left h, rootCutoffShift, ite_eq_left h, expA_band_average (ν := M.nu) h hQb hω]
    change matrixOperatorNorm (_ - _) ≤ _
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hi h, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib]
    simp only [matrixOperatorNorm_eq_l2_opNorm]
    refine (norm_sub_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
  · dsimp only [j]
    rw [min_eq_right h.le, rootCutoffShift, ite_eq_right (not_le_of_gt h),
      Finset.Ioc_self, Finset.sum_empty, add_zero, zero_sub]
    simp only [matrixOperatorNorm_eq_l2_opNorm, norm_neg]
    exact norm_sum_le _ _

private theorem expA_discount_sum (j L : ℤ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ k ∈ Finset.Ioc j L, r ^ (k - j).toNat) ≤ (1 - r)⁻¹ := by
  classical
  have hi : Set.InjOn (fun k : ℤ ↦ (k - j).toNat) (↑(Finset.Ioc j L)) := by
    intro a ha b hb he
    have ha' := (Finset.mem_Ioc.1 (Finset.mem_coe.1 ha)).1
    have hb' := (Finset.mem_Ioc.1 (Finset.mem_coe.1 hb)).1
    change (a - j).toNat = (b - j).toNat at he
    omega
  rw [← Finset.sum_image (f := fun n : ℕ ↦ r ^ n) hi]
  exact ((summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun n _ ↦ pow_nonneg hr n)).trans_eq
    (tsum_geometric_of_lt_one hr hr')

private theorem expA_eLpNorm_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ℤ) (X : ℤ → Ω → ℝ≥0∞) (hX : ∀ k ∈ I, Measurable (X k))
    (W : ℤ → ℝ) (hW : ∀ k ∈ I, 0 ≤ W k) {q K : ℝ} (hq : 1 ≤ q)
    (hK₀ : 0 ≤ K) (hK : ∀ k ∈ I, eLpNorm (X k) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω ↦ ∑ k ∈ I, ENNReal.ofReal (W k) * X k ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((∑ k ∈ I, W k) * K) := by
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  change eLpNorm (fun ω ↦ ∑ k ∈ I, ENNReal.ofReal (W k) * X k ω) _ μ ≤ _
  rw [show (fun ω ↦ ∑ k ∈ I, ENNReal.ofReal (W k) * X k ω) =
    ∑ k ∈ I, (fun ω ↦ ENNReal.ofReal (W k) * X k ω) by
      funext ω; rw [Finset.sum_apply]]
  refine (eLpNorm_sum_le h).trans ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ mul_nonneg (hW k hk) hK₀)]
  exact Finset.sum_le_sum fun k hk ↦ by
    rw [rootMoment_const_mul (hX k hk) (zero_lt_one.trans_le hq),
      ENNReal.ofReal_mul (hW k hk)]
    exact mul_le_mul_right (hK k hk) _

/-- The moments of the near shift, with linear growth in the gap min(i,L) − c.
The low shells are averaged only on the small cube G_V. -/
theorem rootShiftSize_moment (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (V : Window d) (x : Vec d) (i L : ℤ), V.scale ≤ i → V.scale ≤ L →
          V.IsNear (rotCube (V.rot : Mat d) x i) →
          ∀ q : ℝ, 1 ≤ q →
            eLpNorm (rootShiftSize M V x i L) (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (C * (1 + ((min i L : ℤ) : ℝ) - V.scale) *
                (3 : ℝ) ^ (M.gamma * (((min i L : ℤ) : ℝ) - V.scale)) * Real.sqrt (q * M.gamma)) := by
  let A := (2 * (rhoC d + 1) + 2) * Real.sqrt d
  let D := 2 * Real.sqrt d * A
  let r := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hD : 0 ≤ D := by unfold D A rhoC rho2; positivity
  obtain ⟨Cm, hCm, hm⟩ := eLpNorm_shellSize_box_le d A
  obtain ⟨_, γ₀, _, hγ₀, hg⟩ := sigmaBar_root_bounds d hc
  let U := 2 * (Real.sqrt cstar)⁻¹
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let K := Cm * (1 + D * (1 - r)⁻¹) * U
  refine ⟨max 1 K, γ₀, le_max_left _ _, hγ₀, fun M hM hγ V x i L hi hL hnear q hq ↦ ?_⟩
  let γ := M.gamma
  have hγ0 : 0 < γ := M.shellPrefix.gamma_pos
  have hγ4 : γ ≤ 1 / 4 := M.shellPrefix.gamma_le_quarter
  let c := V.scale
  let j := min i L
  have hcj : c ≤ j := le_min hi hL
  let p := matVecMul (V.rot : Mat d) V.centre
  let Q := rotCube (V.rot : Mat d) x i
  let G := V.bigCube
  let S (l : ℤ) := Metric.closedBall p (A * (3 : ℝ) ^ l)
  have hb := expA_shift_box V
  have hG : G ⊆ S c := hb.2.1
  have hQ : Q ⊆ S i := hb.2.2 x i hi hnear
  have hvQ : (volume Q).toReal ≠ 0 := by
    rw [volume_toReal_rotCube V.rot.2]
    positivity
  have hvG : (volume G).toReal ≠ 0 := by
    change (volume (rotCube (V.rot : Mat d) V.centre (V.scale + cG d))).toReal ≠ 0
    rw [volume_toReal_rotCube V.rot.2]
    positivity
  let X (l k : ℤ) (ω : ℤ → ShellField d) := shellSize γ k (S l) (ω k)
  have hXpi (l k : ℤ) : Measurable (X l k) := (measurable_shellSize γ k _).comp (measurable_pi_apply k)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hXm (l k : ℤ) : Measurable (X l k) := (hXpi l k).mono (pi_le_completedSigma M) le_rfl
  have hX (l k : ℤ) (hlk : l ≤ k) :
      eLpNorm (X l k) (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (Cm * Real.sqrt q) := by
    rw [eLpNorm_completedLaw M (hXpi l k).aemeasurable]
    exact hm M p l k hlk q hq
  let a := (Annealed.sigmaBar M c : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (j : ℝ))
  have ha : 0 ≤ a := by
    exact mul_nonneg (inv_nonneg.2 (Provider.Orlicz.sigmaBar_pos M c).le)
      (Real.rpow_nonneg zero_le_three _)
  have hscale : a ≤ U * Real.sqrt γ * (3 : ℝ) ^ (γ * ((j : ℝ) - c)) := by
    have h := (hg M hM hγ c c le_rfl).1
    have he : a = ((Annealed.sigmaBar M c : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (c : ℝ))) *
        (3 : ℝ) ^ (γ * ((j : ℝ) - c)) := by
      dsimp only [a]
      rw [mul_assoc, ← Real.rpow_add three_pos]
      congr 2
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg zero_le_three _)
  let Y (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc c j, ENNReal.ofReal a * X c k ω
  let Z (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc j L,
    ENNReal.ofReal (a * D * r ^ (k - j).toNat) * X j k ω
  have hYZ : ∀ᵐ ω ∂completedLaw M, rootShiftSize M V x i L ω ≤ Y ω + Z ω := by
    have hgood : ∀ᵐ ω ∂completedLaw M, Cutoff.LowerTailGood ω := by
      exact Cutoff.ae_lowerTailGood M
    filter_upwards [hgood] with ω hω
    let B : ℝ := (Annealed.sigmaBar M c : ℝ)⁻¹
    have hB : 0 ≤ B := inv_nonneg.2 (Provider.Orlicz.sigmaBar_pos M c).le
    have hshift := mul_le_mul_of_nonneg_left (expA_shift_norm_le M V x hi hL ω hω) hB
    refine (ENNReal.ofReal_le_ofReal hshift).trans ?_
    change ENNReal.ofReal (B * (_ + _)) ≤ _
    rw [mul_add, ENNReal.ofReal_add
      (mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _))
      (mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _)),
      Finset.mul_sum, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hB (matrixOperatorNorm_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hB (matrixOperatorNorm_nonneg _))]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) (Finset.sum_le_sum fun k hk ↦ ?_)
    · have hkj := (Finset.mem_Ioc.1 hk).2
      have hh := norm_shell_average_le hvG hG (isCompact_closedBall _ _) γ k (ω k)
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hB)).trans ?_
      refine le_trans (b := ENNReal.ofReal (a * (X c k ω).toReal)) (ENNReal.ofReal_le_ofReal ?_) ?_
      · change B * (_ * (X c k ω).toReal) ≤ a * (X c k ω).toReal
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hγ0.le)) hB) ENNReal.toReal_nonneg
      · rw [ENNReal.ofReal_mul ha]
        exact mul_le_mul_right ENNReal.ofReal_toReal_le _
    · have hkj := (Finset.mem_Ioc.1 hk).1
      have hkL := (Finset.mem_Ioc.1 hk).2
      have hij : i = j := by dsimp only [j] at hkj ⊢; omega
      have hQ' : Q ⊆ S j := hij ▸ hQ
      have hG' : G ⊆ S j := hG.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hcj) hb.1))
      have hh := norm_shell_average_diff_le hvQ hvG (mul_nonneg hb.1 (zpow_nonneg zero_le_three j))
        hQ' hG' γ k (ω k)
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hB)).trans ?_
      have hexp : (3 : ℝ) ^ (γ * (k : ℝ)) * ((3 : ℝ) ^ j / (3 : ℝ) ^ k) ≤
          (3 : ℝ) ^ (γ * (j : ℝ)) * r ^ (k - j).toNat := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_sub three_pos,
          ← Real.rpow_add three_pos, show r = _ from rfl, ← Real.rpow_mul_natCast zero_le_three,
          ← Real.rpow_add three_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
        have hjk : (j : ℝ) ≤ k := by exact_mod_cast hkj.le
        nlinarith only [mul_nonneg (sub_nonneg.2 hjk) (show 0 ≤ 1 / 2 - γ by linarith only [hγ4])]
      refine le_trans (b := ENNReal.ofReal (a * D * r ^ (k - j).toNat * (X j k ω).toReal))
        (ENNReal.ofReal_le_ofReal ?_) ?_
      · change B * (2 * (Real.sqrt d * (A * (3 : ℝ) ^ j)) * ((3 : ℝ) ^ (γ * k) / 3 ^ k) *
            (X j k ω).toReal) ≤ a * D * r ^ (k - j).toNat * (X j k ω).toReal
        calc
          _ = B * D * ((3 : ℝ) ^ (γ * (k : ℝ)) * (3 ^ j / 3 ^ k)) * (X j k ω).toReal := by
            dsimp only [D]
            ring
          _ ≤ B * D * ((3 : ℝ) ^ (γ * (j : ℝ)) * r ^ (k - j).toNat) *
              (X j k ω).toReal := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp (mul_nonneg hB hD)) ENNReal.toReal_nonneg
          _ = _ := by dsimp only [a, B]; ring
      · rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  have hY := expA_eLpNorm_weighted_sum (Finset.Ioc c j) (X c) (fun k _ ↦ hXm c k) (fun _ ↦ a)
    (fun _ _ ↦ ha) hq (by positivity) (fun k hk ↦ hX c k (Finset.mem_Ioc.1 hk).1.le)
  have hZ := expA_eLpNorm_weighted_sum (Finset.Ioc j L) (X j) (fun k _ ↦ hXm j k)
    (fun k ↦ a * D * r ^ (k - j).toNat) (fun _ _ ↦ by positivity) hq (by positivity)
    (fun k hk ↦ hX j k (Finset.mem_Ioc.1 hk).1.le)
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hmeas := (measurable_rootShiftSize_outside M V x hi hL).mono
    (outsideSigma_le_completedSigma M V) le_rfl
  have hmono := eLpNorm_mono_enorm_ae (g := fun ω ↦ Y ω + Z ω) (p := ENNReal.ofReal q)
    hmeas.aemeasurable.aestronglyMeasurable (by simpa only [enorm_eq_self] using hYZ)
  refine (hmono.trans (eLpNorm_add_le (f := Y) (g := Z) hp)).trans ?_
  refine (add_le_add hY hZ).trans ?_
  have hdj : 0 ≤ ((j : ℝ) - c) := sub_nonneg.2 (by exact_mod_cast hcj)
  have hcount : ((Finset.Ioc c j).card : ℝ) = (j : ℝ) - c := by
    rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hcj), Int.cast_sub]
  rw [Finset.sum_const, nsmul_eq_mul, hcount, ← Finset.mul_sum,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum := expA_discount_sum j L hr0 hr1
  have hm0 : 0 ≤ Cm * Real.sqrt q := by positivity
  calc
    _ ≤ ((j : ℝ) - c) * a * (Cm * Real.sqrt q) + a * D * (1 - r)⁻¹ * (Cm * Real.sqrt q) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (mul_nonneg ha hD)) hm0) _
    _ ≤ (1 + ((j : ℝ) - c)) * (Cm * (1 + D * (1 - r)⁻¹)) * a * Real.sqrt q := by
      nlinarith only [mul_nonneg hdj (show 0 ≤ Cm * (D * (1 - r)⁻¹) * a * Real.sqrt q by positivity),
        show 0 ≤ Cm * a * Real.sqrt q by positivity]
    _ ≤ (1 + ((j : ℝ) - c)) * (Cm * (1 + D * (1 - r)⁻¹)) *
        (U * Real.sqrt γ * (3 : ℝ) ^ (γ * ((j : ℝ) - c))) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) (Real.sqrt_nonneg q)
    _ = K * (1 + ((j : ℝ) - c)) * (3 : ℝ) ^ (γ * ((j : ℝ) - c)) * Real.sqrt (q * γ) := by
      rw [Real.sqrt_mul (zero_le_one.trans hq)]
      dsimp only [K]
      ring
    _ ≤ _ := by
      change _ ≤ max 1 K * (1 + (j : ℝ) - (c : ℝ)) *
        (3 : ℝ) ^ (γ * ((j : ℝ) - c)) * Real.sqrt (q * γ)
      rw [show 1 + (j : ℝ) - (c : ℝ) = 1 + ((j : ℝ) - c) by ring]
      gcongr
      exact le_max_right _ _

end AnomalousScaling.Root
