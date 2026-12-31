module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import ScalarMultifractal.Typical.Fluctuations.TestNorm
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Variance.Fresh.Geometry
import IntermittentField.Variance.Main.Basic
import IntermittentField.Variance.Main.Child
import IntermittentField.Variance.Main.Children
import IntermittentField.Variance.Fresh.Variance
import IntermittentField.Variance.Main.Fine
import Mathlib.Probability.Moments.Variance
import ScalarMultifractal.Typical.Fluctuations.Children
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Height.Gradient

/-! # The deviation of the single-cell averages from their mean (Lemma 10.9, Step 2)

Source: `sections/10b-heights.tex:100`. The average of `f` over the cells is replaced by its restart
on the children of scale `m - h`, whose variance is of order `3^{-dh}`, as children at a distance
are independent. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
  IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

private theorem integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {c : ℝ} (hc : ∫ ω, X ω ^ 2 ∂P ≤ c) : ∫ ω, |X ω| ∂P ≤ Real.sqrt c := by
  have h1 := variance_nonneg |X| P
  rw [variance_eq_sub hX.abs] at h1
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at h1
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- A bounded variable close in mean square to a variable that concentrates concentrates around its
mean. -/
private theorem deviation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) {c x y : ℝ} (hx : ∫ ω, (A ω - B ω) ^ 2 ∂P ≤ x)
    (hy : ∫ ω, (B ω - c) ^ 2 ∂P ≤ y) :
    ∫ ω, |A ω - ∫ ω', A ω' ∂P| ∂P ≤ 2 * (Real.sqrt x + Real.sqrt y) := by
  have hc : MemLp (fun _ : Ω ↦ c) 2 P := memLp_const c
  have h1 := integral_abs_le_sqrt (hA.sub hB) hx
  have h2 := integral_abs_le_sqrt (hB.sub hc) hy
  have iA := hA.integrable one_le_two
  have i1 := ((hA.sub hB).integrable one_le_two).abs
  have i2 := ((hB.sub hc).integrable one_le_two).abs
  have i3 : Integrable (fun ω ↦ |A ω - c|) P := (iA.sub (integrable_const c)).abs
  have h3 : ∫ ω, |A ω - c| ∂P ≤ Real.sqrt x + Real.sqrt y := by
    calc ∫ ω, |A ω - c| ∂P ≤ ∫ ω, (|A ω - B ω| + |B ω - c|) ∂P :=
          integral_mono i3 (i1.add i2) fun ω ↦ abs_sub_le _ _ _
      _ = _ := integral_add i1 i2
      _ ≤ _ := add_le_add h1 h2
  have h4 : |c - ∫ ω', A ω' ∂P| ≤ Real.sqrt x + Real.sqrt y := by
    rw [abs_sub_comm]
    calc |∫ ω', A ω' ∂P - c| = |∫ ω', (A ω' - c) ∂P| := by
          rw [integral_sub iA (integrable_const c)]; simp
      _ ≤ _ := abs_integral_le_integral_abs
      _ ≤ _ := h3
  calc ∫ ω, |A ω - ∫ ω', A ω' ∂P| ∂P ≤ ∫ ω, (|A ω - c| + |c - ∫ ω', A ω' ∂P|) ∂P :=
        integral_mono (iA.sub (integrable_const _)).abs (i3.add (integrable_const _)) fun ω ↦
          abs_sub_le _ _ _
    _ = ∫ ω, |A ω - c| ∂P + |c - ∫ ω', A ω' ∂P| := by
      rw [integral_add i3 (integrable_const _)]; simp
    _ ≤ _ := by linarith

/-- The ancestor of the cell `r` of the child `I` is the child. -/
private theorem descentCentre_fine {n k : ℤ} (hnk : n ≤ k) (I : Fin d → ℤ) {r : Fin d → ℤ}
    (hr : r ∈ cellIndex d n k) :
    descentCentre n (k + 2) (crvar2Fine n k I r) = latticePt k I := by
  have h := gndesc_cube_subset_cell hnk (x := (3 : ℤ) ^ (k - n).toNat • I) (y := crvar2Fine n k I r)
    (by simpa [crvar2Fine] using hr)
    (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  rw [crvar2_latticePt_smul hnk I] at h
  rw [descentCentre, add_sub_cancel_right, cellOf_eq_of_mem h]

/-- The restarted average is the average over the children of functions of their families. -/
private theorem restart_eq (M : ABKModel d) [NeZero d] {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m)
    (f : Mat d → ℝ)
    (ω : ℤ → ShellField d) :
    cellAvg (cellIndex d n (m - 2))
      (fun y ↦
      f (cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)) =
      cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
        crvar2Avg n k (fun _ ↦ 1) f I (crvar2Cell M n k I ω) 0 := by
  rw [crvar2_cellAvg_group hnk (by omega)]
  simp only [crvar2Equiv_val, descentCentre_fine hnk _ (Subtype.coe_prop _), crvar2Avg, crvar2Cell,
    add_zero, mul_one, one_mul]

/-- The restarted average is within `(C 3^{-dh})^{1/2} sup |f|` of its mean in mean square. -/
private theorem restart_variance (M : ABKModel d) [NeZero d] {cstar γ : ℝ}
    (hM : IsShellModel M γ cstar) {n k m : ℤ} (hnk : n ≤ k)
    (hkm : k + 2 ≤ m) {f : Mat d → ℝ} (hf : Measurable f) {S : ℝ} (hS : ∀ A, |f A| ≤ S) {D : ℕ}
    (hD : 1 + Real.sqrt d ≤ D) :
    ∃ c : ℝ, ∫ ω, (cellAvg (cellIndex d n (m - 2)) (fun y ↦
      f (cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)) - c) ^
        2 ∂M.P.toMeasure ≤
        (2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d * S ^ 2 := by
  classical
  let : Fintype (cellIndex d k (m - 2)) := (finite_cellIndex d k (m - 2)).fintype
  have : Nonempty (cellIndex d k (m - 2)) := ⟨⟨0, crvar2_zero_mem k (m - 2)⟩⟩
  let X (I : cellIndex d k (m - 2)) (ω : ℤ → ShellField d) : ℝ :=
    crvar2Avg n k (fun _ ↦ 1) f I (crvar2Cell M n k I ω) 0
  have mX (I) : AEMeasurable (X I) M.P.toMeasure :=
    crvar2_aemeasurable_avg M hnk _ hf I aemeasurable_const
  have bX (I ω) : |X I ω| ≤ S := crvar2_abs_avg_le (fun _ ↦ by simp) hS I _ 0
  have mφ (I : cellIndex d k (m - 2)) : Measurable fun u ↦ crvar2Avg n k (fun _ ↦ 1) f I u 0 :=
    (crvar2_measurable_avg (n := n) (k := k) (fun _ ↦ 1) hf I).comp
      (measurable_id.prodMk measurable_const)
  have key := Variance.variance_average_le_of_range (fun I ↦
    MemLp.of_bound (mX I).aestronglyMeasurable S (.of_forall (bX I)))
    (sq_nonneg S)
    (fun I ↦ (variance_le_sq_of_bounded (.of_forall fun ω ↦ abs_le.1 (bX I ω)) (mX I)).trans_eq (by
      ring))
    (fun I J ↦ ∀ i, |(J : Fin d → ℤ) i - (I : Fin d → ℤ) i| ≤ (D : ℤ) * 3 ^ (k + 2 - k).toNat)
    (p := (2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d)
    (fun I ↦ by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_assoc] using
        Variance.freshShell_card_neighbors_le (d := d) (n := k) (l := m - 2) (s := k + 2) (by omega)
          (by omega) D I)
    fun I J h ↦ (crvar2_indepFun_children M hM hnk hD h).comp (mφ I) (mφ J)
  rw [variance_eq_integral ((Finset.aemeasurable_fun_sum _ fun I _ ↦ mX I).div_const _)] at key
  refine ⟨∫ ω, (∑ I, X I ω) / Fintype.card (cellIndex d k (m - 2)) ∂M.P.toMeasure,
    le_of_eq_of_le ?_ key⟩
  simp only [restart_eq M hnk hkm f, crvar2_cellAvg_eq, inv_mul_eq_div, X]

/-- The mean square distance between the average and the restarted average. -/
private theorem restart_error (M : ABKModel d) [NeZero d] {n k m : ℤ} (hnk : n ≤ k)
    (hkm : k + 2 ≤ m) {f : Mat d → ℝ}
    (hf : ContDiff ℝ 4 f) (hfn : testNorm f ≠ ∞) {c : ℝ} (hc : 0 ≤ c)
    (hap : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω))
            ∂M.P.toMeasure ≤ ENNReal.ofReal c) :
    MemLp (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) 2
      M.P.toMeasure ∧
    MemLp (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)) 2
        M.P.toMeasure ∧
    ∫ ω, (cellAvg (cellIndex d n (m - 2)) (fun y ↦
      f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d n (m - 2)) fun y ↦
        f (cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)) ^ 2
          ∂M.P.toMeasure ≤
      (testNorm f).toReal ^ 2 * c := by
  have hfinK := finite_cellIndex d k (m - 2)
  have hfinN := finite_cellIndex d n (m - 2)
  have hfm := measurable_test hf.continuous
  set S := (testNorm f).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS := abs_le_testNorm hfn
  have mA : AEMeasurable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure :=
    gndesc_aemeasurable_cellAvg hfinN fun y ↦
      hfm.comp_aemeasurable (aemeasurable_cell M (by omega) y)
  have mB : AEMeasurable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω))
        M.P.toMeasure := by
    simp only [restart_eq M hnk hkm f]
    exact gndesc_aemeasurable_cellAvg hfinK fun I ↦ crvar2_aemeasurable_avg M hnk _ hfm I
      aemeasurable_const
  refine ⟨MemLp.of_bound mA.aestronglyMeasurable S (.of_forall fun ω ↦
    crvar2_abs_cellAvg_le hfinN hS0 fun y ↦ hS _),
    MemLp.of_bound mB.aestronglyMeasurable S (.of_forall fun ω ↦
      crvar2_abs_cellAvg_le hfinN hS0 fun y ↦ hS _),
    crvar2_integral_le (by positivity) (fun ω ↦ sq_nonneg _)
      ((mA.sub mB).pow_const 2).aestronglyMeasurable ?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl hap)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := crvar2_cellAvg_sq_sub_le_of hfinN (w := fun _ ↦ 1) (fun _ ↦ by simp) (ψ := f)
    (c := S ^ 2)
    (X := fun y ↦ cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
    (Y := fun y ↦ cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y)
      (cube (latticePt n y) n) ω)
    (g := fun y ↦ matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω)
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω))
          fun y ↦ by
    rw [pgstep_matInner_self, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_testNorm hf hfn _ _) 2
  simpa only [one_mul] using h1

/-- **The deviation from the mean** (Step 2 of Lemma 10.9), at positive viscosity. -/
theorem exists_viscous_test_deviation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 + j₁ * blockLength κ γ ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      ∀ f : Mat d → ℝ, ContDiff ℝ 4 f → testNorm f ≠ ∞ →
        haveI := neZero_of_model M
        ∫ ω, |cellAvg (cellIndex d n (m - 2))
          (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
            ∫ ω', cellAvg (cellIndex d n (m - 2))
              (fun y ↦ f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω')) ∂M.P.toMeasure|
          ∂M.P.toMeasure ≤
          C * (testNorm f).toReal * Real.exp (C * height M.nu γ cstar m n) *
            (Real.sqrt (γ * blockLength κ γ) + (3 : ℝ) ^ (-(d * blockLength κ γ / 2 : ℝ))) := by
  obtain ⟨J₁, H1⟩ := exists_child_difference d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨A, γ₁, hA, hγ₁, H1⟩ := H1 J j₀ j₁ hJ hJ1 hj₀ hj₁
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  obtain ⟨D, hD⟩ := exists_nat_ge (1 + Real.sqrt d)
  set G : ℝ := (2 * (D : ℝ) + 1) ^ d * 9 ^ d with hG
  have hG0 : 0 < G := by positivity
  refine ⟨2 * Real.sqrt A + 2 * Real.sqrt G + 1, min γ₁ γ₃, by positivity, by positivity,
    fun γ hγ hle M hM hrot n m hnm hρ f hf hfn ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh1, -, -⟩ := H3 γ hγ hle.2
  have := neZero_of_model M
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have h1 := H1 γ hγ hle.1 M hM hrot n m hnm hρ
  have hj : (4 : ℤ) * blockLength κ γ ≤ j₁ * blockLength κ γ :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hH : 0 ≤ height M.nu γ cstar m n := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  set h : ℤ := blockLength κ γ
  set H := height M.nu γ cstar m n
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k + 2 = m - h := ⟨m - h - 2, by ring⟩
  rw [← hk] at h1
  have hh0 : (0 : ℝ) < h := by linarith
  have hγh0 : 0 < γ * h := by positivity
  obtain ⟨mA, mB, e1⟩ := restart_error M (k := k) (by omega) (by omega) hf hfn (by positivity) h1
  obtain ⟨c, e2⟩ := restart_variance M hM (n := n) (k := k) (m := m) (by omega) (by omega)
    (measurable_test hf.continuous)
    (abs_le_testNorm hfn) hD
  refine (deviation_le mA mB e1 e2).trans ?_
  set Q : ℝ := (testNorm f).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have s1 : Real.sqrt (Q ^ 2 * (A * (γ * h) * Real.exp (3 / 2 * H))) ≤
    Q * (Real.sqrt A * Real.sqrt (γ * h) * Real.exp H) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hγh0.le, ← Real.exp_nat_mul]
    gcongr
    push_cast
    linarith
  have s2 : Real.sqrt ((2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d * Q ^ 2) ≤
      Q * (Real.sqrt G * (3 : ℝ) ^ (-(d * h / 2 : ℝ))) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_eq ?_⟩
    have e : ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d = 9 ^ d * ((3 : ℝ) ^ (-(d * h / 2 : ℝ))) ^ 2 := by
      rw [show k + 2 - (m - 2) = 2 + -h by omega, zpow_add₀ (by norm_num), mul_pow,
        ← Real.rpow_natCast ((3 : ℝ) ^ (-(d * h / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_intCast 3 (-h), ← Real.rpow_natCast ((3 : ℝ) ^ ((-h : ℤ) : ℝ)) d,
          ← Real.rpow_mul (by norm_num)]
      push_cast
      norm_num
      ring_nf
    rw [mul_pow, mul_pow, Real.sq_sqrt hG0.le, e, hG]
    ring
  set u := Real.sqrt (γ * h)
  set v := (3 : ℝ) ^ (-(d * h / 2 : ℝ))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 < v := by positivity
  set C := 2 * Real.sqrt A + 2 * Real.sqrt G + 1 with hC
  have a0 := Real.sqrt_nonneg A
  have g0 := Real.sqrt_nonneg G
  have x1 : Real.exp H ≤ Real.exp (C * H) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left hH (by linarith))
  have x2 : 1 ≤ Real.exp (C * H) := Real.one_le_exp (by positivity)
  have t1 : 2 * Real.sqrt A * Q * (u * Real.exp H) ≤ C * Q * (u * Real.exp (C * H)) := by
    gcongr
    linarith
  have t2 : 2 * Real.sqrt G * Q * (v * 1) ≤ C * Q * (v * Real.exp (C * H)) := by
    gcongr
    linarith
  linarith

end ScalarMultifractal.Typical.Fluctuations
