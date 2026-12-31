module

public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import QuenchedIntermittency.Separation.Growth.Main.Rescale
import QuenchedIntermittency.Common.FaceAverage.Estimate
import AnomalousScaling.TwoLevel.A1.FractionalSum
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Prelim.Compare.OffGrid
import IntermittentField.Second.Frac.Mul
import IntermittentField.Second.Frac.Energy

/-! # The cell gradient readout from a small affine excess

Proposition 10.3, Step 5, uses interior face averages on the unit cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped ENNReal Pointwise

namespace QuenchedIntermittency.Separation

private theorem qigrowC_unit_linear_fractional (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Vec d,
      fracSeminorm (2 / 3) (cube (0 : Vec d) 0)
          (fun x ↦ Pi.single (0 : Fin d) (vecDot ξ x)) ≤
        ENNReal.ofReal (B * vecNorm ξ) := by
  obtain ⟨K, hK, hmul⟩ := IntermittentField.sofrac_mul_le (d := d) (s := 2 / 3) (by norm_num)
  let U := cube (0 : Vec d) 0
  let e : Vec d := basisVec 0
  have he : e ⬝ᵥ e = 1 := vecNormSq_basisVec _
  have he' : vecNorm e = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, show vecNormSq e = 1 from he, one_pow]
  let R := Real.sqrt (d : ℝ)
  refine ⟨K * (R + 1), by positivity, ?_⟩
  intro ξ
  let F (x : Vec d) := vecDot ξ x • e
  have hnorm (x : Vec d) : vecNorm (F x) = |vecDot ξ x| := by
    change vecNorm (vecDot ξ x • e) = _
    rw [chain_vecNorm_smul, he', mul_one]
  have hbound (x : Vec d) (hx : x ∈ U) : vecNorm (F x) ≤ R * vecNorm ξ := by
    rw [hnorm]
    have hz : (0 : Vec d) ∈ U := IntermittentField.sofrac_mem_cube.mpr (by intro i; norm_num)
    have h := IntermittentField.sofrac_vecNorm_sub_sq_le hx hz
    rw [sub_zero] at h
    exact (abs_vecDot_le_vecNorm_mul_vecNorm ξ x).trans
      ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h) (vecNorm_nonneg _)).trans_eq (mul_comm ..))
  have hlip (x : Vec d) (_hx : x ∈ U) (y : Vec d) (_hy : y ∈ U) :
      vecNorm (F x - F y) ≤ vecNorm ξ * vecNorm (x - y) := by
    rw [show F x - F y = F (x - y) by simp only [F, vecDot_sub_right, sub_smul], hnorm]
    exact abs_vecDot_le_vecNorm_mul_vecNorm _ _
  have hvol : volume U = 1 := IntermittentField.sofrac_volume_cube
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 (by rw [hvol]; exact ENNReal.one_ne_top)
  let : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) := ‹IsFiniteMeasure (volume.restrict U)›
  have hz : fracSeminorm (2 / 3) U (fun _ ↦ e) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  obtain ⟨hfin, hb⟩ := hmul (fun _ ↦ 1) F e (R * vecNorm ξ) (vecNorm ξ)
    he (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _)
    (memLp_const _) hbound hlip (by
      change (fracSeminorm (2 / 3) U (fun _ ↦ (1 : ℝ) • e)) ≠ ⊤
      simpa only [one_smul, hz] using ENNReal.zero_ne_top)
  have heNorm : fracFullNorm (2 / 3) 0 U (fun _ ↦ e) = 1 := by
    rw [fracFullNorm, hz]
    simp only [show vecNormSq e = 1 from he, Int.cast_zero, mul_zero, neg_zero,
      Real.rpow_zero, one_mul, ENNReal.toReal_zero, add_zero]
    have hv : (volume U).toReal ≠ 0 := by rw [hvol, ENNReal.toReal_one]; exact one_ne_zero
    rw [compare_average_const hv, Real.sqrt_one]
  simp only [one_smul] at hb hfin
  change _ ≤ K * (R * vecNorm ξ + vecNorm ξ) * fracFullNorm (2 / 3) 0 U (fun _ ↦ e) at hb
  rw [heNorm, mul_one] at hb
  have hreal : (fracSeminorm (2 / 3) U F).toReal ≤ K * (R + 1) * vecNorm ξ := by
    have hnonneg : 0 ≤ (3 : ℝ) ^ (-((2 / 3 : ℝ) * (0 : ℤ))) *
        Real.sqrt (volumeAverage U fun y ↦ vecNormSq (F y)) := by positivity
    unfold fracFullNorm at hb
    exact (le_add_of_nonneg_left hnonneg).trans (hb.trans_eq (by ring))
  have hF : F = fun x ↦ Pi.single 0 (vecDot ξ x) := by
    classical
    funext x i
    by_cases hi : i = 0
    · subst i; simp [F, e, basisVec]
    · simp [F, e, basisVec, hi]
  rw [← hF, ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem qigrowC_unit_face_uniform (d : ℕ) [NeZero d] (D : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℤ, -D ≤ q → q < 0 →
      ∀ v : H1Function (cube (0 : Vec d) 0),
      let A := normalizedL2On (cube (0 : Vec d) 0) v.toFun
      let H := fracSeminorm (2 / 3) (cube (0 : Vec d) 0)
        (fun x ↦ Pi.single (0 : Fin d) (v.toFun x))
      ENNReal.ofReal (vecNorm (volumeAverageVec (cube (0 : Vec d) q) v.grad)) ≤
        ENNReal.ofReal (C * A ^ (1 / 4 : ℝ)) * (H + ENNReal.ofReal A) ^ (3 / 4 : ℝ) := by
  classical
  have hface (q : ℤ) (hq : q < 0) := FaceAverage.qigrowD_face_average d q (2 / 3)
    (by norm_num) (by norm_num) hq
  let I := Finset.Icc (-D) (-1)
  let c (q : ℤ) := if hq : q < 0 then (hface q hq).choose else 0
  have hc (q : ℤ) : 0 ≤ c q := by
    by_cases hq : q < 0
    · simpa only [c, dite_eq_left hq] using (hface q hq).choose_spec.1.le
    · simp [c, hq]
  let C := 1 + ∑ q ∈ I, c q
  refine ⟨C, by dsimp only [C]; linarith only [Finset.sum_nonneg (s := I) fun q _ ↦ hc q], ?_⟩
  intro q hqD hq v A H
  have hle : c q ≤ C := (Finset.single_le_sum (f := c) (fun i _ ↦ hc i)
    (Finset.mem_Icc.mpr ⟨hqD, by omega⟩)).trans (le_add_of_nonneg_left zero_le_one)
  have heq : cube (0 : Vec d) 0 = rotCube 1 0 0 := (compare_rotCube_one 0 0).symm
  let v' : H1Function (rotCube (1 : Mat d) 0 0) :=
    v.restrict (rotCube_isDomain (one_mem _) 0 0).1 heq.ge
  have hv : v'.toFun = v.toFun := rfl
  have hg : v'.grad = v.grad := rfl
  let Bq := (hface q hq).choose
  have hhq := (hface q hq).choose_spec.2 v'
  change ENNReal.ofReal (vecNorm (volumeAverageVec (rotCube (1 : Mat d) 0 q) v'.grad)) ≤
    ENNReal.ofReal (Bq * normalizedL2On (rotCube (1 : Mat d) 0 0) v'.toFun ^
      (1 - 1 / (2 * (2 / 3)) : ℝ)) *
      (fracSeminorm (2 / 3) (rotCube (1 : Mat d) 0 0) (fun x ↦ Pi.single (0 : Fin d) (v'.toFun x)) +
        ENNReal.ofReal (normalizedL2On (rotCube (1 : Mat d) 0 0) v'.toFun)) ^
        (1 / (2 * (2 / 3)) : ℝ) at hhq
  have h : ENNReal.ofReal (vecNorm (volumeAverageVec (cube (0 : Vec d) q) v.grad)) ≤
      ENNReal.ofReal (c q * A ^ (1 / 4 : ℝ)) * (H + ENNReal.ofReal A) ^ (3 / 4 : ℝ) := by
    have hc' : c q = Bq := dite_eq_left hq
    simpa only [hv, hg, compare_rotCube_one, hc',
      show (1 : ℝ) / (2 * (2 / 3)) = 3 / 4 by norm_num,
      show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using hhq
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle
    (Real.rpow_nonneg (normalizedL2On_nonneg _ _) _))) le_rfl)

private theorem qigrowC_face_arithmetic {A a X H C B : ℝ} (ha : 0 < a) (hX : 0 ≤ X)
    (hX₁ : X ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hAX : A ≤ a * X) (hH : H ≤ B * a) :
    ENNReal.ofReal (C * A ^ (1 / 4 : ℝ)) * (ENNReal.ofReal H + ENNReal.ofReal A) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (C * (B + 1) ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) * a) := by
  have hAA : A ≤ a := hAX.trans (mul_le_of_le_one_right ha.le hX₁)
  have hsum : ENNReal.ofReal H + ENNReal.ofReal A ≤ ENNReal.ofReal ((B + 1) * a) := by
    refine (add_le_add (ENNReal.ofReal_le_ofReal hH) (ENNReal.ofReal_le_ofReal hAA)).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hB ha.le) ha.le]
    congr 1
    ring
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hA hAX (by norm_num)) hC)) (ENNReal.rpow_le_rpow hsum (by norm_num))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow ha.le hX, Real.mul_rpow (by positivity : 0 ≤ B + 1) ha.le]
  congr 1
  calc
    _ = C * (B + 1) ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) *
        (a ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add ha, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]

private theorem qigrowC_measurable_single {d : ℕ} [NeZero d] :
    Measurable (fun t : ℝ ↦ (Pi.single (0 : Fin d) t : Vec d)) := by
  exact (ContinuousLinearMap.single ℝ (φ := fun _ : Fin d ↦ ℝ) 0).continuous.measurable

private theorem qigrowC_residual_seminorm {d : ℕ} [NeZero d] {U : Set (Vec d)}
    {u : Vec d → ℝ} (hu : AEMeasurable u (volume.restrict U)) {c : ℝ}
    (ξ : Vec d) :
    fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (u x - affineEval c ξ x)) ≤
      fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (u x)) +
        fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (vecDot (-ξ) x)) := by
  classical
  let f (x : Vec d) : Vec d := Pi.single 0 (u x - c)
  let g (x : Vec d) : Vec d := Pi.single 0 (vecDot (-ξ) x)
  have hf : AEMeasurable f (volume.restrict U) :=
    qigrowC_measurable_single.comp_aemeasurable (hu.sub aemeasurable_const)
  have hg : Measurable g := qigrowC_measurable_single.comp (show Continuous
    (fun x : Vec d ↦ vecDot (-ξ) x) by unfold vecDot; fun_prop).measurable
  let F : Bool → Vec d → Vec d := fun b ↦ if b then f else g
  have hm (i : Bool) (_hi : i ∈ (Finset.univ : Finset Bool)) :
      AEMeasurable (F i) (volume.restrict U) := by
    cases i
    · simpa only [F, Bool.false_eq_true, ite_false] using hg.aemeasurable
    · simpa only [F, ite_true] using hf
  have h := fresh_fracSeminorm_finsetSum_le (2 / 3) U (Finset.univ : Finset Bool) F hm
  have hs : fracSeminorm (2 / 3) U f =
      fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (u x)) := by
    unfold fracSeminorm
    congr 2
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [show f x - f y = Pi.single (0 : Fin d) (u x) - Pi.single (0 : Fin d) (u y) by
      simp only [f, ← Pi.single_sub, sub_sub_sub_cancel_right]]
  have hfg : (fun x ↦ Pi.single (0 : Fin d) (u x - affineEval c ξ x)) = g + f := by
    funext x
    simp only [f, g, Pi.add_apply, ← Pi.single_add, vecDot_neg_left, affineEval]
    congr 1
    ring
  rw [hfg, ← hs]
  simpa only [Fintype.sum_bool, F, Bool.false_eq_true, ite_false, ite_true, add_comm] using h

/-- Step 5 readout. A small normalized excess on the observation cube,
together with its fractional bound, makes its best affine slope close to the
mean gradient on any inner cube at a bounded number of scales below it. -/
theorem qigrowC_affine_readout (d : ℕ) [NeZero d] (D : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℤ), l - D ≤ n → n < l →
      ∀ u : H1Function (cube (0 : Vec d) l),
      let W := cube (0 : Vec d) l
      let ξ := affineSlope W (cube_isDomain 0 l) (u.memL2.toLp u.toFun)
      ∀ a X : ℝ, 0 < a → 0 ≤ X → X ≤ 1 → vecNorm ξ ≤ a →
      affineExcessScaled l W u.toFun ≤ a * X →
      fracSeminorm (2 / 3) W (fun x ↦ Pi.single (0 : Fin d) (u.toFun x)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((1 / 3 : ℝ) * l) * a) →
      vecNorm (volumeAverageVec (cube (0 : Vec d) n) u.grad - ξ) ≤ C * X ^ (1 / 4 : ℝ) * a := by
  obtain ⟨C, hC, hface⟩ := qigrowC_unit_face_uniform d D
  obtain ⟨B, hB, hlinear⟩ := qigrowC_unit_linear_fractional d
  refine ⟨C * (1 + B + 1) ^ (3 / 4 : ℝ), by positivity, ?_⟩
  intro l n hD hn u W ξ a X ha hX hX₁ hξ hE hfrac
  let U := cube (0 : Vec d) 0
  let r := (3 : ℝ) ^ l
  let q := n - l
  have hr : 0 < r := zpow_pos three_pos _
  have hW : W = r • U := by simpa only [zero_add] using Fresh.zero_cube_dilation (d := d) 0 l
  have hQ : cube (0 : Vec d) n = r • cube (0 : Vec d) q := by
    simpa only [q, sub_add_cancel] using Fresh.zero_cube_dilation (d := d) q l
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) l) u.memL2
  let hDom := (isBox_cube (0 : Vec d) l).isDomain.isSobolevRegularDomain
  let : IsFiniteMeasure (volumeMeasureOn W) := (isBox_cube (0 : Vec d) l).isDomain.isFiniteMeasure_restrict_volume
  let w := u - affineLiftH1 hDom (0 : Vec d) c ξ
  have hOpen : IsOpen (r • U) := hW ▸ (cube_isDomain (0 : Vec d) l).1
  let wr : H1Function (r • U) := w.restrict hOpen hW.ge
  let v : H1Function U := H1Function.unscale hr wr
  have hvw (x : Vec d) : v.toFun x = w.toFun (r • x) :=
    H1Function.unscale_toFun hr wr x
  have hw (x : Vec d) : w.toFun x = u.toFun x - affineEval c ξ x := by
    simp only [w, H1Function.sub_toFun, affineLiftH1_toFun, affineLift_eq_affineEval,
      vecDot_zero_right, sub_zero]
  have hv (x : Vec d) : v.toFun x = u.toFun (r • x) - affineEval c (r • ξ) x := by
    rw [hvw, hw]
    simp only [affineEval, vecDot_smul_left, vecDot_smul_right]
  have hgrad (x : Vec d) : v.grad x = r • (u.grad (r • x) - ξ) := by
    calc
      _ = r • w.grad (r • x) := H1Function.unscale_grad hr wr x
      _ = _ := by simp only [w, H1Function.sub_grad, affineLiftH1_grad]
  let A := normalizedL2On U v.toFun
  have hA : 0 ≤ A := normalizedL2On_nonneg _ _
  have hAX : A ≤ (r * a) * X := by
    have hnorm : A = affineExcessRaw W u.toFun := by
      change normalizedL2On U v.toFun = _
      rw [show v.toFun = fun x ↦ w.toFun (r • x) from funext hvw]
      calc
        _ = normalizedL2On W w.toFun := by
          unfold normalizedL2On
          rw [hW, Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hr]
        _ = affineDistOn W u.toFun c ξ := by rw [affineDistOn, show w.toFun = _ from funext hw]
        _ = _ := hc
    rw [hnorm]
    have hh := mul_le_mul_of_nonneg_left hE hr.le
    change r * ((3 : ℝ) ^ (-l) * affineExcessRaw W u.toFun) ≤ r * (a * X) at hh
    rwa [← mul_assoc, show r * (3 : ℝ) ^ (-l) = 1 by
      dsimp only [r]; rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ three_ne_zero)], one_mul, ← mul_assoc] at hh
  let H := fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (v.toFun x))
  have hscaled :
      fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (u.toFun (r • x))) ≤
        ENNReal.ofReal (r * a) := by
    let g (x : Vec d) : Vec d := Pi.single 0 (u.toFun x)
    have hu : AEMeasurable g (volume.restrict W) :=
      qigrowC_measurable_single.comp_aemeasurable (f := u.toFun) u.memL2.aemeasurable
    have hu' : AEMeasurable g (volume.restrict (r • U)) := by rwa [← hW]
    have h := qigrowC_frac_pullback (2 / 3) hr (U := U) (g := g) hu'
    rw [← hW] at h
    refine h.le.trans ((mul_le_mul_right hfrac _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    dsimp only [r]
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, ← mul_assoc, ← Real.rpow_add three_pos]
    congr 2
    ring
  have hlinear' := hlinear (-(r • ξ))
  have hneg : vecNorm (-(r • ξ)) = r * vecNorm ξ := by
    rw [← neg_one_smul ℝ (r • ξ), chain_vecNorm_smul, chain_vecNorm_smul,
      abs_neg, abs_one, one_mul, abs_of_pos hr]
  have hH : H ≤ ENNReal.ofReal ((1 + B) * (r * a)) := by
    let ur : H1Function (r • U) := u.restrict hOpen hW.ge
    let u' : H1Function U := H1Function.unscale hr ur
    have hmeas : AEMeasurable (fun x ↦ u.toFun (r • x)) (volume.restrict U) := by
      have heq : u'.toFun = fun x ↦ u.toFun (r • x) := funext (H1Function.unscale_toFun hr ur)
      rw [← heq]
      exact u'.memL2.aemeasurable
    change fracSeminorm (2 / 3) U (fun x ↦ Pi.single (0 : Fin d) (v.toFun x)) ≤ _
    simp only [hv]
    refine (qigrowC_residual_seminorm hmeas (r • ξ)).trans ?_
    rw [hneg] at hlinear'
    refine (add_le_add hscaled (hlinear'.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hr.le) hB)))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have h := hface q (by dsimp only [q]; omega) (by dsimp only [q]; omega) v
  change ENNReal.ofReal (vecNorm (volumeAverageVec (cube (0 : Vec d) q) v.grad)) ≤
    ENNReal.ofReal (C * A ^ (1 / 4 : ℝ)) * (H + ENNReal.ofReal A) ^ (3 / 4 : ℝ) at h
  have hpow := ENNReal.rpow_le_rpow (add_le_add hH (le_refl (ENNReal.ofReal A)))
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hh := h.trans ((mul_le_mul' le_rfl hpow).trans
    (qigrowC_face_arithmetic (B := 1 + B) (mul_pos hr ha) hX hX₁ hC.le (by positivity)
      hA hAX (le_refl ((1 + B) * (r * a)))))
  have hmean : volumeAverageVec (cube (0 : Vec d) q) v.grad =
      r • (volumeAverageVec (cube (0 : Vec d) n) u.grad - ξ) := by
    ext i
    let Q := cube (0 : Vec d) n
    let Q' := cube (0 : Vec d) q
    change volumeAverage Q' (fun x ↦ v.grad x i) = r * (volumeAverage Q (fun x ↦ u.grad x i) - ξ i)
    simp only [hgrad, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have htransport := Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hr Q'
      (fun x ↦ r * (u.grad x i - ξ i))
    rw [← hQ] at htransport
    rw [← htransport]
    let : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) n).2.2.1
    have hint : Integrable (fun x ↦ u.grad x i) (volume.restrict Q) :=
      ((u.grad_memVectorL2.eval i).mono_measure
        (Measure.restrict_mono (compare_cube_mono (0 : Vec d) hn.le) le_rfl)).integrable (by norm_num)
    have hvol : (volume Q).toReal ≠ 0 := by
      change (volume (cube (0 : Vec d) n)).toReal ≠ 0
      rw [(compare_cube_domain (0 : Vec d) n).2.2.2]
      exact pow_ne_zero _ (zpow_ne_zero _ three_ne_zero)
    have hcst := compare_average_const (S := Q) hvol (ξ i)
    unfold volumeAverage at hcst ⊢
    rw [integral_const_mul, integral_sub hint (integrable_const _)]
    calc
      _ = r * ((volume Q).toReal⁻¹ * (∫ x in Q, u.grad x i) -
          (volume Q).toReal⁻¹ * ∫ x in Q, ξ i) := by
        change (volume Q).toReal⁻¹ * _ = _
        ring
      _ = _ := by rw [hcst]
  rw [hmean, chain_vecNorm_smul, abs_of_pos hr] at hh
  exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (hh.trans_eq (congrArg ENNReal.ofReal (by ring)))) hr

end QuenchedIntermittency.Separation
