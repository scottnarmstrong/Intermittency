module

public import AZCondensed.Maximal.Recursion.ErrorSum
public import AZCondensed.Maximal.Recursion.Slope
public import AZCondensed.Frozen.Defs.sizeDelta
public import AZCondensed.Defs.Interface.RestrictionForcing
import AZCondensed.Maximal.Recursion.DriftProduct
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section3.Cutoff.Summability
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section5.Support.VecGauge

/-! # The forcing from changing the coefficient cutoff -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

namespace Maximal

private theorem restriction_coeff_diff {M : ABKModel d} {ω : ℤ → ShellField d}
    {i j : ℤ} (hω : LowerTailGood ω) (hij : i ≤ j) :
    (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) =
      fun x ↦ finiteShellIncrement ω i j x := by
  funext x
  simp only [coeffField, dite_eq_left hω, coefficientCutoff_apply, add_sub_add_left_eq_sub]
  exact cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hij x

private theorem restriction_continuous_norm_sup {V : Set (Vec d)}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) {f : Vec d → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    let E := essSup (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict V)
    E ≠ ∞ ∧ ∀ x ∈ V, f x ≤ E.toReal := by
  dsimp only
  rw [restriction_essSup_open_eq_iSup (f := fun x ↦ ENNReal.ofReal (f x)) hV
    (ENNReal.continuous_ofReal.comp hf)]
  obtain ⟨C, hC⟩ := hb.isCompact_closure.bddAbove_image hf.continuousOn
  have ht : (⨆ x : V, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal C := by
    exact iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hC ⟨x, subset_closure x.2, rfl⟩)
  have he := (ht.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨he, fun x hx ↦ ?_⟩
  rw [← ENNReal.toReal_ofReal (hn x)]
  exact ENNReal.toReal_mono he (le_iSup (fun x : V ↦ ENNReal.ofReal (f x)) ⟨x, hx⟩)

private theorem restriction_trace_bounds {V : Set (Vec d)} (hV : Convex ℝ V)
    {k : Vec d → Mat d} (hk : Differentiable ℝ k) (hk' : Differentiable ℝ (fderiv ℝ k))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x ∈ V, ShellField.matrixDerivativeNorm (fderiv ℝ k x) ≤ A)
    (h₂ : ∀ x ∈ V, ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ k) x) ≤ B) :
    (∀ x ∈ V, ‖skewFieldDiv k x‖ ≤ d * A) ∧
    ∀ x ∈ V, ∀ y ∈ V, ‖skewFieldDiv k x - skewFieldDiv k y‖ ≤ d * Real.sqrt d * B * ‖x - y‖ := by
  let entry (a b : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) a)
  let T (b : Fin d) : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
    ∑ a, (entry a b).comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec a))
  have hT (b : Fin d) (D : ShellField.MatrixDerivative d) :
      T b D = ∑ a, D (basisVec a) a b := by
    simp only [T, sum_apply]
    rfl
  have hTb (b : Fin d) (D : ShellField.MatrixDerivative d) :
      ‖T b D‖ ≤ d * ShellField.matrixDerivativeNorm D := by
    rw [hT, Real.norm_eq_abs]
    calc
      _ ≤ ∑ a, |D (basisVec a) a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, ShellField.matrixDerivativeNorm D := by
        refine Finset.sum_le_sum fun a _ ↦ (abs_entry_le_matrixOperatorNorm _ _ _).trans ?_
        apply ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm
        have hsq := vecNormSq_basisVec (d := d) a
        rw [← vecNorm_sq_eq_vecNormSq] at hsq
        nlinarith [vecNorm_nonneg (basisVec a)]
      _ = _ := by simp
  have hdiv (x : Vec d) (b : Fin d) : skewFieldDiv k x b = T b (fderiv ℝ k x) := by
    rw [skewFieldDiv_apply, hT]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact DFunLike.congr_fun
      (((entry a b).hasFDerivAt.comp x (hk x).hasFDerivAt).fderiv) (basisVec a)
  have hnorm (H : ShellField.MatrixSecondDerivative d) (v : Vec d) :
      ShellField.matrixDerivativeNorm (H v) ≤
        ShellField.matrixSecondDerivativeNorm H * vecNorm v := by
    by_cases hz : v = 0
    · subst v
      have h := matrixDerivativeNorm_smul_of_nonneg (d := d) (c := 0)
        (by norm_num) (H (0 : Vec d))
      simpa only [map_zero, smul_zero, zero_mul, vecNorm, WithLp.toLp_zero, norm_zero, mul_zero]
        using h.le
    have hv : 0 < vecNorm v := (norm_pos_iff.mpr hz).trans_le (ShellField.norm_vec_le_vecNorm _)
    let w := (vecNorm v)⁻¹ • v
    have hw : vecNorm w ≤ 1 := by
      rw [vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
    have hvw : (vecNorm v) • w = v := by
      rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    calc
      _ = ShellField.matrixDerivativeNorm (H ((vecNorm v) • w)) :=
        congrArg (fun t ↦ ShellField.matrixDerivativeNorm (H t)) hvw.symm
      _ = vecNorm v * ShellField.matrixDerivativeNorm (H w) := by
        rw [map_smul, matrixDerivativeNorm_smul_of_nonneg hv.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H w hw) hv.le
      _ = _ := mul_comm _ _
  constructor
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    exact fun b ↦ (congrArg norm (hdiv x b)).le.trans
      ((hTb b _).trans (mul_le_mul_of_nonneg_left (h₁ x hx) (Nat.cast_nonneg _)))
  · intro x hx y hy
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro b
    change ‖skewFieldDiv k x b - skewFieldDiv k y b‖ ≤ _
    rw [hdiv x b, hdiv y b]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun t ↦ (T b).comp (fderiv ℝ (fderiv ℝ k) t))
      (fun t _ ↦ ((T b).hasFDerivAt.comp t (hk' t).hasFDerivAt).hasFDerivWithinAt)
      ?_ hV hy hx
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let H := fderiv ℝ (fderiv ℝ k) t
    calc
      _ ≤ (d : ℝ) * ShellField.matrixDerivativeNorm (H v) := hTb b _
      _ ≤ (d : ℝ) * (B * (Real.sqrt d * ‖v‖)) := by
        gcongr
        exact (hnorm H v).trans (mul_le_mul (h₂ t ht) (vecNorm_le_sqrt_dim_mul_norm v)
          (vecNorm_nonneg _) hB)
      _ = _ := by ring


/-- Equation (6.15). The forcing defect is controlled first by the child Hölder seminorm times the
error sum, then by the localized pointwise estimate for the parent. -/
theorem restriction_forcing_defect_le_of_inputs (d : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C₁ > 0, ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 9 → ∀ M : ABKModel d,
    ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
    ∀ᵐ ω ∂M.P.toMeasure,
      ∀ (D : ℝ), 1 ≤ D → ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
      IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
      let uCont := shrinkingAverageLimit u.toFun
      uCont =ᵐ[volume.restrict (cube y j)] u.toFun →
      (∀ x ∈ cube y (j - 1), ∀ x' ∈ cube y (j - 1), ∀ l : ℤ, l ≤ j - 1 →
        ‖x - x'‖ ≤ (3 : ℝ) ^ l →
        (3 : ℝ) ^ (-(l : ℝ) / 2) * |uCont x - uCont x'| ≤
          C₀ * ‖x - x'‖ ^ (1 / 2 : ℝ) *
            (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D) →
      let V := cube z i
      let g' := restrictionForcing M i j V ω u.toFun g
      let X := restrictionErrorSum M z i j ω
      let H := holderSeminormOn V (1 / 2) uCont
      sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
          ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-(i : ℝ) / 2)) * H * X ∧
        ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-(i : ℝ) / 2)) * H * X ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D) * X := by
  let c := 1 + Real.sqrt d * d * (1 + Real.sqrt d)
  let C := (c + 1) * (C₀ + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hcC : c * C₀ ≤ C := by dsimp [C]; nlinarith
  have h₀C : C₀ ≤ C := by dsimp [C]; nlinarith
  refine ⟨c, hc, C, hC, ?_⟩
  intro γ hγ hγmax M y z j i hz hi
  filter_upwards [ae_lowerTailGood M] with ω hω
  intro D hD u g _ uCont hae hpoint V g' X H
  have hlog : Real.logb 3 γ ≤ -2 := by
    refine (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 ?_
    rw [Real.rpow_neg (by norm_num : 0 ≤ (3 : ℝ)),
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
    exact hγmax
  have hh : 2 ≤ blockLength γ := by
    rw [blockLength, Int.le_ceil_iff, abs_of_nonpos (by linarith : Real.logb 3 γ ≤ 0)]
    norm_num
    linarith
  have hi' : i ≤ j - 2 := by omega
  have hV : V ⊆ cube y (j - 1) := restriction_childCube_subset_inner hz hi'
  have hVW : V ⊆ cube y j := by
    refine hV.trans ?_
    intro x hx
    rw [Prelim.mem_cube_iff_coord] at hx ⊢
    intro l
    exact (hx l).trans_le (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega : j - 1 ≤ j)) (by norm_num))
  let R : ℝ := (3 : ℝ) ^ i
  let T : ℝ := (3 : ℝ) ^ (-(i : ℝ) / 2)
  let S : ℝ := (3 : ℝ) ^ ((i : ℝ) / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hTR : T * R = S := by
    dsimp only [T, R, S]
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), show -(i : ℝ) / 2 + i = i / 2 by ring]
  have hTS : T * S = 1 := by
    dsimp only [T, S]
    rw [← Real.rpow_add (by norm_num), show -(i : ℝ) / 2 + i / 2 = 0 by ring, Real.rpow_zero]
  let P := (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D
  have hD₀ : 0 ≤ D := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hH : H ≤ ENNReal.ofReal (S * (C₀ * P)) := by
    apply (holderSeminormOn_le_ofReal_iff (by positivity)).2
    intro x hx x' hx'
    have hp := hpoint x (hV hx) x' (hV hx') i (by omega) (restriction_norm_sub_le_child_scale hx hx')
    have hgap : (((j - 1 : ℤ) : ℝ) - i) ≤ (j : ℝ) - i := by push_cast; linarith
    have hg : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ j by omega))
    have hr : (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - i)) ≤
        (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ C₀ * Real.sqrt γ)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀C (Real.sqrt_nonneg _)) hg))
    have hp' : T * |uCont x - uCont x'| ≤ C₀ * ‖x - x'‖ ^ (1 / 2 : ℝ) *
        (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D := hp.trans (by gcongr)
    have h := mul_le_mul_of_nonneg_left hp' hS.le
    rw [← mul_assoc, mul_comm S T, hTS, one_mul] at h
    rw [Real.norm_eq_abs]
    convert h using 1
    dsimp [P]
    ring
  have hHf : H ≠ ∞ := (hH.trans_lt ENNReal.ofReal_lt_top).ne
  let K := H.toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hpoint' : ∀ x ∈ V, ∀ x' ∈ V, |uCont x - uCont x'| ≤ K * ‖x - x'‖ ^ (1 / 2 : ℝ) := by
    have ht : H ≤ ENNReal.ofReal K := (ENNReal.ofReal_toReal hHf).ge
    simpa only [Algsuperdiff.Section4.Support.holderSeminormBoundOn_def, Real.norm_eq_abs] using
      (holderSeminormOn_le_ofReal_iff hK).1 ht
  let k := fun x ↦ finiteShellIncrement ω i j x
  let a := fun x ↦ fderiv ℝ k x
  let b := fun x ↦ fderiv ℝ (fderiv ℝ k) x
  have hkd (x : Vec d) : HasFDerivAt k (∑ l ∈ Finset.Ioc i j, (ω l).deriv x) x := by
    have he : k = fun t ↦ ∑ l ∈ Finset.Ioc i j, ω l t := by
      funext t
      exact finiteShellIncrement_apply ω i j t
    rw [he]
    exact HasFDerivAt.fun_sum fun l _ ↦ (ω l).hasFDerivAt x
  have ha (x : Vec d) : a x = ∑ l ∈ Finset.Ioc i j, (ω l).deriv x := (hkd x).fderiv
  have had (x : Vec d) : HasFDerivAt a (∑ l ∈ Finset.Ioc i j, (ω l).secondDeriv x) x := by
    rw [show a = (fun t ↦ ∑ l ∈ Finset.Ioc i j, (ω l).deriv t) from funext ha]
    exact HasFDerivAt.fun_sum fun l _ ↦ (ω l).deriv_hasFDerivAt x
  have hb (x : Vec d) : b x = ∑ l ∈ Finset.Ioc i j, (ω l).secondDeriv x := (had x).fderiv
  have haC : Continuous (fun x ↦ ShellField.matrixDerivativeNorm (a x)) := by
    simp_rw [ha]
    exact ShellField.matrixDerivativeNorm_continuous.comp
      (continuous_finsetSum _ fun l _ ↦ (ω l).deriv.continuous)
  have hbC : Continuous (fun x ↦ ShellField.matrixSecondDerivativeNorm (b x)) := by
    let : NormedAddCommGroup (ShellField.MatrixDerivative d) := shellFieldNormedAddCommGroup d
    let : NormedSpace ℝ (ShellField.MatrixDerivative d) := shellFieldNormedSpace d
    let : ContinuousAdd (ShellField.MatrixSecondDerivative d) :=
      (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ)).toContinuousAdd
    simp_rw [hb]
    exact ShellField.matrixSecondDerivativeNorm_continuous.comp
      (continuous_finsetSum _ fun l _ ↦ (ω l).secondDeriv.continuous)
  obtain ⟨hopen, hbdd, hne⟩ := Model.cube_isDomain z i
  let E₁ := matrixDerivativeLInf V a
  let E₂ := matrixSecondDerivativeLInf V b
  let A := E₁.toReal
  let B := E₂.toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨hE₁, hA'⟩ : E₁ ≠ ∞ ∧ ∀ x ∈ V, ShellField.matrixDerivativeNorm (a x) ≤ A :=
    restriction_continuous_norm_sup hopen hbdd haC (fun x ↦ ShellField.matrixDerivativeNorm_nonneg (a x))
  obtain ⟨hE₂, hB'⟩ : E₂ ≠ ∞ ∧ ∀ x ∈ V, ShellField.matrixSecondDerivativeNorm (b x) ≤ B :=
    restriction_continuous_norm_sup hopen hbdd hbC
      (fun x ↦ ShellField.matrixSecondDerivativeNorm_nonneg (b x))
  have hconv : Convex ℝ V := by rw [show V = cube z i from rfl, Prelim.cube_eq_axisCube]; exact convex_axisCube ..
  obtain ⟨hdiv, hdivL⟩ := restriction_trace_bounds hconv
    (fun x ↦ (hkd x).differentiableAt) (fun x ↦ (had x).differentiableAt) hA hB hA' hB'
  have hu := u.memL2.mono_measure (Measure.restrict_mono hVW le_rfl)
  have haeu : uCont =ᵐ[volume.restrict V] u.toFun := ae_restrict_of_ae_restrict_of_subset hVW hae
  have hv : volume V ≠ 0 := (hopen.measure_pos volume hne).ne'
  have hf : volume V ≠ ∞ := hbdd.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hf
  have huInt : Integrable uCont (volume.restrict V) := (hu.ae_eq haeu.symm).integrable (by norm_num)
  have hhS := holderHalfSeminorm_centered_smul_le hopen.measurableSet hv hf hR.le hK
    (by positivity : 0 ≤ (d : ℝ) * A) (by positivity : 0 ≤ (d : ℝ) * Real.sqrt d * B)
    huInt (fun x hx y hy ↦ restriction_norm_sub_le_child_scale hx hy) hpoint' hdiv hdivL
  have hbEq : volumeAverage V uCont = volumeAverage V u.toFun :=
    congrArg ((volume V).toReal⁻¹ * ·) (integral_congr_ae haeu)
  have hgg : (fun x ↦ (uCont x - volumeAverage V uCont) • skewFieldDiv k x) =ᵐ[volume.restrict V]
      g' - (g : Vec d → Vec d) := by
    filter_upwards [haeu] with x hx
    rw [hx, hbEq]
    dsimp only [g', restrictionForcing, Pi.sub_apply]
    rw [restriction_coeff_diff hω (by omega)]
    exact (add_sub_cancel_left _ _).symm
  have hδ : sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
      ENNReal.ofReal ((sigmaBar M i)⁻¹ * S) *
        ENNReal.ofReal (Real.sqrt d * K * ((d : ℝ) * A + R * ((d : ℝ) * Real.sqrt d * B))) := by
    rw [sizeDelta, ← restriction_holderHalfSeminorm_congr hgg]
    exact mul_le_mul_right hhS _
  let σ := (sigmaBar M i)⁻¹
  have hσ : 0 ≤ σ := inv_nonneg.mpr (Annealed.sigmaBar_characterization M i).1.le
  let Y := ENNReal.ofReal (σ * (R * A + R * R * B))
  have hY : Y ≤ X := by
    dsimp only [Y, X, restrictionErrorSum, σ]
    have hs : (3 : ℝ) ^ (2 * i) = R * R := by dsimp [R]; rw [two_mul, zpow_add₀ (by norm_num)]
    rw [hs, ENNReal.ofReal_mul hσ, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul (mul_nonneg hR.le hR.le),
      ENNReal.ofReal_mul hR.le, ENNReal.ofReal_toReal hE₁, ENNReal.ofReal_toReal hE₂]
    exact le_self_add.trans le_self_add
  constructor
  · refine hδ.trans ?_
    calc
      _ ≤ ENNReal.ofReal (c * T * K * (σ * (R * A + R * R * B))) := by
        change ENNReal.ofReal (σ * S) * _ ≤ _
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [show c * T * K * (σ * (R * A + R * R * B)) =
          c * K * σ * (T * R) * (A + R * B) by ring, hTR]
        have hprod : 0 ≤ Real.sqrt d * d := by positivity
        have h₁ : Real.sqrt d * d ≤ c := by dsimp [c]; nlinarith [Real.sqrt_nonneg (d : ℝ)]
        have h₂ : Real.sqrt d * d * Real.sqrt d ≤ c := by dsimp [c]; nlinarith
        have hn₁ := mul_le_mul_of_nonneg_right h₁ hA
        have hn₂ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hR.le hB)
        have hn := mul_le_mul_of_nonneg_left (add_le_add hn₁ hn₂)
          (mul_nonneg (mul_nonneg hσ hS.le) hK)
        convert hn using 1 <;> ring
      _ = ENNReal.ofReal (c * T) * H * Y := by
        dsimp only [Y]
        rw [← ENNReal.ofReal_toReal hHf]
        change _ = ENNReal.ofReal (c * T) * ENNReal.ofReal K * _
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c * T),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ c * T * K)]
      _ ≤ _ := mul_le_mul_right hY _
  · apply (fun h ↦ mul_le_mul_left h X)
    refine (mul_le_mul_right hH _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c * T)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (c * C₀) * (T * S) * P := by ring
      _ ≤ C * P := by rw [hTS, mul_one]; exact mul_le_mul_of_nonneg_right hcC hP
      _ = _ := by dsimp [P]; ring

end AZCondensed.Maximal
