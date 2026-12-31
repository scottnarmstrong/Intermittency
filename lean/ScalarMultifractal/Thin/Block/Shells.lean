module

public import AnomalousScaling.Root.Defs.Shell
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.SkewSize
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.TransferB.Shells
import IntermittentField.Exponents.Projections.ShellWeights
import IntermittentField.Exponents.Projections.Tail

/-! # The shells above a cell and above its subcells (Section 9.2)

Source: `sections/09-thin.tex:74, 78, 80`: if `T ⊆ W_I` has scale `i ≤ m`, the size of a field on
`T` at the scale `i` is at most `3^{-(1-γ)(m-i)}` times its size on `W_I` at the scale `m`; and
`Z⁺_Q ≤ 3^{-(1-γ)M'} Z⁺_I + Z'_Q`, where `Z'_Q` is bounded by a sum over the shells `j_k`,
`s + 2 < k ≤ r + 2`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
  (frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- The size of a field at the scale `i ≤ m` on a smaller set, with the normalizations
`3^{γi}` and `3^{γm}`. -/
theorem skewSize_descend_le {γ : ℝ} {i m : ℤ} (him : i ≤ m) {U V : Set (Vec d)} (hUV : U ⊆ V)
    (K : Vec d → Mat d) :
    skewSize ((3 : ℝ) ^ (γ * i)) i U K ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((m : ℝ) - i)))) *
        skewSize ((3 : ℝ) ^ (γ * m)) m V K := by
  have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  have hac : volume.restrict U ≪ volume.restrict V := hμ.absolutelyContinuous
  have him' : (0 : ℝ) ≤ (m : ℝ) - i := sub_nonneg.2 (Int.cast_le.2 him)
  have key (n : ℤ) (hn : 1 ≤ n) (a : ℝ≥0∞) : ENNReal.ofReal ((3 : ℝ) ^ (γ * i))⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ (n * i)) * a) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((m : ℝ) - i)))) *
        (ENNReal.ofReal ((3 : ℝ) ^ (γ * m))⁻¹ * (ENNReal.ofReal ((3 : ℝ) ^ (n * m)) * a)) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) a
    rw [← Real.rpow_neg three_pos.le, ← Real.rpow_neg three_pos.le, ← Real.rpow_intCast,
      ← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have h := mul_nonneg (sub_nonneg.2 (Int.cast_le.2 hn : ((1 : ℤ) : ℝ) ≤ n)) him'
    push_cast at h
    linarith only [h]
  have h₁ := key 1 le_rfl (essSup (fun x ↦ ENNReal.ofReal
    (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x))) (volume.restrict U))
  rw [one_mul, one_mul] at h₁
  have h₂ := key 2 one_le_two (essSup (fun x ↦ ENNReal.ofReal
    (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)))
    (volume.restrict U))
  unfold skewSize
  rw [mul_add, mul_add, mul_add]
  refine add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · gcongr
    exact essSup_mono_measure hac
  · gcongr
    exact essSup_mono_measure hac

/-- The size is subadditive on smooth fields. -/
theorem skewSize_add_le {σ : ℝ} {l : ℤ} {U : Set (Vec d)} {K₁ K₂ : Vec d → Mat d}
    (h₁ : ContDiff ℝ 2 K₁) (h₂ : ContDiff ℝ 2 K₂) :
    skewSize σ l U (fun x ↦ K₁ x + K₂ x) ≤ skewSize σ l U K₁ + skewSize σ l U K₂ := by
  have hd₁ : Differentiable ℝ K₁ := h₁.differentiable two_ne_zero
  have hd₂ : Differentiable ℝ K₂ := h₂.differentiable two_ne_zero
  have hD : fderiv ℝ (fun x ↦ K₁ x + K₂ x) = fun x ↦ fderiv ℝ K₁ x + fderiv ℝ K₂ x :=
    funext fun x ↦ fderiv_fun_add (hd₁ x) (hd₂ x)
  have hs {K : Vec d → Mat d} (h : ContDiff ℝ 2 K) : Differentiable ℝ (fderiv ℝ K) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hD' (x : Vec d) : fderiv ℝ (fderiv ℝ fun x ↦ K₁ x + K₂ x) x =
      fderiv ℝ (fderiv ℝ K₁) x + fderiv ℝ (fderiv ℝ K₂) x := by
    rw [hD]
    exact fderiv_fun_add (hs h₁ x) (hs h₂ x)
  have key {f g h : Vec d → ℝ} (hle : ∀ x, f x ≤ g x + h x) :
      essSup (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict U) ≤
        essSup (fun x ↦ ENNReal.ofReal (g x)) (volume.restrict U) +
          essSup (fun x ↦ ENNReal.ofReal (h x)) (volume.restrict U) :=
    (essSup_mono_ae (.of_forall fun x ↦ (ENNReal.ofReal_le_ofReal (hle x)).trans
      ENNReal.ofReal_add_le)).trans (ENNReal.essSup_add_le _ _)
  unfold skewSize
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  refine add_le_add (mul_le_mul_right (key fun x ↦ ?_) _) (mul_le_mul_right (key fun x ↦ ?_) _)
  · rw [hD, frozen_matrixDerivativeNorm_eq, frozen_matrixDerivativeNorm_eq,
      frozen_matrixDerivativeNorm_eq]
    exact ShellField.matrixDerivativeNorm_add_le _ _
  · refine (congrArg _ (hD' x)).trans_le ?_
    exact (frozen_matrixSecondDerivativeNorm_eq _).trans_le
      ((ShellField.matrixSecondDerivativeNorm_add_le _ _).trans (add_le_add
        (frozen_matrixSecondDerivativeNorm_eq _).ge (frozen_matrixSecondDerivativeNorm_eq _).ge))

/-- The weighted sum of the sizes on `U` of the shells of the scales in `(i, m]`. -/
@[expose] noncomputable def shellTest (γ : ℝ) (i m : ℤ) (U : Set (Vec d)) (ω : ℤ → ShellField d) :
    ℝ≥0∞ :=
  ∑ k ∈ Finset.Ioc i m, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i)))) *
    Root.shellSize γ k U (ω k)

/-- The size of the derivatives of one shell is at most twice its size. -/
private theorem ofReal_exprojShellSize_le (γ : ℝ) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (k : ℤ) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (exprojShellSize γ U k ω) ≤ 2 * Root.shellSize γ k U (ω k) := by
  have hfin := Weighted.transferShellSize_ne_top γ k hU (ω k)
  set S := (Root.shellSize γ k U (ω k)).toReal with hS
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(γ * k)) := by positivity
  have hw (x : Vec d) (hx : x ∈ U) : (3 : ℝ) ^ (-(γ * k)) * Root.shellWeight k (ω k) x ≤ S := by
    refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_
    rw [ENNReal.ofReal_mul h3.le, Root.shellSize]
    exact mul_le_mul_right (le_iSup₂ (f := fun x (_ : x ∈ U) ↦
      ENNReal.ofReal (Root.shellWeight k (ω k) x)) x hx) _
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have h₀ (x : Vec d) : 0 ≤ matrixOperatorNorm (ω k x) := norm_nonneg _
  have h₁ (x : Vec d) := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) x)
  have h₂ (x : Vec d) := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω k) x)
  have hk : (0 : ℝ) < 3 ^ k := by positivity
  have hk2 : (0 : ℝ) < 3 ^ (2 * k) := by positivity
  have hsup {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
      (hf : ∀ x ∈ U, c * f x ≤ Root.shellWeight k (ω k) x) :
      (3 : ℝ) ^ (-(γ * k)) * (c * sSup (f '' U)) ≤ S := by
    have h : sSup (f '' U) ≤ ((3 : ℝ) ^ (-(γ * k)) * c)⁻¹ * S := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨x, hx, rfl⟩
      rw [le_inv_mul_iff₀ (by positivity), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hf x hx) h3.le).trans (hw x hx)
    rwa [le_inv_mul_iff₀ (by positivity), mul_assoc] at h
  have ha := hsup (f := fun y ↦ ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y)) hk
    fun x _ ↦ by
      have a := h₀ x
      have b := mul_nonneg hk2.le (h₂ x)
      unfold Root.shellWeight
      linarith only [a, b]
  have hb := hsup (f := fun y ↦ ShellField.matrixSecondDerivativeNorm
      (ShellField.secondDeriv (ω k) y)) hk2 fun x _ ↦ by
      have a := h₀ x
      have b := mul_nonneg hk.le (h₁ x)
      unfold Root.shellWeight
      linarith only [a, b]
  calc ENNReal.ofReal (exprojShellSize γ U k ω) ≤ ENNReal.ofReal (2 * S) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [exprojShellSize]
        rw [mul_add]
        linarith only [ha, hb]
    _ = 2 * Root.shellSize γ k U (ω k) := by
        rw [ENNReal.ofReal_mul zero_le_two, hS, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat]

/-- The size of `k_m - k_i` on `x + □_i` is at most twice the weighted sum. -/
theorem skewSize_band_le_shellTest (γ : ℝ) {i m : ℤ} (him : i ≤ m) (x : Vec d)
    (ω : ℤ → ShellField d) :
    skewSize ((3 : ℝ) ^ (γ * i)) i (cube x i) (shellBand ω i m) ≤
      2 * shellTest γ i m (cube x i) ω := by
  have hD := cube_isDomain x i
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * i) := by positivity
  have h := exproj_skewSize_discount_le h3 γ him hD.1.measurableSet hD.2.1
    (compare_cube_domain x i).1.convex ω
  simp only [inv_mul_cancel₀ h3.ne', one_mul] at h
  change _ ≤ ENNReal.ofReal (∑ k ∈ Finset.Ioc i m,
    (3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) * exprojShellSize γ (cube x i) k ω) at h
  refine h.trans ?_
  rw [shellTest, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg (by positivity) (exproj_shellSize_nonneg γ (cube x i) k ω)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
  exact mul_le_mul' (le_of_eq (by push_cast; congr 2; ring))
    (ofReal_exprojShellSize_le γ hD.2.1 k ω)

theorem shellTest_ne_top (γ : ℝ) (i m : ℤ) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (ω : ℤ → ShellField d) : shellTest γ i m U ω ≠ ⊤ :=
  (ENNReal.sum_lt_top.2 fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Weighted.transferShellSize_ne_top γ k hU (ω k)).lt_top).ne

/-- The band of shells is smooth. -/
theorem contDiff_band (ω : ℤ → ShellField d) (i m : ℤ) : ContDiff ℝ 2 (shellBand ω i m) :=
  contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ contDiff_shellBand ω i m a b

/-- **`Z⁺_Q ≤ 3^{-(1-γ)M'} Z⁺_I + Z'_Q`** for `Q = y + □_s`, `W_Q ⊆ W_I`, `I = x + □_r`, with
`Z'_Q ≤ 2 d^{3/2} ∑_{s+2<k≤r+2} 3^{-(1-γ)(k-s-2)} ‖j_k‖_{W_Q}`. -/
theorem upperShellSize_child_le (γ : ℝ) {s r : ℤ} (hsr : s ≤ r) (hr : r + 2 ≤ 0) {x y : Vec d}
    (hW : cube y (s + 2) ⊆ cube x (r + 2)) (ω : ℤ → ShellField d) :
    upperShellSize γ y s ω ≤
      (3 : ℝ) ^ (-((1 - γ) * ((r : ℝ) - s))) * upperShellSize γ x r ω +
        2 * (d : ℝ) ^ (3 / 2 : ℝ) * (shellTest γ (s + 2) (r + 2) (cube y (s + 2)) ω).toReal := by
  have hfin := (ofReal_upperShellSize γ x hr ω).1
  have hT := shellTest_ne_top γ (s + 2) (r + 2) (cube_isDomain y (s + 2)).2.1 ω
  have hadd : shellBand ω (s + 2) 0 = fun z ↦ shellBand ω (s + 2) (r + 2) z + shellBand ω (r + 2) 0 z :=
    funext fun z ↦ by simp only [shellBand]; abel
  have h₁ := skewSize_descend_le (γ := γ) (by lia : s + 2 ≤ r + 2) hW (shellBand ω (r + 2) 0)
  have h₂ := skewSize_band_le_shellTest γ (by lia : s + 2 ≤ r + 2) y ω
  have h₃ := (skewSize_add_le (σ := (3 : ℝ) ^ (γ * ((s + 2 : ℤ) : ℝ))) (l := s + 2)
    (U := cube y (s + 2)) (contDiff_band ω (s + 2) (r + 2)) (contDiff_band ω (r + 2) 0)).trans
    (add_le_add h₂ h₁)
  rw [← hadd] at h₃
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) h₃
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ))
  have e : ((r + 2 : ℤ) : ℝ) - ((s + 2 : ℤ) : ℝ) = (r : ℝ) - s := by push_cast; ring
  rw [e] at h₅
  unfold upperShellSize
  linarith only [h₅]

end ScalarMultifractal.Thin.Block
