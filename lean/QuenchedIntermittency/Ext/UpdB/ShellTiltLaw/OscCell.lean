module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.OscMap
public import AnomalousScaling.Prelim.Shell.ScaleLaw
public import AnomalousScaling.Prelim.Shell.Net
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Shell.CellSolution
import AnomalousScaling.Prelim.Shell.Forcing
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.CellBound

/-! # The oscillation of the solution of one cell

Step D4 of `sections/13-bshells.tex`. If the forcing `φ 𝐣 ξ` is supported in one cell `z + □_1`, then
the square of the oscillation on `□_l` of the Dirichlet solution on `□_R` is at most
`C χ² ⨍_{□_l} (1 + |x-z|)^{-2d} dx` and at most `C χ² 3^{-2l} ⨍_{□_l} (1 + |x-z|)^{-d} dx`,
where `χ` bounds the shell and its gradient on the cell. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_sub_average_le_sub_const)
open scoped ContDiff

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The average over `□_l` of the weight `(1 + |x-z|)^{-q}`. -/
@[expose] noncomputable def cellWeight (l : ℤ) (z : Vec d) (q : ℝ) : ℝ :=
  volumeAverage (cube (0 : Vec d) l) fun x ↦ (1 + euclideanDist x z) ^ (-q)

private theorem one_le_weight (x z : Vec d) : 1 ≤ 1 + euclideanDist x z :=
  le_add_of_nonneg_right (euclideanNorm_nonneg _)

private theorem continuous_weight (z : Vec d) (q : ℝ) :
    Continuous fun x ↦ (1 + euclideanDist x z) ^ (-q) :=
  (continuous_const.add (continuous_euclideanDist z)).rpow_const fun x ↦
    .inl (zero_lt_one.trans_le (one_le_weight x z)).ne'

theorem integrable_cellWeight (l : ℤ) (z : Vec d) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x ↦ (1 + euclideanDist x z) ^ (-q)) (volume.restrict (cube (0 : Vec d) l)) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
    isFiniteMeasure_restrict.2 (isBox_cube (0 : Vec d) l).isBounded.measure_lt_top.ne
  refine (integrable_const (1 : ℝ)).mono' (continuous_weight z q).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_weight x z)) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_weight x z) (neg_nonpos.2 hq)

/-- An almost sure bound of a function gives the bound of its normalized `L²` norm. -/
private theorem normalizedL2On_sq_le {Q : Set (Vec d)} {f g : Vec d → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hg : Integrable (fun x ↦ g x ^ 2) (volume.restrict Q))
    (h : ∀ᵐ x ∂volume.restrict Q, f x ≤ g x) :
    normalizedL2On Q f ^ 2 ≤ volumeAverage Q fun x ↦ g x ^ 2 := by
  rw [normalizedL2On_sq]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) hg
    (h.mono fun x hx ↦ pow_le_pow_left₀ (h0 x) hx 2)) (inv_nonneg.2 ENNReal.toReal_nonneg)

private theorem volumeAverage_const_mul_weight (l : ℤ) (z : Vec d) (K q : ℝ) :
    (volumeAverage (cube (0 : Vec d) l) fun x ↦ (K * (1 + euclideanDist x z) ^ (-q)) ^ 2) =
      K ^ 2 * cellWeight l z (2 * q) := by
  have h (x : Vec d) : (K * (1 + euclideanDist x z) ^ (-q)) ^ 2 =
      K ^ 2 * (1 + euclideanDist x z) ^ (-(2 * q)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans (one_le_weight x z))]
    congr 2
    push_cast
    ring
  simp only [h, cellWeight, volumeAverage, integral_const_mul]
  ring

theorem cellWeight_anti (l : ℤ) (z : Vec d) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    cellWeight l z q ≤ cellWeight l z p :=
  mul_le_mul_of_nonneg_left (integral_mono (integrable_cellWeight l z (hp.trans hpq))
    (integrable_cellWeight l z hp) fun x ↦ Real.rpow_le_rpow_of_exponent_le (one_le_weight x z)
      (neg_le_neg hpq)) (inv_nonneg.2 ENNReal.toReal_nonneg)

variable [NeZero d]

omit [NeZero d] in
private theorem cube_eq_axisCube (l : ℤ) :
    cube (0 : Vec d) l = axisCube (fun _ ↦ -((3 : ℝ) ^ l / 2)) ((3 : ℝ) ^ l) := by
  ext y
  simp only [compare_mem_cube, axisCube, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioo,
    abs_lt, Pi.zero_apply, sub_zero]
  refine forall_congr' fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> constructor <;>
    linarith only [h.1, h.2]

/-- The gradient decay of the solution of one cell, on a triadic cube. -/
private theorem exists_cell_solution (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℤ) (z ξ : Vec d), vecNorm ξ = 1 →
      ∀ (φ : Vec d → ℝ) (B χ : ℝ), 0 ≤ B → 0 ≤ χ → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cube z 1 → (∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ ≤ B) → ∀ j : ShellField d,
      (∀ x ∈ cube z 1, matrixOperatorNorm (j x) +
        ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ χ) →
      ∀ f : HilbertVectorL2 (cube (0 : Vec d) R),
      f =ᵐ[volume.restrict (cube (0 : Vec d) R)]
        (fun x ↦ HilbertVec.ofVec (φ x • matVecMul (j x) ξ)) →
      ∃ v : H10Function (cube (0 : Vec d) R),
        (∀ ψ : H10Function (cube (0 : Vec d) R),
          ∫ x in cube (0 : Vec d) R, vecDot (v.grad x) (ψ.grad x) =
            -∫ x in cube (0 : Vec d) R, vecDot (φ x • matVecMul (j x) ξ) (ψ.grad x)) ∧
        ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) R), euclideanNorm (v.grad x) ≤
          C * B * χ * (1 + euclideanDist x z) ^ (-(d : ℝ)) := by
  obtain ⟨K, hK, hForce⟩ := Prelim.Shell.exists_shellCell_forcing d
  obtain ⟨C, hC, hDecay⟩ := Prelim.Shell.exists_solutionGrad_id_cellDecay d
  refine ⟨C * K, by positivity, fun R z ξ hξ φ B χ hB hχ hφ hcomp hs hb j hj f hf ↦ ?_⟩
  have hR : (0 : ℝ) < 3 ^ R := by positivity
  have key (W : Set (Vec d)) (hW : W = axisCube (fun _ ↦ -((3 : ℝ) ^ R / 2)) ((3 : ℝ) ^ R))
      (hdom : IsOpenBoundedConvexDomain W) (hd : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
      (f : HilbertVectorL2 W)
      (hf : f =ᵐ[volume.restrict W] fun x ↦ HilbertVec.ofVec (φ x • matVecMul (j x) ξ)) :
      ∃ v : H10Function W,
        (∀ ψ : H10Function W, ∫ x in W, vecDot (v.grad x) (ψ.grad x) =
          -∫ x in W, vecDot (φ x • matVecMul (j x) ξ) (ψ.grad x)) ∧
        ∀ᵐ x ∂volume.restrict W, euclideanNorm (v.grad x) ≤
          C * K * B * χ * (1 + euclideanDist x z) ^ (-(d : ℝ)) := by
    subst hW
    have aId := Fresh.isUniformlyElliptic_one (axisCube (d := d) (fun _ ↦ -((3 : ℝ) ^ R / 2)) (3 ^ R))
    obtain ⟨v, hv, hw⟩ := Prelim.Shell.solutionGrad_from_cellRepresentative hdom hd aId f _ hf
    refine ⟨v, hw, ?_⟩
    obtain ⟨G, hG, hGb⟩ := hForce hd.1 j ξ z hξ φ hφ hcomp hs B χ hB hχ hb hj
    have hFg (x : Vec d) : (fun i ↦ (G i).toFun x) = φ x • matVecMul (j x) ξ := funext (hG x)
    obtain ⟨V, -, hVe, hVb⟩ := hDecay _ z _ hR hd aId f G (K * B * χ) (by positivity)
      (hf.mono fun x hx ↦ hx.trans (congrArg HilbertVec.ofVec (hFg x).symm))
      (.of_forall fun x hx ↦ by
        simp only [hFg, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)), zero_smul])
      (.of_forall hGb)
    filter_upwards [hv, hVe, ae_restrict_mem hd.1.measurableSet] with x h1 h2 hx
    rw [← h1, ← h2, euclideanNorm_eq_norm_ofVec]
    refine (hVb x hx).1.trans_eq ?_
    ring
  exact key _ (cube_eq_axisCube R) (compare_cube_domain (0 : Vec d) R).1 (cube_isDomain 0 R) f hf

/-- **The oscillation of the solution of one cell.** -/
theorem exists_cell_oscillation_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l R : ℤ), l ≤ R → ∀ (z ξ : Vec d), vecNorm ξ = 1 →
      ∀ (φ : Vec d → ℝ) (B χ : ℝ), 0 ≤ B → 0 ≤ χ → ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ cube z 1 → (∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ ≤ B) → ∀ j : ShellField d,
      (∀ x ∈ cube z 1, matrixOperatorNorm (j x) +
        ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ χ) →
      ∀ f : HilbertVectorL2 (cube (0 : Vec d) R),
      f =ᵐ[volume.restrict (cube (0 : Vec d) R)]
        (fun x ↦ HilbertVec.ofVec (φ x • matVecMul (j x) ξ)) →
      ∃ v : H10Function (cube (0 : Vec d) R),
        (∀ ψ : H10Function (cube (0 : Vec d) R),
          ∫ x in cube (0 : Vec d) R, vecDot (v.grad x) (ψ.grad x) =
            -∫ x in cube (0 : Vec d) R, vecDot (φ x • matVecMul (j x) ξ) (ψ.grad x)) ∧
        cubeOscillation (cube (0 : Vec d) l) l v.toFun ^ 2 ≤
          C * (B * χ) ^ 2 * cellWeight l z (2 * d) ∧
        cubeOscillation (cube (0 : Vec d) l) l v.toFun ^ 2 ≤
          C * (B * χ) ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l z d) := by
  obtain ⟨C₁, hC₁, hsol⟩ := exists_cell_solution d
  obtain ⟨C₂, hC₂, hP⟩ := OrderTiltEvent.exists_cubeOscillation_le_grad d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set c := Real.sqrt d ^ ((d : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(C₂ * C₁) ^ 2 + (c * C₁) ^ 2 + 1, by positivity,
    fun l R hlR z ξ hξ φ B χ hB hχ hφ hcomp hs hb j hj f hf ↦ ?_⟩
  obtain ⟨v, hv, hvg⟩ := hsol R z ξ hξ φ B χ hB hχ hφ hcomp hs hb j hj f hf
  have hdom := cube_isDomain (0 : Vec d) R
  have hsub : cube (0 : Vec d) l ⊆ cube 0 R := chainA_cube_subset 0 hlR
  have hvol := (isBox_cube (0 : Vec d) l).volume_toReal_pos
  have hvf := ae_abs_le_of_grad_decay hd hdom.1 hdom.2.1 v z (by positivity : 0 ≤ C₁ * B * χ) hvg
  have hw0 (q : ℝ) : 0 ≤ cellWeight l z q := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (zero_le_one.trans (one_le_weight x z)) _)
  have hint (K q : ℝ) (hq : 0 ≤ q) : Integrable
      (fun x ↦ (K * (1 + euclideanDist x z) ^ (-q)) ^ 2) (volume.restrict (cube (0 : Vec d) l)) := by
    refine ((integrable_cellWeight l z (q := 2 * q) (by positivity)).const_mul (K ^ 2)).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans (one_le_weight x z))]
    congr 2
    push_cast
    ring
  refine ⟨v, hv, ?_, ?_⟩
  · have h1 := hP 0 l (v.toH1Function.restrict (cube_isDomain (0 : Vec d) l).1 hsub)
    have h2 := normalizedL2On_sq_le (Q := cube (0 : Vec d) l) (f := fun x ↦ vecNorm (v.grad x))
      (fun x ↦ vecNorm_nonneg _) (hint (C₁ * B * χ) d (by positivity))
      (ae_restrict_of_ae_restrict_of_subset hsub (hvg.mono fun x hx ↦
        (euclideanNorm_eq_norm_ofVec (v.grad x)).symm.trans_le hx))
    rw [volumeAverage_const_mul_weight] at h2
    have h3 : 0 ≤ cubeOscillation (cube (0 : Vec d) l) l v.toFun :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    calc _ ≤ (C₂ * normalizedL2On (cube (0 : Vec d) l) fun x ↦ vecNorm (v.grad x)) ^ 2 :=
          pow_le_pow_left₀ h3 h1 2
      _ ≤ C₂ ^ 2 * ((C₁ * B * χ) ^ 2 * cellWeight l z (2 * d)) := by
          rw [mul_pow]
          gcongr
      _ = (C₂ * C₁) ^ 2 * (B * χ) ^ 2 * cellWeight l z (2 * d) := by ring
      _ ≤ _ := by
          have := hw0 (2 * d)
          gcongr
          nlinarith [sq_nonneg (c * C₁)]
  · have h1 : normalizedL2On (cube (0 : Vec d) l)
        (fun x ↦ v.toFun x - volumeAverage (cube (0 : Vec d) l) v.toFun) ≤
          normalizedL2On (cube (0 : Vec d) l) fun x ↦ |v.toFun x| := by
      have hm : MemLp v.toFun 2 (volume.restrict (cube (0 : Vec d) l)) :=
        v.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
        isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.1 hvol).2.ne
      have h := normalizedL2On_sub_average_le_sub_const (ENNReal.toReal_pos_iff.1 hvol).1
        (ENNReal.toReal_pos_iff.1 hvol).2.ne (hm.integrable one_le_two) hm.integrable_sq 0
      refine h.trans_eq ?_
      simp only [normalizedL2On, sub_zero, sq_abs]
    have h2 := normalizedL2On_sq_le (Q := cube (0 : Vec d) l) (f := fun x ↦ |v.toFun x|)
      (g := fun x ↦ c * (C₁ * B * χ) * (1 + euclideanDist x z) ^ (-((d : ℝ) - 1)))
      (fun x ↦ abs_nonneg _) (hint _ _ (by linarith))
      ((ae_restrict_of_ae_restrict_of_subset hsub hvf).mono fun x hx ↦ by rwa [neg_sub])
    rw [volumeAverage_const_mul_weight] at h2
    have h3 := cellWeight_anti l z (p := d) (q := 2 * ((d : ℝ) - 1)) (by positivity) (by linarith)
    calc cubeOscillation (cube (0 : Vec d) l) l v.toFun ^ 2
        ≤ ((3 : ℝ) ^ (-l) * normalizedL2On (cube (0 : Vec d) l) fun x ↦ |v.toFun x|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
            (mul_le_mul_of_nonneg_left h1 (by positivity)) 2
      _ ≤ ((3 : ℝ) ^ (-l)) ^ 2 * ((c * (C₁ * B * χ)) ^ 2 * cellWeight l z d) := by
          rw [mul_pow]
          gcongr
          exact h2.trans (by gcongr)
      _ = (c * C₁) ^ 2 * (B * χ) ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l z d) := by ring
      _ ≤ _ := by
          have := hw0 d
          gcongr
          nlinarith [sq_nonneg (C₂ * C₁)]

end QuenchedIntermittency.ShellTiltLaw
