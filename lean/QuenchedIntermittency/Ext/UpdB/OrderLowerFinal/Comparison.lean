module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Exports.ABKInputsP3
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Decouple

/-!
# The solution for the copy on the root window

Section 11, Step 6h(2) (`12-order.tex:394`). The samples `ω'` and `ω` have the same shells above the scale `l`
and the same shells `k ≤ l` off `Q_f = □_{l+j_d}`. If the solution `u'` for `ω'` has the slope `ξ` on
`U_* = □_{l+j_d+4}` and a small excess relative to `|ξ|`, and the errors of both fields on `U_*` are small,
then the solution `u` for `ω`, divided by `|ξ|`, is close to the affine function of slope `ξ/|ξ|` on the cubes
`□_j`, `j ≤ l + j_d`. This is the decoupling across the annulus (Step 7) for the fields
`a_0 - (k_0 - k_{i_*})_{U_*}`: the constant matrix is the same for both samples.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_sub_volumeAverage_le)
open AnomalousScaling QuenchedIntermittency.OrderBlock QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

/-- The field depends only on the values of the shells at the point. -/
theorem coeffField_eq_of_shells_eq (ν : ℝ) {m : ℤ} {ω ω' : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (hω' : Cutoff.LowerTailGood ω') {x : Vec d}
    (h : ∀ k ≤ m, ω k x = ω' k x) : coeffField ν m ω x = coeffField ν m ω' x := by
  classical
  simp only [coeffField, dite_eq_left hω, dite_eq_left hω', Cutoff.coefficientCutoff_apply]
  refine congrArg _ ?_
  ext i j
  rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
  exact tsum_congr fun r ↦ congrArg (fun A : Mat d ↦ A i j) (h _ (by omega))

/-- The multiples of a solution for the zero forcing are solutions. -/
theorem isDivFormWeakSolutionOn_const_smul {U : Set (Vec d)} {a : CoeffField d} (c : ℝ) {u : H1Function U}
    (hu : IsDivFormWeakSolutionOn a U u 0) : IsDivFormWeakSolutionOn a U (c • u) 0 := by
  rw [isDivFormWeakSolutionOn_def] at hu ⊢
  intro φ
  have h1 : (fun x ↦ vecDot (matVecMul (a x) ((c • u).grad x)) (φ.toH1Function.grad x)) =
      fun x ↦ c * vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
    funext x
    rw [H1Function.smul_grad]
    change vecDot (matVecMul (a x) (c • u.grad x)) _ = _
    rw [show matVecMul (a x) (c • u.grad x) = c • matVecMul (a x) (u.grad x) from
      Matrix.mulVec_smul _ _ _, vecDot_smul_left]
  have h2 : ∫ x in U, vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x) = 0 := by
    simp [vecDot_zero_left]
  rw [h1, integral_const_mul, hu φ, h2, neg_zero, mul_zero]

/-- The oscillation about the affine function of the slope of `f` is the excess. -/
theorem cubeOscillation_sub_cubeSlope_le {i : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube 0 i))) :
    cubeOscillation (cube 0 i) i (fun p ↦ f p - vecDot (cubeSlope 0 i f) p) ≤ cubeExcess 0 i f := by
  obtain ⟨c, hc⟩ := cubeSlope_minimizer hf
  obtain ⟨hdom, -, hfin, hvol⟩ := compare_cube_domain (0 : Vec d) i
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) i)) := isFiniteMeasure_restrict.2 hfin
  have hg : MemLp (fun p ↦ f p - vecDot (cubeSlope 0 i f) p) 2 (volume.restrict (cube 0 i)) := by
    refine (hf.sub (memLp_affine 0 i 0 (cubeSlope 0 i f))).ae_eq (.of_forall fun p ↦ ?_)
    exact congrArg (f p - ·) (zero_add _)
  have h := normalizedL2On_sub_volumeAverage_le hdom.isOpen.measurableSet (hvol ▸ by positivity) hfin
    (hg.integrable one_le_two) hg.integrable_sq c
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (zpow_nonneg zero_le_three _)
  rw [← hc]
  refine congrArg _ (funext fun p ↦ ?_)
  rw [affineEval]
  ring

private theorem tilde_facts [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (i : ℤ) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) :
    IsUniformlyElliptic U (qibTilde ν ω 0 i) ∧ (∀ p, symmPart (qibTilde ν ω 0 i p) = ν • (1 : Mat d)) ∧
      ∀ u : H1Function U, IsDivFormWeakSolutionOn (coeffField ν 0 ω) U u 0 →
        IsDivFormWeakSolutionOn (qibTilde ν ω 0 i) U u 0 := by
  have hH : matTranspose (volumeAverageMat (cube 0 i)
      (fun z ↦ coeffField ν 0 ω z - coeffField ν i ω z)) = -volumeAverageMat (cube 0 i)
        (fun z ↦ coeffField ν 0 ω z - coeffField ν i ω z) := by
    refine Weighted.matTranspose_volumeAverageMat_of_skew (cube_isDomain 0 i).1.measurableSet fun z _ ↦ ?_
    rw [TwoLevel.coeffField_eq_add_shellBand ν ω i 0 z, add_sub_cancel_left]
    exact TwoLevel.matTranspose_shellBand ω i 0 z
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have ha := coeffField_isUniformlyElliptic hν 0 ω hU.isBoundedDomain.isBounded
  refine ⟨?_, fun p ↦ ?_, fun u hu ↦ FirstOrder.isDivFormWeakSolutionOn_sub_const_skew hU ha hH hu⟩
  · have h := ha.add_constant_skew ((Matrix.transpose_neg _).trans (congrArg Neg.neg hH))
    simp only [← sub_eq_add_neg] at h
    exact h
  · exact (FirstOrder.foSymmPart_sub hH).trans (FirstOrder.osa_symmPart_coeffField ν 0 ω p)

/-- **The solution for the copy** (`12-order.tex:394`). -/
theorem exists_copy_slope_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ (M : ABKModel d) (l : ℤ) (jd : ℕ), l + jd + 4 ≤ 0 →
      ∀ ω ω' : ℤ → ShellField d, Cutoff.LowerTailGood ω → Cutoff.LowerTailGood ω' →
      (∀ k, l < k → ω' k = ω k) → (∀ k ≤ l, ∀ x ∈ (cube (0 : Vec d) (l + jd))ᶜ, ω' k x = ω k x) →
      ∀ y : Vec d, cube 0 (l + jd + 4) ⊆ cube y 0 → ∀ u u' : H1Function (cube y 0),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω') (cube y 0) u' 0 →
      (∃ w : H10Function (cube y 0), w.toH1Function = u - u') → ∀ δ₀ δ₁ : ℝ, δ₀ ≤ 1 / 4 → δ₁ ≤ δ →
      homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω 0 (l + jd + 4))
        (sigmaBar M (l + jd + 4)) ≤ δ₁ →
      homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω' 0 (l + jd + 4))
        (sigmaBar M (l + jd + 4)) ≤ δ₁ →
      let ξ := cubeSlope 0 (l + jd + 4) u'.toFun
      0 < vecNorm ξ → cubeExcess 0 (l + jd + 4) u'.toFun ≤ δ₀ * vecNorm ξ → ∀ j ≤ l + jd,
      cubeOscillation (cube 0 j) j (fun p ↦ ((vecNorm ξ)⁻¹ • u).toFun p - vecDot ((vecNorm ξ)⁻¹ • ξ) p) ≤
        C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (((l + jd : ℤ) : ℝ) - j)) * (δ₀ + δ₁) := by
  obtain ⟨C, δ, hC, hδ, -, H⟩ := qordAnnulusDecouple d hd
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro M l jd hl ω ω' hω hω' hup hlow y hy u u' hu hu' ⟨w, hw⟩ δ₀ δ₁ hδ₀ hδ₁ he he' ξ hξ hex j hj
  have hD : IsOpenBoundedConvexDomain (cube y 0) := (compare_cube_domain y 0).1
  obtain ⟨h1, h2, h3⟩ := tilde_facts M.nu_pos ω (l + jd + 4) hD
  obtain ⟨h1', h2', h3'⟩ := tilde_facts M.nu_pos ω' (l + jd + 4) hD
  set c := (vecNorm ξ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hξ
  have hband (z : Vec d) : coeffField M.nu 0 ω z - coeffField M.nu (l + jd + 4) ω z =
      coeffField M.nu 0 ω' z - coeffField M.nu (l + jd + 4) ω' z := by
    rw [LocalStability.coeffField_sub_coeffField hω hl, LocalStability.coeffField_sub_coeffField hω' hl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hup k (by have := (Finset.mem_Ioc.1 hk).1; lia)]
  have hag (p : Vec d) (hp : p ∉ cube 0 (l + jd)) :
      qibTilde M.nu ω 0 (l + jd + 4) p = qibTilde M.nu ω' 0 (l + jd + 4) p := by
    unfold qibTilde
    rw [funext hband, coeffField_eq_of_shells_eq M.nu hω hω' fun k _ ↦ ?_]
    rcases le_or_gt k l with hk | hk
    · exact (hlow k hk p hp).symm
    · rw [hup k hk]
  have hmem : MemLp u'.toFun 2 (volume.restrict (cube 0 (l + jd + 4))) :=
    u'.memL2.mono_measure (Measure.restrict_mono hy le_rfl)
  refine H y 0 0 (l + jd) j hj hy M.nu (sigmaBar M (l + jd + 4)) M.nu_pos (Annealed.sigmaBar M _).2
    _ _ h1 h1' (.of_forall h2) (.of_forall h2') (.of_forall hag) (c • u) (c • u')
    (isDivFormWeakSolutionOn_const_smul c (h3 u hu)) (isDivFormWeakSolutionOn_const_smul c (h3' u' hu'))
    ⟨c • w, ?_⟩ (c • ξ) ?_ δ₀ δ₁ hδ₀ hδ₁ he he' ?_
  · rw [show (c • w).toH1Function = c • w.toH1Function from rfl, hw]
    exact smul_sub c u u'
  · change ‖WithLp.toLp 2 (c • ξ)‖ = 1
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc0.le]
    exact inv_mul_cancel₀ hξ.ne'
  · have h4 : (fun p ↦ (c • u').toFun p - vecDot (c • ξ) p) =
        fun p ↦ c * (u'.toFun p - vecDot ξ p) := by
      funext p
      rw [H1Function.smul_toFun, vecDot_smul_left, mul_sub]
    rw [h4]
    have h5 := TwoLevel.twoLevel_cubeOscillation_smul c (cube 0 (l + jd + 4)) (l + jd + 4)
      (fun p ↦ u'.toFun p - vecDot ξ p)
    have h6 (f : Vec d → ℝ) : 0 ≤ cubeOscillation (cube 0 (l + jd + 4)) (l + jd + 4) f :=
      mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    rw [abs_of_pos hc0, ← ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_eq_ofReal_iff
      (h6 _) (mul_nonneg hc0.le (h6 _))] at h5
    rw [h5]
    refine (mul_le_mul_of_nonneg_left ((cubeOscillation_sub_cubeSlope_le hmem).trans hex) hc0.le).trans_eq ?_
    rw [hc]
    field_simp

end QuenchedIntermittency.OrderLowerFinal
