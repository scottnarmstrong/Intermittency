module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Exist.Features
import MatrixChaos.Fields.Exist.GaussianField
import MatrixChaos.Fields.Exist.KernelFeatures
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Proof of `MatrixChaos.exists_isTriadicNoise`: non-vacuity of Definition 4.9: for every (K2) kernel and
`σ_S², σ_Ω² ≥ 0` triadic fields exist, jointly measurable in `(ω, x)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Provider

open Fields

variable {d : ℕ}

/-- Non-vacuity of Definition 4.9 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every kernel which
satisfies (K2) (hence (K1), by `SatisfiesK2.satisfiesK1`), fields as in Definition 4.9 exist, jointly measurable in
`(ω, x)`. -/
theorem exists_isTriadicNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsTriadicNoise P X σS2 σΩ2 k₀ ∧
      ∀ k, Measurable (Function.uncurry (X k)) := by
  let V := EuclideanSpace ℝ (Fin d)
  let T := isoTensor d σS2 σΩ2
  have hT : Gaussian.IsCovTensor T := Gaussian.isCovTensor_isoTensor hd hS hΩ
  let H := Lp ℝ 2 ((volume : Measure V).prod (Gaussian.gaussianMatrix T))
  let g (x : V) (i j : Fin d) : H := fieldFeature hT (spatialFeature hk₀ x) i j
  have hg (x y : V) (i j k l : Fin d) :
      ⟪g x i j, g y k l⟫_ℝ = T i j k l * k₀ (x - y) :=
    (inner_fieldFeature hT _ _ _ _ _ _).trans (congrArg (T i j k l * ·) (inner_spatialFeature hk₀ ..))
  obtain ⟨L, hL₀, hL⟩ := Kernel.k2_exists_abs_sub_le hk₀
  have hdist (x y : V) (i j : Fin d) :
      ‖g x i j - g y i j‖ ^ 2 ≤ 2 * |T i j i j| * L * dist x y := by
    have hxy := hL 0 (x - y)
    have hyx := hL 0 (y - x)
    rw [zero_sub, norm_neg, ← dist_eq_norm] at hxy hyx
    rw [dist_comm y x] at hyx
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hg, sub_self]
    have hb (b : ℝ) (h : |b| ≤ L * dist x y) :
        T i j i j * b ≤ |T i j i j| * (L * dist x y) := by
      calc
        _ ≤ |T i j i j * b| := le_abs_self _
        _ = |T i j i j| * |b| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    calc
      _ = T i j i j * (k₀ 0 - k₀ (x - y)) + T i j i j * (k₀ 0 - k₀ (y - x)) := by ring
      _ ≤ |T i j i j| * (L * dist x y) + |T i j i j| * (L * dist x y) := by
        exact add_le_add (hb _ hxy) (hb _ hyx)
      _ = _ := by ring
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have : TopologicalSpace.SeparableSpace H := by
    dsimp only [H, V]
    infer_instance
  obtain ⟨Ω, mΩ, P, W, hP, hWm, hW, hW0, hWc, hWlin⟩ := exists_isonormal H
  let q : ℝ := d + 1
  have hq : (d : ℝ) < q := by dsimp [q]; linarith
  have hq₀ : 0 < q := (Nat.cast_nonneg d).trans_lt hq
  have hmod (i j : Fin d) : ∃ Z : V → Ω → ℝ,
      Measurable (Function.uncurry fun ω x => Z x ω) ∧ ∀ x, Z x =ᵐ[P] W (g x i j) := by
    obtain ⟨M, hM⟩ := isonormal_increment_bound hW hWm hW0 hWc hWlin hq₀
      ⟨2 * |T i j i j| * L, by positivity⟩
    obtain ⟨Z, hZm, _, hZa⟩ := Kolmogorov.exists_continuous_modification_euclidean
      (X := fun x => W (g x i j)) (fun x => hWm (g x i j))
      (p := 2 * q) (mul_pos two_pos hq₀) hq fun _ =>
      ⟨M, fun x _ y _ => by rw [edist_nndist]; exact hM _ _ _ (hdist x y i j)⟩
    exact ⟨Z, hZm, hZa⟩
  choose Z hZm hZa using hmod
  let Y (x : V) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => Z i j x ω
  let B (ω : Ω) (x : V) := fieldTraceProjection (Y x ω)
  obtain ⟨hGauss, hMean, hCov⟩ := isonormal_matrix_version hd hW hW0 hWc g hg (Y := Y)
    fun x i j => hZa i j x
  have hBm : Measurable (Function.uncurry B) :=
    continuous_fieldTraceProjection.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => hZm i j)
  have hB (x : V) : Measurable fun ω => B ω x :=
    hBm.comp (measurable_id.prodMk measurable_const)
  have hBg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun x ω => B ω x) P := hGauss
  have hentry (x : V) (i j : Fin d) : Measurable fun ω => B ω x i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hB x))
  have hstat (z : V) : IdentDistrib (fun ω x => B ω (x + z)) B P P := by
    refine (identDistrib_iff_forall_finset_identDistrib
      (Measurable.of_eval fun x => hB (x + z)).aemeasurable
      (Measurable.of_eval hB).aemeasurable).2 fun I => ?_
    exact Gaussian.identDistrib_pi_of_cov
      ((hBg.comp_right (· + z)).hasGaussianLaw I) (hBg.hasGaussianLaw I)
      (fun x => hMean (x + z)) (fun x => hMean x) fun x y i j k l => by
        change (∫ ω, B ω (x + z) i j * B ω (y + z) k l ∂P) =
          ∫ ω, B ω x i j * B ω y k l ∂P
        rw [hCov (x + z) (y + z), hCov x y, add_sub_add_right_eq_sub]
  let Q := Measure.infinitePi (fun _ : ℕ => P)
  let c (a : ℕ) : ℝ := (3 : ℝ) ^ a
  let scale (a : ℕ) (f : V → Matrix (Fin d) (Fin d) ℝ) (x : V) := f (c a • x)
  have hscale (a : ℕ) : Measurable (scale a) :=
    Measurable.of_eval fun x => measurable_pi_apply (c a • x)
  let F (a : ℕ) (ω : Ω) := scale a (B ω)
  have hF (a : ℕ) : Measurable (F a) := (hscale a).comp (Measurable.of_eval hB)
  let X (a : ℕ) (ω : ℕ → Ω) := F a (ω a)
  have hproj (a : ℕ) : MeasurePreserving (fun ω : ℕ → Ω => ω a) Q P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) a
  have hIntegral (a : ℕ) (f : Ω → ℝ) (hf : Measurable f) :
      ∫ ω : ℕ → Ω, f (ω a) ∂Q = ∫ ω, f ω ∂P := by
    calc
      _ = ∫ ω, f ω ∂Q.map (fun ω => ω a) :=
        (integral_map (hproj a).measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [(hproj a).map_eq]
  refine ⟨ℕ → Ω, inferInstance, Q, X, inferInstance, ⟨iIndepFun_infinitePi hF, ?_, ?_, ?_,
    fun _ _ _ => trace_fieldTraceProjection hd _, ?_⟩, ?_⟩
  · intro a
    refine ⟨fun I => ?_⟩
    let J (ω : Ω) := I.restrict (fun x => F a ω x)
    have hJ : HasGaussianLaw J P := (hBg.comp_right (c a • ·)).hasGaussianLaw I
    have hm : Measurable J := Measurable.of_eval fun x => hB (c a • x.val)
    refine ⟨(hm.comp (hproj a).measurable).aemeasurable, ?_⟩
    change IsGaussian (Q.map (J ∘ fun ω => ω a))
    rw [← Measure.map_map hm (hproj a).measurable, (hproj a).map_eq]
    exact hJ.isGaussian_map
  · intro a x i j
    exact (hIntegral a _ (hentry (c a • x) i j)).trans (hMean _ _ _)
  · intro a z
    have he : IdentDistrib (fun ω : ℕ → Ω => ω a) (id : Ω → Ω) Q P :=
      (hproj a).hasLaw.identDistrib (MeasurePreserving.id P).hasLaw
    let shift (f : V → Matrix (Fin d) (Fin d) ℝ) (x : V) := f (x + z)
    have hs : Measurable shift := Measurable.of_eval fun x => measurable_pi_apply (x + z)
    have h := (hstat (c a • z)).comp (hscale a)
    have hshift : shift ∘ F a = scale a ∘ (fun ω x => B ω (x + c a • z)) := by
      funext ω x
      exact congrArg (B ω) (smul_add (c a) x z)
    have h' : IdentDistrib (shift ∘ F a) (F a) P P := hshift ▸ h
    exact ((he.comp (hs.comp (hF a))).trans h').trans (he.comp (hF a)).symm
  · intro a x y i j k l
    have hm : Measurable fun ω => B ω (c a • x) i j * B ω (c a • y) k l :=
      (hentry _ i j).mul (hentry _ k l)
    exact (hIntegral a _ hm).trans (by
      simpa only [smul_sub] using hCov (c a • x) (c a • y) i j k l)
  · intro a
    exact hBm.comp (((hproj a).measurable.comp measurable_fst).prodMk
      (((continuous_const (y := c a)).smul (continuous_id : Continuous (id : V → V))).measurable.comp
        measurable_snd))

end MatrixChaos.Provider
