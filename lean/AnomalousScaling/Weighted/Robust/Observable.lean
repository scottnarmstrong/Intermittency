module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Shells.Radius
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.TwoLevel.Window.Linear
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Mathlib.Probability.Independence.Integration

/-!
# The robust affine observable

AZ Lemma `l.wt.robust` (`sections/08-weighted.tex:190-210`):
(a) `S°_w(a_l) ≤ S^rob_w`, and `S^{°♭}_w ≤ S^rob_w` on `{x_w ≤ θ₁}`;
(b) `S^rob_w` is `ℐ_w`-measurable and its mean depends only on the scale of `w`;
(c) `E[U^p S^{°♭}_v 1_{x_v ≤ θ₁} | 𝒰_w] ≤ S̄^rob_{l-h} E[U^p | 𝒰_w]` for a child `v` of `w` and a
`𝒰_v`-measurable `U ≥ 0`.

The clauses hold for every window. Conditional expectations are taken under the completion of the
law of the shells, as `𝒰_w` is complete.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-! ### (a) Domination -/

private theorem robustZero_mem_perturbations (w : Window d) (γ r : ℝ) :
    (0 : Vec d → Mat d) ∈ w.perturbations γ r := by
  have h0 : matrixDerivativeNorm (0 : MatrixDerivative d) = 0 :=
    le_antisymm ((Provider.Stream.matrixDerivativeNorm_le_iff _ 0).2 ⟨le_rfl, fun v _ ↦
      le_of_eq (by simp [matrixOperatorNorm])⟩) (matrixDerivativeNorm_nonneg _)
  refine ⟨fun x _ ↦ differentiableAt_const _, fun x _ ↦ ?_, ?_⟩
  · simp [matTranspose]
  · simp [Window.radius, h0]

/-- **`l.wt.robust`(a)**, the cutoff `l`: `S°_w(a_l) ≤ S^rob_w`. -/
theorem affineObservable_le_robustObservable [NeZero d] (ν γ θ₁ : ℝ) (n : ℤ) (e' : Vec d)
    (p : ℝ) (w : Window d) (ω : ℤ → ShellField d) :
    affineObservable n e' p w (coeffField ν w.scale ω) ≤ robustObservable ν γ θ₁ n e' p w ω := by
  refine le_iSup₂_of_le 0 (robustZero_mem_perturbations w γ _) (le_of_eq ?_)
  simp only [Pi.zero_apply, add_zero]

/-- **`l.wt.robust`(a)**, cutoffs up to the top: `S^{°♭}_w ≤ S^rob_w` on `{x_w ≤ θ₁}`. -/
theorem flatAffineObservable_le_robustObservable [NeZero d] (ν γ θ₁ : ℝ) (n : ℤ) (e' : Vec d)
    (p : ℝ) (top : ℤ) (w : Window d) (ω : ℤ → ShellField d)
    (hx : windowShellSum γ top w ω ≤ θ₁) :
    flatAffineObservable ν n e' p top w ω ≤ robustObservable ν γ θ₁ n e' p w ω := by
  refine Finset.sup_le fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rcases hl.1.eq_or_lt with rfl | hlt
  · exact affineObservable_le_robustObservable ν γ θ₁ n e' p w ω
  have hK := shellBand_mem_windowPerturbations γ w hlt hl.2 ω
  have h2 : windowShellSum γ top w ω ≤ 2 * θ₁ := by
    linarith only [hx, windowShellSum_nonneg γ top w ω]
  refine le_iSup₂_of_le (shellBand ω w.scale l)
    ⟨hK.1, hK.2.1, hK.2.2.trans (ENNReal.ofReal_le_ofReal h2)⟩ (le_of_eq ?_)
  exact congrArg _ (funext fun y ↦ coeffField_eq_add_shellBand ν ω w.scale l y)

/-! ### (b) Measurability and the mean -/

/-- **`l.wt.robust`(b)**: `S^rob_w` is `ℐ_w`-measurable. -/
theorem measurable_robustObservable_insideSigma [NeZero d] (M : ABKModel d) {ν : ℝ}
    (hν : 0 < ν) (γ θ₁ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) {w : Window d}
    (hn : n + 2 ≤ w.scale) :
    Measurable[insideSigma M w] fun ω ↦ robustObservable ν γ θ₁ n e' p w ω :=
  measurable_robustObservable (mΩ := insideSigma M w) hν γ θ₁ e' hn hp fun _ hx i j ↦
    measurable_coeffField_entry_sigmaLE M ν w.scale (closure_carrier_subset_nbhd_one w hx) i j

/-- `r_v(Qᵗ K(Q(· + y)) Q) ≤ r_w(K)` when the rigid motion maps `Ω_v` into `Ω_w`. -/
theorem robustRigidPull_mem_perturbations {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) {v w : Window d}
    (hs : v.scale = w.scale)
    (hT : ∀ z ∈ v.nbhd (rhoC d + 3), matVecMul Q (z + y) ∈ w.nbhd (rhoC d + 3))
    {γ r : ℝ} {K : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) :
    rigidPull Q y K ∈ v.perturbations γ r := by
  obtain ⟨hKd, hKs, hKr⟩ := hK
  let T : Vec d → Vec d := fun z ↦ matVecMul Q (z + y)
  let L : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin Q).toContinuousLinearMap
  let C : Mat d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ matTranspose Q * A * Q
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let D : Vec d → MatrixDerivative d := fun z ↦ C.comp ((fderiv ℝ K (T z)).comp L)
  have hD : ∀ z ∈ v.nbhd (rhoC d + 3), HasFDerivAt (rigidPull Q y K) (D z) z := fun z hz ↦ by
    have hTz : HasFDerivAt T L z := L.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y)
    exact C.hasFDerivAt.comp z ((hKd _ (hT z hz)).hasFDerivAt.comp z hTz)
  have hconj : ∀ A : Mat d, matrixOperatorNorm (C A) = matrixOperatorNorm A := fun A ↦ by
    have h := matrixOperatorNorm_conj_orthogonal (orthogonal_transpose_mem hQ) A
    rwa [show matTranspose (matTranspose Q) = Q from Matrix.transpose_transpose Q] at h
  -- the induced norm of a conjugated and rotated derivative does not increase
  have hnorm : ∀ E : MatrixDerivative d,
      matrixDerivativeNorm (C.comp (E.comp L)) ≤ matrixDerivativeNorm E := fun E ↦ by
    refine (Provider.Stream.matrixDerivativeNorm_le_iff _ _).2
      ⟨matrixDerivativeNorm_nonneg _, fun u hu ↦ ?_⟩
    change matrixOperatorNorm (C (E (matVecMul Q u))) ≤ _
    rw [hconj]
    exact matrixOperatorNorm_apply_le_matrixDerivativeNorm E _
      (by rwa [vecNorm_matVecMul_orthogonal hQ])
  have hdist : ∀ z z' : Vec d, vecNorm (T z - T z') = vecNorm (z - z') := fun z z' ↦ by
    rw [show T z - T z' = matVecMul Q (z - z') by
      change Q.mulVec (z + y) - Q.mulVec (z' + y) = Q.mulVec (z - z')
      rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub], vecNorm_matVecMul_orthogonal hQ]
  refine ⟨fun z hz ↦ (hD z hz).differentiableAt, fun z hz ↦ ?_, le_trans ?_ hKr⟩
  · change (matTranspose Q * K (T z) * Q).transpose = -(matTranspose Q * K (T z) * Q)
    have h : (K (T z)).transpose = -K (T z) := hKs _ (hT z hz)
    simp only [matTranspose, Matrix.transpose_mul, Matrix.transpose_transpose, h,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  unfold Window.radius
  rw [hs]
  refine mul_le_mul_right (add_le_add (mul_le_mul_right (iSup₂_le fun x hx ↦ ?_) _)
    (mul_le_mul_right (iSup₂_le fun x hx ↦ iSup₂_le fun x' hx' ↦ ?_) _)) _
  · rw [(hD x hx).fderiv]
    exact le_iSup₂_of_le (T x) (hT x hx) (ENNReal.ofReal_le_ofReal (hnorm _))
  · rw [(hD x hx).fderiv, (hD x' hx').fderiv]
    refine le_iSup₂_of_le (T x) (hT x hx) (le_iSup₂_of_le (T x') (hT x' hx')
      (ENNReal.ofReal_le_ofReal ?_))
    rw [hdist, show D x - D x' = C.comp ((fderiv ℝ K (T x) - fderiv ℝ K (T x')).comp L) by
      simp only [D, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]]
    exact div_le_div_of_nonneg_right (hnorm _) (vecNorm_nonneg _)

/-- The pullback identity `S^rob_w(ω) = S^rob_{(I,0,l)}(ω^{R,x})`. -/
private theorem robustObservable_envPull [NeZero d] (ν γ θ₁ : ℝ) {n : ℤ} (e' : Vec d) (p : ℝ)
    {w : Window d} (hn : n + 2 ≤ w.scale) (ω : ℤ → ShellField d) :
    robustObservable ν γ θ₁ n e' p w ω =
      robustObservable ν γ θ₁ n e' p (baseWindow d w.scale) (envPull w.rot w.centre ω) := by
  have hQ := w.rot.2
  have hQt := orthogonal_transpose_mem hQ
  set Q : Mat d := (w.rot : Mat d)
  set x := w.centre
  have hQQ : matTranspose (matTranspose Q) = Q := Matrix.transpose_transpose Q
  have hcar : ∀ z, z ∈ (baseWindow d w.scale).carrier ↔ matVecMul Q (z + x) ∈ w.carrier :=
    fun z ↦ by rw [carrier_baseWindow_eq_preimage w]; rfl
  -- the inverse motion
  have hinv : ∀ z, matVecMul Q (matVecMul (matTranspose Q) (z + -matVecMul Q x) + x) = z :=
    fun z ↦ by
      rw [show ∀ u, matVecMul Q (u + x) = matVecMul Q u + matVecMul Q x from
        fun u ↦ Matrix.mulVec_add Q u x, matVecMul_matVecMul_transpose hQ, neg_add_cancel_right]
  have hdist : ∀ z u : Vec d,
      vecNorm (matVecMul Q (z + x) - matVecMul Q (u + x)) = vecNorm (z - u) := fun z u ↦ by
    rw [show matVecMul Q (z + x) - matVecMul Q (u + x) = matVecMul Q (z - u) by
      change Q.mulVec (z + x) - Q.mulVec (u + x) = Q.mulVec (z - u)
      rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub], vecNorm_matVecMul_orthogonal hQ]
  have hnbhd : ∀ (a : ℝ) z,
      z ∈ (baseWindow d w.scale).nbhd a ↔ matVecMul Q (z + x) ∈ w.nbhd a := fun a z ↦ by
    refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨_, (hcar u).1 hu, (hdist z u).trans_lt h⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
    refine ⟨_, (hcar _).2 ((hinv u).symm ▸ hu), ?_⟩
    rw [← hinv u, hdist] at h
    exact h
  have hadd : ∀ K : Vec d → Mat d,
      affineObservable n e' p w (fun z ↦ coeffField ν w.scale ω z + K z) =
        affineObservable n e' p (baseWindow d w.scale)
          (fun z ↦ coeffField ν w.scale (envPull Q x ω) z + rigidPull Q x K z) := fun K ↦ by
    rw [affineObservable_rigidPull e' p hn, ← rigidPull_coeffField hQ]
    refine congrArg _ (funext fun z ↦ ?_)
    simp only [rigidPull, Matrix.mul_add, Matrix.add_mul, Q, x]
  change _ = ⨆ K ∈ (baseWindow d w.scale).perturbations γ (2 * θ₁),
    affineObservable n e' p (baseWindow d w.scale)
      fun z ↦ coeffField ν w.scale (envPull Q x ω) z + K z
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_) (iSup₂_le fun K hK ↦ ?_)
  · rw [hadd]
    exact le_iSup₂_of_le (rigidPull Q x K) (robustRigidPull_mem_perturbations hQ x
      (v := baseWindow d w.scale) (w := w) rfl (fun z hz ↦ (hnbhd _ z).1 hz) hK) le_rfl
  · have hK' := robustRigidPull_mem_perturbations hQt (-matVecMul Q x) (v := w)
      (w := baseWindow d w.scale) rfl
      (fun z hz ↦ (hnbhd _ _).2 ((hinv z).symm ▸ hz)) hK
    have hcancel : rigidPull Q x (rigidPull (matTranspose Q) (-matVecMul Q x) K) = K := by
      funext z
      have h1 : matVecMul (matTranspose Q) (matVecMul Q (z + x) + -matVecMul Q x) = z := by
        rw [show matVecMul Q (z + x) = matVecMul Q z + matVecMul Q x from Matrix.mulVec_add Q z x,
          add_neg_cancel_right, matVecMul_transpose_matVecMul hQ]
      simp only [rigidPull, h1, hQQ]
      rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc (matTranspose Q) Q,
        orthogonal_transpose_mul hQ, Matrix.one_mul, Matrix.mul_assoc,
        orthogonal_transpose_mul hQ, Matrix.mul_one]
    refine le_iSup₂_of_le _ hK' (le_of_eq ?_)
    rw [hadd, hcancel]

/-- **`l.wt.robust`(b)**: the mean of `S^rob_w` is `S̄^rob_l`, `l` the scale of `w`. -/
theorem lintegral_robustObservable [NeZero d] (M : ABKModel d) (hR : IsRotationInvariant M)
    {ν : ℝ} (hν : 0 < ν) (γ θ₁ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) {w : Window d}
    (hn : n + 2 ≤ w.scale) :
    (∫⁻ ω, robustObservable ν γ θ₁ n e' p w ω ∂M.P.toMeasure) =
      robustMean M ν γ θ₁ n e' p w.scale := by
  have hm : Measurable fun ω ↦ robustObservable ν γ θ₁ n e' p (baseWindow d w.scale) ω :=
    measurable_robustObservable hν γ θ₁ e' (w := baseWindow d w.scale) hn hp fun y _ i j ↦
      (measurable_apply_entry y i j).comp (measurable_coeffField ν w.scale)
  simp only [robustObservable_envPull ν γ θ₁ e' p hn]
  rw [← lintegral_map hm (measurable_envPull _ _), map_envPull M hR w.rot.2]
  rfl

/-! ### (c) The conditional bound on a child -/

/-- **`l.wt.robust`(c)**: for a child `v` of `w` and a `𝒰_v`-measurable `U ≥ 0`,
`E[U^p S^{°♭}_v 1_{x_v ≤ θ₁} | 𝒰_w] ≤ S̄^rob_{l-h} E[U^p | 𝒰_w]` almost surely. -/
theorem condLExp_flatAffineObservable_le [NeZero d] (M : ABKModel d)
    (hrange : PointRangeDependence M) (hR : IsRotationInvariant M) {ν : ℝ} (hν : 0 < ν)
    (γ θ₁ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) (top : ℤ) {h : ℕ} {w : Window d}
    (hn : n + 2 ≤ w.scale - h) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) {U : (ℤ → ShellField d) → ℝ≥0∞}
    (hU : Measurable[outsideSigma M (childWindow h w z)] U) :
    (completedLaw M)⁻[{ω | windowShellSum γ top (childWindow h w z) ω ≤ θ₁}.indicator
          (fun ω ↦ U ω ^ p * flatAffineObservable ν n e' p top (childWindow h w z) ω) |
        outsideSigma M w]
      ≤ᵐ[completedLaw M] fun ω ↦ robustMean M ν γ θ₁ n e' p (w.scale - h) *
        (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω := by
  set v := childWindow h w z
  let S := fun ω ↦ robustObservable ν γ θ₁ n e' p v ω
  set R := robustMean M ν γ θ₁ n e' p (w.scale - h)
  have hwv : outsideSigma M w ≤ outsideSigma M v :=
    (treeWindow_child_sigma M hrange (n := n) (r := 0) (cV := w.scale) le_rfl .root hh hz).2.1
  have hSI : Measurable[insideSigma M v] S :=
    measurable_robustObservable_insideSigma M hν γ θ₁ e' hp hn
  have hSpi : Measurable S :=
    measurable_robustObservable hν γ θ₁ e' (w := v) hn hp fun y _ i j ↦
      (measurable_apply_entry y i j).comp (measurable_coeffField ν v.scale)
  have hind : Indep (insideSigma M v) (outsideSigma M v) (completedLaw M) :=
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 (indep_insideSigma_outsideSigma M hrange v))
  have hvc := outsideSigma_le_completedSigma M v
  have hwc := outsideSigma_le_completedSigma M w
  have hIc : insideSigma M v ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hmean : (∫⁻ ω, S ω ∂completedLaw M) = R := by
    have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
      Measure.ext fun s hs ↦ by
        rw [trim_measurableSet_eq _ hs]
        rfl
    rw [← lintegral_trim (pi_le_completedSigma M) hSpi, htrim]
    exact lintegral_robustObservable M hR hν γ θ₁ e' hp hn
  have hUp : Measurable[outsideSigma M v] fun ω ↦ U ω ^ p := hU.pow_const p
  have hg : Measurable[outsideSigma M w]
      fun ω ↦ R * (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω :=
    (measurable_condLExp _ _ _).const_mul R
  -- `E[U^p S^rob_v | 𝒰_w] = S̄^rob E[U^p | 𝒰_w]`, by independence and the tower property
  have heq : (fun ω ↦ R * (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω)
      =ᵐ[completedLaw M]
        (completedLaw M)⁻[fun ω ↦ U ω ^ p * S ω | outsideSigma M w] := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    refine ae_eq_condLExp (hm := hwc) (completedLaw M) _ hg fun s hs ↦ ?_
    have hsv : MeasurableSet[outsideSigma M v] s := hwv s hs
    have hprod : (∫⁻ ω in s, U ω ^ p * S ω ∂completedLaw M) =
        (∫⁻ ω in s, U ω ^ p ∂completedLaw M) * R := by
      rw [← hmean, ← lintegral_indicator (hwc s hs), ← lintegral_indicator (hwc s hs),
        ← lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hvc hIc
          hind.symm (hUp.indicator hsv) hSI]
      exact lintegral_congr fun ω ↦ Set.indicator_mul_left s (fun η ↦ U η ^ p) S
    rw [hprod, lintegral_const_mul R ((measurable_condLExp _ _ _).mono hwc le_rfl),
      setLIntegral_condLExp hwc (completedLaw M) _ hs, mul_comm]
  refine (condLExp_mono (mΩ := outsideSigma M w) (ae_of_all _ fun ω ↦ ?_)).trans heq.symm.le
  refine Set.indicator_apply_le' (fun hη ↦ ?_) fun _ ↦ zero_le
  exact mul_le_mul_right
    (flatAffineObservable_le_robustObservable ν γ θ₁ n e' p top v ω hη) _

end AnomalousScaling.Weighted
