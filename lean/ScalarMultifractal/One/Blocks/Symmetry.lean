module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Prelim.Pullback.Environment
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.Window.Linear
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.MeasureProps.Mean.Cov
import IntermittentField.Inviscid.MeasureProps.Mean.Symm
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.MeasureProps.Props.Psd
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.Viscous

/-! # The energy measure under the signed permutations (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:46`. For a signed permutation matrix `R` and `ω^R = ω^{R,0}`, almost
surely `𝓜(E; ω) = R 𝓜(R⁻¹E; ω^R) Rᵗ` for all Borel sets `E`: the two sides have the same integrals
against the continuous functions, as limits of the viscous measures. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The map `Z ↦ R Z Rᵗ` on matrices. -/
@[expose] noncomputable def conjMap (R : Mat d) : Mat d →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ R * Z * R.transpose
      map_add' := fun Z W ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z ↦ by simp }

theorem conjMap_apply (R Z : Mat d) : conjMap R Z = R * Z * R.transpose := rfl

/-- The matrix measure `E ↦ R m(R⁻¹E) Rᵗ`. -/
@[expose] noncomputable def conjMeasure (R : Mat d) (m : VectorMeasure (Vec d) (Mat d)) :
    VectorMeasure (Vec d) (Mat d) :=
  (m.mapRange (conjMap R).toLinearMap.toAddMonoidHom (conjMap R).continuous).map (matVecMul R)

private theorem measurable_matVecMul (R : Mat d) : Measurable (matVecMul R) :=
  (Matrix.mulVecLin R).continuous_of_finiteDimensional.measurable

theorem conjMeasure_apply (R : Mat d) (m : VectorMeasure (Vec d) (Mat d)) {E : Set (Vec d)}
    (hE : MeasurableSet E) :
    conjMeasure R m E = R * m (matVecMul R ⁻¹' E) * R.transpose := by
  rw [conjMeasure, VectorMeasure.map_apply _ (measurable_matVecMul R) hE]
  rfl

/-- `L (∫ g dm) = ∫ g d(L ∘ m)` for matrix-valued `L`. -/
private theorem conjMap_integral {K : Set (Vec d)} (hK : IsCompact K)
    {m : VectorMeasure (Vec d) (Mat d)} (hm : ∀ E, MeasurableSet E → m E = m (E ∩ K)) (R : Mat d)
    {g : Vec d → ℝ} (hg : Continuous g) :
    conjMap R (∫ᵛ x, g x ∂•m) =
      ∫ᵛ x, g x ∂•(m.mapRange (conjMap R).toLinearMap.toAddMonoidHom (conjMap R).continuous) := by
  let e (a b : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) a)
  ext a b
  have h₁ := ivprop_comp_integral hK hm ((e a b).comp (conjMap R)) hg
  have h₂ := ivprop_comp_integral hK
    (m := m.mapRange (conjMap R).toLinearMap.toAddMonoidHom (conjMap R).continuous)
    (fun E hE ↦ congrArg (conjMap R) (hm E hE)) (e a b) hg
  exact h₁.trans h₂.symm

/-- `∫_D f JᵗJ (ω) = R (∫_D f(R·) JᵗJ (ω^R)) Rᵗ`. -/
private theorem weighted_conj [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v}) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ x : Vec d, matVecMul R x ∈ cube 0 0 ↔ x ∈ cube 0 0) (ω : ℤ → ShellField d)
    {f : Vec d → ℝ} (hf : Continuous f) :
    ivmeasC_A M ν ω f = conjMap R (ivmeasC_A M ν (envPull R 0 ω) fun x ↦ f (matVecMul R x)) := by
  have hV : cube (0 : Vec d) 0 = (fun x ↦ matVecMul R (x + 0)) ⁻¹' cube 0 0 := by
    ext x; simp only [Set.mem_preimage, add_zero, hpres]
  have hmp : MeasurePreserving (matVecMul R) (volume.restrict (cube 0 0))
      (volume.restrict (cube 0 0)) := by
    simpa only [add_zero] using measurePreserving_cubeMotion hR 0 hV
  have hRR : R * R.transpose = 1 := orthogonal_mul_transpose hR
  set N : Vec d → Mat d := fun x ↦ (gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x
  set N' : Vec d → Mat d := fun x ↦
    (gradMatrix ν.2 0 (envPull R 0 ω) x).transpose * gradMatrix ν.2 0 (envPull R 0 ω) x
  have hN : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), conjMap R (N' x) = N (matVecMul R x) := by
    filter_upwards [ivpropA_gradMatrix_conj ν.2 hR hpres ω] with x hx
    have h : N' x = R.transpose * N (matVecMul R x) * R := by
      simp only [N', N, ← hx, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R R.transpose, hRR, Matrix.one_mul]
    rw [conjMap_apply, h]
    calc R * (R.transpose * N (matVecMul R x) * R) * R.transpose
        = (R * R.transpose) * N (matVecMul R x) * (R * R.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRR, Matrix.one_mul, Matrix.mul_one]
  have hc : Continuous fun x ↦ f (matVecMul R x) :=
    hf.comp (Matrix.mulVecLin R).continuous_of_finiteDimensional
  obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hint (c e : Fin d) : Integrable (fun x ↦ f (matVecMul R x) * N' x c e)
      (volume.restrict (cube 0 0)) :=
    (ivpropA_integrable_entry ν (envPull R 0 ω) c e).bdd_mul hc.aestronglyMeasurable
      (ae_restrict_of_forall_mem (cube_isDomain 0 0).1.measurableSet fun x hx ↦ hB x (subset_closure hx))
  have hent (A : Mat d) (a b : Fin d) : conjMap R A a b = ∑ e, ∑ c, R a c * A c e * R b e := by
    simp only [conjMap_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hmain (a b : Fin d) : ∫ x in cube (0 : Vec d) 0, f x * N x a b =
      ∑ e, ∑ c, R a c * (∫ x in cube (0 : Vec d) 0, f (matVecMul R x) * N' x c e) * R b e := by
    have hemb : MeasurableEmbedding (matVecMul R) := by
      refine Continuous.measurableEmbedding
        (Matrix.mulVecLin R).continuous_of_finiteDimensional fun x y hxy ↦ ?_
      rw [← matVecMul_transpose_matVecMul hR x, ← matVecMul_transpose_matVecMul hR y]
      exact congrArg _ hxy
    rw [← hmp.integral_comp hemb fun x ↦ f x * N x a b]
    simp only [← integral_mul_const, ← integral_const_mul]
    refine (integral_congr_ae ?_).trans ((integral_finsetSum _ fun e _ ↦ integrable_finsetSum _
      fun c _ ↦ ((hint c e).const_mul (R a c)).mul_const (R b e)).trans
      (Finset.sum_congr rfl fun e _ ↦ integral_finsetSum _ fun c _ ↦
        ((hint c e).const_mul (R a c)).mul_const (R b e)))
    filter_upwards [hN] with x hx
    rw [← hx, hent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun c _ ↦ by ring)
  ext a b
  rw [hent, ivmeasC_A_apply, hmain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [ivmeasC_A_apply]
  ring

private theorem S_conjMap_le {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Z : Mat d) : ivprop_S (conjMap R Z) ≤ (d : ℝ) * d * ivprop_S Z := by
  refine (ivprop_S_le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (TwoLevel.matrixOperatorNorm_conj_orthogonal hR Z).trans_le (ivprop_opNorm_le_S Z)

/-- Two limits in `L¹` of random matrices, the second read along a measure-preserving map. -/
private theorem ae_eq_of_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filter ι} [F.NeBot] {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {T : Ω → Ω}
    (hT : MeasurePreserving T P P) {Z Z' : Ω → Mat d} {B B' : ι → Ω → Mat d} (hZ : Measurable Z)
    (hZ' : Measurable Z') (hB : ∀ i, Measurable (B i)) (hB' : ∀ i, Measurable (B' i))
    (h : ∀ i ω, B i ω = conjMap R (B' i (T ω)))
    (h₁ : Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (ivprop_S (B i ω - Z ω)) ∂P) F (𝓝 0))
    (h₂ : Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (ivprop_S (B' i ω - Z' ω)) ∂P) F (𝓝 0)) :
    ∀ᵐ ω ∂P, Z ω = conjMap R (Z' (T ω)) := by
  have hSm {G : Ω → Mat d} (hG : Measurable G) : Measurable fun ω ↦ ENNReal.ofReal (ivprop_S (G ω)) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_)
    exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG)).abs
  have hsub {G G' : Ω → Mat d} (hG : Measurable G) (hG' : Measurable G') :
      Measurable fun ω ↦ G ω - G' ω := measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG)).sub
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG'))
  have hc : Measurable (conjMap R) := (conjMap R).continuous.measurable
  have hz : ∫⁻ ω, ENNReal.ofReal (ivprop_S (Z ω - conjMap R (Z' (T ω)))) ∂P = 0 := by
    have hlim := h₁.add (ENNReal.Tendsto.const_mul h₂
      (Or.inr (ENNReal.ofReal_ne_top (r := (d : ℝ) * d))))
    rw [mul_zero, add_zero] at hlim
    refine le_antisymm (ge_of_tendsto' hlim fun i ↦ ?_) bot_le
    rw [← hT.lintegral_comp (hSm (hsub (hB' i) hZ')), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hSm (hsub (hB i) hZ))]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (ivprop_S_nonneg _)
      (mul_nonneg (by positivity) (ivprop_S_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ := S_conjMap_le hR (B' i (T ω) - Z' (T ω))
    rw [map_sub, ← h i ω] at h₃
    have h₄ := ivprop_S_sub_le (Z ω - conjMap R (Z' (T ω))) (B i ω - conjMap R (Z' (T ω)))
    rw [sub_sub_sub_cancel_right, ← ivprop_S_neg (_ - B i ω), neg_sub] at h₄
    linarith only [h₃, h₄]
  have hz' := (lintegral_eq_zero_iff (hSm (hsub hZ (hc.comp (hZ'.comp hT.measurable))))).1 hz
  filter_upwards [hz'] with ω hω
  have h0 := le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (ivprop_S_nonneg _)
  ext a b
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _).1
    h0 a (Finset.mem_univ a)
  exact sub_eq_zero.1 (abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ abs_nonneg _).1
    h b (Finset.mem_univ b)))

/-- The integrals of a continuous function under a signed permutation. -/
private theorem ae_integral_eq [NeZero d] (M : ABKModel d) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ x : Vec d, matVecMul R x ∈ cube 0 0 ↔ x ∈ cube 0 0) {f : Vec d → ℝ}
    (hf : Continuous f) :
    ∀ᵐ ω ∂M.P.toMeasure, ∫ᵛ x, f x ∂•μ ω =
      conjMap R (∫ᵛ x, f (matVecMul R x) ∂•μ (envPull R 0 ω)) := by
  have hlaw : MeasurePreserving (envPull (d := d) R 0) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull R 0, map_envPull M hrot hR 0⟩
  have hfφ : Continuous fun x ↦ f (matVecMul R x) :=
    hf.comp (Matrix.mulVecLin R).continuous_of_finiteDimensional
  have h₁ := ivprop_conv M hμ hf one_pos
  have h₂ := ivprop_conv M hμ hfφ one_pos
  simp only [ENNReal.rpow_one] at h₁ h₂
  have hA {g : Vec d → ℝ} (hg : Continuous g) (ν : {v : ℝ // 0 < v}) :
      Measurable fun ω ↦ ivmeasC_A M ν ω g := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    simp only [ivmeasC_A_apply]
    exact (ivuniq_measurable_energyIntegral ν.2 0 hg a b).const_mul _
  have := ivlim_neBot
  exact ae_eq_of_tendsto hR hlaw (Z := fun ω ↦ ∫ᵛ x, f x ∂•μ ω)
    (Z' := fun ω ↦ ∫ᵛ x, f (matVecMul R x) ∂•μ ω) (B := fun ν ω ↦ ivmeasC_A M ν ω f)
    (B' := fun ν ω ↦ ivmeasC_A M ν ω fun x ↦ f (matVecMul R x))
    (ivprop_measurable_Z M hμ hf) (ivprop_measurable_Z M hμ hfφ)
    (hA hf) (hA hfφ) (fun ν ω ↦ weighted_conj M ν hR hpres ω hf) h₁ h₂

/-- **The energy measure under a signed permutation.** Almost surely
`𝓜(E; ω) = R 𝓜(R⁻¹E; ω^{R,0}) Rᵗ` for all Borel sets `E`. -/
theorem ae_eq_conj_map (M : ABKModel d) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ) {R : Mat d}
    (hS : IsSignedPermutationMatrix R) :
    ∀ᵐ ω ∂M.P.toMeasure, μ ω = conjMeasure R (μ (envPull R 0 ω)) := by
  have := neZero_of_model M
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ _).2 hS.mul_transpose_self
  obtain ⟨-, -, hpres, -⟩ := FirstOrder.mean_signedPermutation_geometry hS
  let φ : Vec d ≃ₜ Vec d := ⟨⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
    matVecMul_matVecMul_transpose hR⟩, (Matrix.mulVecLin R).continuous_of_finiteDimensional,
    (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional⟩
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  have hφK : φ ⁻¹' closure (cube 0 0) = closure (cube 0 0) := by
    rw [φ.preimage_closure]
    congr 1
    ext x
    exact hpres 0 x
  obtain ⟨f, hf, hd⟩ := ivuniq_exists_dense hK
  have key := ae_all_iff.2 fun n ↦ ae_integral_eq M hrot hμ hR (hpres 0) (hf n)
  filter_upwards [key] with ω hω
  refine ivuniq_eq_of_dense hK (hμ.1 ω) (fun E hE ↦ ?_) hf hd fun n ↦ ?_
  · have h : matVecMul R ⁻¹' (E ∩ closure (cube 0 0)) = matVecMul R ⁻¹' E ∩ closure (cube 0 0) := by
      rw [Set.preimage_inter]
      exact congrArg _ hφK
    refine (conjMeasure_apply R _ hE).trans (Eq.trans ?_ (conjMeasure_apply R _
      (hE.inter isClosed_closure.measurableSet)).symm)
    rw [h]
    exact congrArg (fun Z ↦ R * Z * R.transpose) (hμ.1 _ _ (measurable_matVecMul R hE))
  · refine (hω n).trans ((conjMap_integral hK (hμ.1 _) R ((hf n).comp φ.continuous)).trans ?_)
    exact (φ.measurableEmbedding.integral_map_vectorMeasure).symm

end ScalarMultifractal.One.Blocks
