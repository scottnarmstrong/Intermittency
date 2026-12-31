module

public import IntermittentField.Signed.NinthId.Pairing
import IntermittentField.Signed.Rep.Pairing
import IntermittentField.Signed.Top.Ibp
import IntermittentField.Inviscid.Cells.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# Identification of `T_{A_*} e`: integration by parts at positive viscosity

`sections/07-inviscid.tex:297-299`. For `ν > 0` and a test matrix `Φ` with all entries supported in the open cube
`A_*`, `⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩ = -∑_{i,j} e_j ∫ U^ν ∂_iΦ_{ij}`, with `U^ν = ∑_k e_k u^ν_0[e_k]` (`cnid_L_eq_ibp`): no
boundary term, since `Φ` vanishes near `∂A_*`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤
local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `U^ν = ∑_k e_k u^ν_0[e_k]` (`u^ν_0[e] = TwoLevel.solutionFun` is linear in `e`; this form avoids using it). -/
@[expose] noncomputable def cnid_U [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y : Vec d) : ℝ :=
  ∑ k, e k * TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y

/-- `u^ν_0[ξ] - ℓ_ξ` is in `L²(D)`. -/
theorem cnid_memLp_sol [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun y ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 y - vecDot ξ y) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by
  have := Lp.memLp (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube (0 : Vec d) 0) (cube_isDomain 0 0)
    (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))
  simpa [TwoLevel.solutionFun] using this

/-- An `L²(D)` function (zero off `D`) times a continuous compactly supported function is integrable. -/
theorem cnid_integrable_indicator {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Continuous G) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) ↦ (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) * G x := by
  have hD := (cube_isDomain (d := d) 0 0).1.measurableSet
  have h1 : IntegrableOn (fun y ↦ G (WithLp.toLp 2 y) * f y) (cube (0 : Vec d) 0) :=
    sgrep_memLp_mul (hG.comp (PiLp.continuous_toLp 2 _)) hf
  have h2 : Integrable (fun y : Vec d ↦ (cube (0 : Vec d) 0).indicator (fun y ↦ f y * G (WithLp.toLp 2 y)) y) :=
    (integrable_indicator_iff hD).2 (h1.congr_fun (fun y _ ↦ mul_comm _ _) hD)
  have h3 := ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Vec d)).symm.measurableEmbedding).2 h2
  refine h3.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx]

/-- `U^ν g = ∑_k e_k 𝟙_D (u^ν_0[e_k] - ℓ_{e_k}) g + ℓ_e g`, when `g ≠ 0` only inside `D`. -/
theorem cnid_U_mul [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (x : Vec d) {g : ℝ}
    (hg : g ≠ 0 → x ∈ cube (0 : Vec d) 0) :
    cnid_U e ν ω x * g = ∑ k, e k * ((cube (0 : Vec d) 0).indicator (fun y ↦ TwoLevel.solutionFun (cube 0 0)
      (cube_isDomain 0 0) (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
        (Pi.single k 1) 0 y - vecDot (Pi.single k 1 : Vec d) y) x * g) + vecDot e x * g := by
  by_cases h0 : g = 0
  · simp [h0]
  · have hD := hg h0
    have hl : vecDot e x = ∑ k, e k * vecDot (Pi.single k 1 : Vec d) x := by
      simp [vecDot, Pi.single_apply]
    simp only [Set.indicator_of_mem hD, cnid_U]
    rw [hl]
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `U^ν G` is integrable for `G` continuous with compact support inside `D`. -/
theorem cnid_integrable_U [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Continuous G) (hGs : HasCompactSupport G)
    (hGD : ∀ x, G x ≠ 0 → WithLp.ofLp x ∈ cube (0 : Vec d) 0) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) ↦ cnid_U e ν ω (WithLp.ofLp x) * G x := by
  have hℓi : Integrable fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot e (WithLp.ofLp x) * G x :=
    ((by unfold vecDot; fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot e (WithLp.ofLp x)).mul hG
      ).integrable_of_hasCompactSupport hGs.mul_left
  refine ((integrable_finsetSum _ fun k _ ↦
    (cnid_integrable_indicator (cnid_memLp_sol ν ω (Pi.single k 1)) hG).const_mul (e k)).add hℓi).congr
    (Eventually.of_forall fun x ↦ (cnid_U_mul e ν ω _ (hGD x)).symm)

/-- The `(i, j)` derivative `∂_iΦ_{ij}` of a test function supported in `A_*` vanishes off `A_*`. -/
private theorem cnid_fderiv_mem {φ : TF d} (hφ : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) ≠ 0) : WithLp.ofLp x ∈ cube (0 : Vec d) (-2) :=
  hφ (support_fderiv_subset ℝ (fun h ↦ hx (by simp [h])))

/-- **Integration by parts at positive viscosity** (07:297-299): for `ν > 0` and a test matrix `Φ` with all entries
supported in `A_*`, `⟨Φ, 𝟙_{A_*} J^ν_0 e eᵀ⟩ = -∑_{i,j} e_j ∫ U^ν ∂_iΦ_{ij}`. -/
theorem cnid_L_eq_ibp [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (Φ : CnTest d)
    (hΦ : ∀ i j, tsupport (Φ i j) ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)) :
    cnlim_L e ν ω Φ = -∑ i, ∑ j, e j * ∫ x : EuclideanSpace ℝ (Fin d), cnid_U e ν ω (WithLp.ofLp x) *
      fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1) := by
  set Ψ : EuclideanSpace ℝ (Fin d) → Mat d := fun x ↦ Matrix.of fun i k ↦ e k * ∑ j, e j * Φ i j x with hΨ
  have hΦd : ∀ i j, Differentiable ℝ (fun y ↦ Φ i j y) := fun i j ↦ (Φ i j).contDiff.differentiable (by simp)
  have hΨs : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Ψ y i k) := fun i k ↦
    contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul (Φ i j).contDiff)
  have hzero : ∀ (x : EuclideanSpace ℝ (Fin d)), WithLp.ofLp x ∉ cube (0 : Vec d) (-2) → ∀ i j, Φ i j x = 0 :=
    fun x hx i j ↦ by
      by_contra h
      exact hx (hΦ i j (subset_tsupport _ h))
  -- the pairing is the pairing of `Ψ` with `𝟙_D J^ν`
  have h1 : cnlim_L e ν ω Φ = MatrixChaos.funPairing Ψ
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) := by
    unfold cnlim_L MatrixChaos.funPairing
    congr 1
    funext x
    simp only [MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix, Matrix.of_apply, hΨ,
      Matrix.vecMulVec_apply]
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
    · have hD : WithLp.ofLp x ∈ cube (0 : Vec d) 0 := ivcells_cube_two_subset hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hD, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [hzero x hx]
  rw [h1, sgrep_funPairing_eq ν.2 ω Ψ hΨs]
  set G : Fin d → Fin d → (E d) → ℝ := fun i j x ↦ fderiv ℝ (fun y ↦ Φ i j y) x (EuclideanSpace.single i 1)
    with hG
  set f : Fin d → Vec d → ℝ := fun k y ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
    (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0 y -
      vecDot (Pi.single k 1) y with hf
  set J : Fin d → Fin d → Fin d → ℝ := fun k i j ↦
    ∫ x : E d, (cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) * G i j x with hJ
  have hGc : ∀ i j, Continuous (G i j) := fun i j ↦ (cnid_fderiv_cont (Φ i j) i).1
  have hGs : ∀ i j, HasCompactSupport (G i j) := fun i j ↦ (cnid_fderiv_cont (Φ i j) i).2
  have hJi : ∀ k i j, Integrable fun x : E d ↦
      (cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) * G i j x := fun k i j ↦
    cnid_integrable_indicator (cnid_memLp_sol ν ω (Pi.single k 1)) (hGc i j)
  have hΦi : ∀ i j, Integrable fun x : E d ↦ Φ i j x := fun i j ↦
    (Φ i j).continuous.integrable_of_hasCompactSupport (Φ i j).hasCompactSupport
  -- the derivative of `Ψ`
  have hfd : ∀ i k (x : E d), fderiv ℝ (fun y ↦ Ψ y i k) x (EuclideanSpace.single i 1) =
      e k * ∑ j, e j * G i j x := fun i k x ↦ by
    have : HasFDerivAt (fun y ↦ Ψ y i k) (e k • ∑ j, e j • fderiv ℝ (fun y ↦ Φ i j y) x) x :=
      (HasFDerivAt.fun_sum (fun j _ ↦ ((hΦd i j x).hasFDerivAt).const_mul (e j))).const_mul (e k)
    rw [this.fderiv]
    simp [hG, _root_.sum_apply]
  have hterm : ∀ i k, ∫ x : E d, (cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) *
      fderiv ℝ (fun y ↦ Ψ y i k) x (EuclideanSpace.single i 1) = ∑ j, (e k * e j) * J k i j := fun i k ↦ by
    have e1 : ∀ x : E d, (cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) *
        fderiv ℝ (fun y ↦ Ψ y i k) x (EuclideanSpace.single i 1) =
        ∑ j, (e k * e j) * ((cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) * G i j x) := fun x ↦ by
      rw [hfd, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun j _ ↦ (hJi k i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hpre : ∀ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Ψ x k k = ∑ j, (e k * e j) * ∫ x : E d, Φ k j x :=
    fun k ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [hΨ, Matrix.of_apply]
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [integral_finsetSum _ fun j _ ↦ (hΦi k j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro x hx
      have : ∀ j, Φ k j x = 0 := fun j ↦ hzero x (fun h ↦ hx (ivcells_cube_two_subset h)) k j
      simp [hΨ, this]
  have hU : ∀ i j, ∫ x : E d, cnid_U e ν ω (WithLp.ofLp x) * G i j x =
      (∑ k, e k * J k i j) - e i * ∫ x : E d, Φ i j x := fun i j ↦ by
    have e1 : ∀ x : E d, cnid_U e ν ω (WithLp.ofLp x) * G i j x =
        ∑ k, e k * ((cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) * G i j x) +
          vecDot e (WithLp.ofLp x) * G i j x := fun x ↦
      cnid_U_mul e ν ω _ fun hx ↦ ivcells_cube_two_subset (cnid_fderiv_mem (hΦ i j) i hx)
    obtain ⟨hc, hcs⟩ := cnid_fderiv_cont (Φ i j) i
    have hℓi : Integrable fun x : E d ↦ vecDot e (WithLp.ofLp x) * G i j x :=
      ((by unfold vecDot; fun_prop : Continuous fun x : E d ↦ vecDot e (WithLp.ofLp x)).mul hc
        ).integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [e1]
    rw [integral_add (integrable_finsetSum _ fun k _ ↦ (hJi k i j).const_mul _) hℓi,
      integral_finsetSum _ fun k _ ↦ (hJi k i j).const_mul _, sgtop_integral_vecDot_fderiv e (Φ i j) i]
    simp only [integral_const_mul, hJ]
    ring
  have hmain : (∑ i, ∑ k, -∫ x : E d, (cube (0 : Vec d) 0).indicator (f k) (WithLp.ofLp x) *
        fderiv ℝ (fun y ↦ Ψ y i k) x (EuclideanSpace.single i 1)) +
      ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Ψ x k k =
      -∑ i, ∑ j, e j * ∫ x : E d, cnid_U e ν ω (WithLp.ofLp x) * G i j x := by
    simp only [hterm, hpre, hU, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ i, ∑ k, ∑ j, (e k * e j) * J k i j = ∑ i, ∑ j, e j * ∑ k, e k * J k i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∑ k, ∑ j, (e k * e j) * ∫ x : E d, Φ k j x = ∑ i, ∑ j, e j * (e i * ∫ x : E d, Φ i j x) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h3]
    ring
  exact hmain

end IntermittentField
