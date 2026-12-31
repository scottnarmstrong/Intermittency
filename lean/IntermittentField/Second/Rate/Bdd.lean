module

public import IntermittentField.Second.Pathwise.Mixed
public import AnomalousScaling.Root.Defs.Shell
import IntermittentField.Second.Pathwise.Norms

/-!
# From the size of a shell to the bounds of the pathwise estimate

`sections/10-second.tex:54` (Step 3): for a shell `j` and `T(x) = c j(λ x)` (`c = σ̄⁻¹`, `λ = 3^m`), the
quantities of `sopathBdd` (`|Te|`, `|∇·T|` and their Lipschitz constants on `D`) are controlled by the size
`shellWeight` of `j` (value, first and second derivative) on a convex set `S ⊇ λ D`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- Mean value inequality for the Euclidean norm of `Vec d`. -/
private theorem sorate_lipschitz {S : Set (Vec d)} (hS : Convex ℝ S) {F : Vec d → Vec d}
    {F' : Vec d → Vec d →L[ℝ] Vec d} (hF : ∀ x ∈ S, HasFDerivAt F (F' x) x) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ S, ∀ v, vecNorm v ≤ 1 → vecNorm (F' x v) ≤ B) {x y : Vec d} (hx : x ∈ S)
    (hy : y ∈ S) : vecNorm (F x - F y) ≤ B * vecNorm (x - y) := by
  let eqv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun z ↦ eqv.symm (F (eqv z))) (s := eqv ⁻¹' S)
    (f' := fun z ↦ (eqv.symm : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d)).comp ((F' (eqv z)).comp
      (eqv : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d))) (C := B)
    (fun z hz ↦ ((eqv.symm.hasFDerivAt.comp _ ((hF _ hz).comp z eqv.hasFDerivAt))).hasFDerivWithinAt)
    (fun z hz ↦ ContinuousLinearMap.opNorm_le_of_unit_norm hB0 fun u hu ↦
      hB (eqv z) hz (eqv u) (le_of_eq hu) )
    (hS.linear_preimage (eqv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Vec d))
    (x := eqv.symm y) (y := eqv.symm x) (by simpa using hy) (by simpa using hx)
  simp only [ContinuousLinearEquiv.apply_symm_apply, ← map_sub] at key
  exact key

/-- `D ↦ (∑_l (D e_l)_{l a})_a`, the divergence of the matrix field with derivative `D`. -/
private noncomputable def sorateDiv (d : ℕ) : (Vec d →L[ℝ] Mat d) →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun a ↦ ∑ l, ((Matrix.entryLinearMap ℝ ℝ l a).toContinuousLinearMap).comp
    (ContinuousLinearMap.apply ℝ (Mat d) (Pi.single l 1))

private theorem sorateDiv_apply (D : Vec d →L[ℝ] Mat d) (a : Fin d) :
    sorateDiv d D a = ∑ l, D (Pi.single l 1) l a := by
  simp only [sorateDiv, ContinuousLinearMap.pi_apply, sum_apply]
  rfl

private theorem sorate_vecNorm_le_sum (v : Vec d) : vecNorm v ≤ ∑ a, |v a| := by
  rw [vecNorm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a ↦ |v a|)
    fun _ _ ↦ abs_nonneg _

private theorem sorate_vecNorm_single (l : Fin d) : vecNorm (Pi.single l (1 : ℝ) : Vec d) ≤ 1 := by
  simp [vecNorm]

/-- `|∇·T| ≤ d² ‖D‖` when `T` has derivative `D` (all quantities in the norms of `shellWeight`). -/
private theorem sorateDiv_le (D : Vec d →L[ℝ] Mat d) :
    vecNorm (sorateDiv d D) ≤ (d : ℝ) ^ 2 * ShellField.matrixDerivativeNorm D := by
  refine (sorate_vecNorm_le_sum _).trans ?_
  have h : ∀ a, |sorateDiv d D a| ≤ d * ShellField.matrixDerivativeNorm D := fun a ↦ by
    rw [sorateDiv_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ ↦ (abs_entry_le_matrixOperatorNorm _ l a).trans
      (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm D _
        (sorate_vecNorm_single l))).trans ?_
    simp
  refine (Finset.sum_le_sum fun a _ ↦ h a).trans ?_
  simp [sq, mul_assoc]

private theorem sorate_hasFDerivAt (j : ShellField d) (c lam : ℝ) (x : Vec d) :
    HasFDerivAt (fun y : Vec d ↦ c • j (lam • y)) ((c * lam) • ShellField.deriv j (lam • x)) x :=
  (((ShellField.hasFDerivAt j (lam • x)).comp x
    ((hasFDerivAt_id x).const_smul lam)).const_smul c).congr_fderiv (by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change c • ShellField.deriv j (lam • x) (lam • v) = (c * lam) • ShellField.deriv j (lam • x) v
      rw [map_smul, smul_smul])

/-- `A ↦ A e` as a continuous linear map. -/
private noncomputable def sorateEval (e : Vec d) : Mat d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ e
      map_add' := fun A B ↦ Matrix.add_mulVec A B e
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A e }

private theorem sorateEval_apply (e : Vec d) (A : Mat d) : sorateEval e A = A *ᵥ e := rfl

private theorem sorate_vecNorm_mulVec_le {e : Vec d} (he : vecNorm e = 1) (A : Mat d) :
    vecNorm (A *ᵥ e) ≤ matrixOperatorNorm A := by
  have := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A e
  rwa [he, mul_one, sopath_matVecMul_eq] at this

private theorem sorate_div_eq (j : ShellField d) (c lam : ℝ) (x : Vec d) :
    sopathDiv (fun y ↦ c • j (lam • y)) x =
      (c * lam) • sorateDiv d (ShellField.deriv j (lam • x)) := by
  ext a
  rw [sopathDiv, Pi.smul_apply, sorateDiv_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h : HasFDerivAt (fun y : Vec d ↦ (Matrix.entryLinearMap ℝ ℝ l a).toContinuousLinearMap
      (c • j (lam • y))) (((Matrix.entryLinearMap ℝ ℝ l a).toContinuousLinearMap).comp
      ((c * lam) • ShellField.deriv j (lam • x))) x :=
    ((Matrix.entryLinearMap ℝ ℝ l a).toContinuousLinearMap).hasFDerivAt.comp x
      (sorate_hasFDerivAt j c lam x)
  rw [show (fun y : Vec d ↦ (c • j (lam • y)) l a) = fun y ↦
    (Matrix.entryLinearMap ℝ ℝ l a).toContinuousLinearMap (c • j (lam • y)) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  rfl

/-- **Bounds of `T = c j(λ ·)` on `D` from the size of the shell `j`** (Step 3, `10:54`): if `S` is convex,
contains `λ D`, and `j`, `∇j`, `∇²j` are bounded by `W₀, W₁, W₂` on `S`, then `|Te|`, `|∇·T|` and their
Lipschitz constants on `D` are at most `Θ` once `Θ ≥ c W₀, c λ d² W₁, c λ² d² W₂`. -/
theorem sorate_bdd [NeZero d] (j : ShellField d) {c lam W0 W1 W2 Θ : ℝ} (hc : 0 ≤ c)
    (hlam : 0 ≤ lam) {S : Set (Vec d)} (hS : Convex ℝ S)
    (hsub : ∀ x ∈ cube (0 : Vec d) 0, lam • x ∈ S) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2)
    (hj0 : ∀ y ∈ S, matrixOperatorNorm (j y) ≤ W0)
    (hj1 : ∀ y ∈ S, ShellField.matrixDerivativeNorm (ShellField.deriv j y) ≤ W1)
    (hj2 : ∀ y ∈ S, ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j y) ≤ W2)
    (hΘ0 : c * W0 ≤ Θ) (hΘ1 : c * lam * (d : ℝ) ^ 2 * W1 ≤ Θ)
    (hΘ2 : c * lam ^ 2 * (d : ℝ) ^ 2 * W2 ≤ Θ) {e : Vec d} (he : e ⬝ᵥ e = 1) :
    sopathBdd (fun x ↦ c • j (lam • x)) e Θ := by
  have he1 : vecNorm e = 1 := by
    have h := sopath_vecNormSq_smul he 1
    rw [one_smul, one_pow, ← vecNorm_sq_eq_vecNormSq] at h
    nlinarith [vecNorm_nonneg e]
  have hd : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_neZero d))
  have hcl : 0 ≤ c * lam := mul_nonneg hc hlam
  set S' : Set (Vec d) := (fun x ↦ lam • x) ⁻¹' S with hS'
  have hS'c : Convex ℝ S' := hS.linear_preimage (lam • (LinearMap.id : Vec d →ₗ[ℝ] Vec d))
  have hD1 : ∀ y ∈ S', ∀ v : Vec d, vecNorm v ≤ 1 →
      vecNorm (((sorateEval e).comp ((c * lam) • ShellField.deriv j (lam • y))) v) ≤ c * lam * W1 := by
    intro y hy v hv
    rw [ContinuousLinearMap.comp_apply, smul_apply, sorateEval_apply, Matrix.smul_mulVec,
      sopath_vecNorm_smul, abs_of_nonneg hcl]
    exact mul_le_mul_of_nonneg_left ((sorate_vecNorm_mulVec_le he1 _).trans
      ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ hv).trans (hj1 _ hy))) hcl
  have hdiv : ∀ y ∈ S', vecNorm (sopathDiv (fun z ↦ c • j (lam • z)) y) ≤ c * lam * ((d : ℝ) ^ 2 * W1) := by
    intro y hy
    rw [sorate_div_eq, sopath_vecNorm_smul, abs_of_nonneg hcl]
    exact mul_le_mul_of_nonneg_left ((sorateDiv_le _).trans
      (mul_le_mul_of_nonneg_left (hj1 _ hy) (sq_nonneg _))) hcl
  have hD2 : ∀ y ∈ S', ∀ v : Vec d, vecNorm v ≤ 1 →
      vecNorm (((c * lam) • (sorateDiv d).comp ((ShellField.secondDeriv j (lam • y)).comp
        (lam • ContinuousLinearMap.id ℝ (Vec d)))) v) ≤ c * lam ^ 2 * ((d : ℝ) ^ 2 * W2) := by
    intro y hy v hv
    have h1 : (((c * lam) • (sorateDiv d).comp ((ShellField.secondDeriv j (lam • y)).comp
        (lam • ContinuousLinearMap.id ℝ (Vec d)))) v) =
        (c * lam * lam) • sorateDiv d (ShellField.secondDeriv j (lam • y) v) := by
      show (c * lam) • sorateDiv d (ShellField.secondDeriv j (lam • y) (lam • v)) = _
      rw [map_smul, map_smul, smul_smul]
    rw [h1, sopath_vecNorm_smul, abs_of_nonneg (mul_nonneg hcl hlam)]
    calc c * lam * lam * vecNorm (sorateDiv d (ShellField.secondDeriv j (lam • y) v))
        ≤ c * lam * lam * ((d : ℝ) ^ 2 * W2) := mul_le_mul_of_nonneg_left ((sorateDiv_le _).trans
          (mul_le_mul_of_nonneg_left
            ((ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm _ _ hv).trans
              (hj2 _ hy)) (sq_nonneg _))) (mul_nonneg hcl hlam)
      _ = _ := by ring
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Matrix.smul_mulVec, sopath_vecNorm_smul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left ((sorate_vecNorm_mulVec_le he1 _).trans (hj0 _ (hsub x hx)))
      hc).trans hΘ0
  · have := sorate_lipschitz (S := S') hS'c (F := fun y ↦ (c • j (lam • y)) *ᵥ e)
      (F' := fun y ↦ (sorateEval e).comp ((c * lam) • ShellField.deriv j (lam • y)))
      (fun y _ ↦ (sorateEval e).hasFDerivAt.comp y (sorate_hasFDerivAt j c lam y))
      (mul_nonneg hcl hW1) hD1 (hsub x hx) (hsub y hy)
    show vecNorm ((c • j (lam • x)) *ᵥ e - (c • j (lam • y)) *ᵥ e) ≤ _
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _))
    calc c * lam * W1 ≤ c * lam * ((d : ℝ) ^ 2 * W1) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hW1 hd) hcl
      _ = c * lam * (d : ℝ) ^ 2 * W1 := by ring
      _ ≤ Θ := hΘ1
  · refine (hdiv x (hsub x hx)).trans ?_
    calc c * lam * ((d : ℝ) ^ 2 * W1) = c * lam * (d : ℝ) ^ 2 * W1 := by ring
      _ ≤ Θ := hΘ1
  · have := sorate_lipschitz (S := S') hS'c
      (F := fun y ↦ sopathDiv (fun z ↦ c • j (lam • z)) y)
      (F' := fun y ↦ (c * lam) • (sorateDiv d).comp ((ShellField.secondDeriv j (lam • y)).comp
        (lam • ContinuousLinearMap.id ℝ (Vec d))))
      (fun y _ ↦ ?_) (B := c * lam ^ 2 * ((d : ℝ) ^ 2 * W2))
      (mul_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hW2)) hD2
      (hsub x hx) (hsub y hy)
    · refine this.trans (mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _))
      calc c * lam ^ 2 * ((d : ℝ) ^ 2 * W2) = c * lam ^ 2 * (d : ℝ) ^ 2 * W2 := by ring
        _ ≤ Θ := hΘ2
    · simp only [sorate_div_eq]
      exact ((sorateDiv d).hasFDerivAt.comp y (((ShellField.deriv_hasFDerivAt j (lam • y)).comp y
        ((hasFDerivAt_id y).const_smul lam)))).const_smul (c * lam)

/-- `sopathBdd` is monotone in the bound. -/
theorem sorate_bdd_mono {T : Vec d → Mat d} {e : Vec d} {Θ Θ' : ℝ} (h : sopathBdd T e Θ)
    (hΘ : Θ ≤ Θ') : sopathBdd T e Θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun x hx ↦ (h1 x hx).trans hΘ, fun x hx y hy ↦ (h2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hΘ (vecNorm_nonneg _)), fun x hx ↦ (h3 x hx).trans hΘ,
    fun x hx y hy ↦ (h4 x hx y hy).trans (mul_le_mul_of_nonneg_right hΘ (vecNorm_nonneg _))⟩

end IntermittentField
