module

public import IntermittentField.Second.Rate.Shell
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
import IntermittentField.Second.Pathwise.Fields
import IntermittentField.Second.Pathwise.Skew
import IntermittentField.Second.Pathwise.Norms
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Dirichlet.Linear
import IntermittentField.Inviscid.Negative.Cells

/-!
# The two fields of the limit statement

`sections/10-second.tex:55-56` (Step 4): `δB e ∈ L²(D)` (`sorate_memLp_sv`), and
`‖A₀₁e‖_{L²(D)} ≤ 2‖J₀‖_∞‖J₁‖_∞ ≤ 2 M_{m-k₀} M_{m-k₁}` (`sorate_A_le`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- `δB e ∈ L²(D)`: `B_{b₀b₁} e = e + ∇z` with `z ∈ H¹₀(D)` (`sopath_fields`). -/
theorem sorate_memLp_sv [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (k₀ k₁ : ℕ) (ω : ℤ → ShellField d)
    (e : Vec d) :
    MemLp (fun y ↦ secondVariation hν m k₀ k₁ ω y *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have hB : ∀ b₀ b₁, MemLp (fun y ↦ gradMatrix hν m (flipShells m k₀ k₁ b₀ b₁ ω)
      ((3 : ℝ) ^ m • y) *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) := fun b₀ b₁ ↦ by
    obtain ⟨z, hz, -⟩ := sopath_fields hν one_pos m k₀ k₁ b₀ b₁ ω e
    have hg : MemLp (fun y ↦ e + z.grad y) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
      (memLp_const e).add (memLp_pi_iff.2 fun i ↦ z.gradMemL2 i)
    refine hg.ae_eq (hz.mono fun y hy ↦ ?_)
    rw [← hy, sopath_matVecMul_eq]
  have h : (fun y ↦ secondVariation hν m k₀ k₁ ω y *ᵥ e) = (1 / 4 : ℝ) •
      (((fun y ↦ gradMatrix hν m (flipShells m k₀ k₁ false false ω) ((3 : ℝ) ^ m • y) *ᵥ e) -
        (fun y ↦ gradMatrix hν m (flipShells m k₀ k₁ false true ω) ((3 : ℝ) ^ m • y) *ᵥ e) -
        (fun y ↦ gradMatrix hν m (flipShells m k₀ k₁ true false ω) ((3 : ℝ) ^ m • y) *ᵥ e)) +
        (fun y ↦ gradMatrix hν m (flipShells m k₀ k₁ true true ω) ((3 : ℝ) ^ m • y) *ᵥ e)) := by
    funext y
    simp only [secondVariation, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
  rw [h]
  exact ((((hB _ _).sub (hB _ _)).sub (hB _ _)).add (hB _ _)).const_smul _

/-- `‖A₀₁e‖_{L²(D)} ≤ 2 M₀ M₁` and `A₀₁e ∈ L²(D)`, with `M_i = M_{m-k_i}(□_m)`. -/
theorem sorate_A_le [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : ℤ → ShellField d) {e : Vec d}
    (he : e ⬝ᵥ e = 1) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → Vec d → Vec d := fun k ↦ shellResponseGrad (fun x ↦ J k x *ᵥ e)
    let A : Vec d → Vec d := shellResponseGrad (fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x)
    let M : ℕ → ℝ := fun k ↦ (Root.shellSize γ (m - k) (cube (0 : Vec d) m) (ω (m - k))).toReal
    Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (A x)) ≤ 2 * (M k₀ * M k₁) := by
  intro J V A M
  have he1 : vecNorm e = 1 := by
    have h := sopath_vecNormSq_smul he 1
    rw [one_smul, one_pow, ← vecNorm_sq_eq_vecNormSq] at h
    nlinarith [vecNorm_nonneg e]
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ ENNReal.toReal_nonneg
  have hJ : ∀ k, ∀ x ∈ cube (0 : Vec d) 0, ∀ v, vecNorm (J k x *ᵥ v) ≤ M k * vecNorm v :=
    fun k x hx v ↦ sorate_unitShell_le γ m k ω hx v
  have hJm : ∀ k, MemLp (fun x ↦ J k x *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    fun k ↦ sodir_unitShell_memLp γ m k ω e
  have hV : ∀ k, ∫ x in cube (0 : Vec d) 0, vecNormSq (V k x) ≤ M k ^ 2 := fun k ↦
    (sodir_energy (hJm k)).trans (sopath_integral_le fun x hx ↦ by
      simpa only [he1, mul_one] using hJ k x hx e)
  have hVm : ∀ k, MemLp (V k) 2 (volume.restrict (cube (0 : Vec d) 0)) := fun k ↦
    sodir_memLp_grad _
  have hC : ∀ k, ContDiff ℝ 2 (J k) := fun k ↦ sodir_unitShell_contDiff γ m k ω
  set G : Vec d → Vec d := fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x with hG
  have hGm : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_memLp_mulVec (hC k₀) (hVm k₁)).add (sopath_memLp_mulVec (hC k₁) (hVm k₀))
  have hpt : ∀ x ∈ cube (0 : Vec d) 0, vecNormSq (G x) ≤
      2 * M k₀ ^ 2 * vecNormSq (V k₁ x) + 2 * M k₁ ^ 2 * vecNormSq (V k₀ x) := fun x hx ↦ by
    have h1 : vecNorm (G x) ≤ M k₀ * vecNorm (V k₁ x) + M k₁ * vecNorm (V k₀ x) := by
      refine le_trans ?_ (add_le_add (hJ k₀ x hx _) (hJ k₁ x hx _))
      simp only [hG, vecNorm, WithLp.toLp_add]
      exact norm_add_le _ _
    have h2 := pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
    rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq]
    nlinarith [sq_nonneg (M k₀ * vecNorm (V k₁ x) - M k₁ * vecNorm (V k₀ x))]
  have hi : ∀ k, Integrable (fun x ↦ vecNormSq (V k x)) (volume.restrict (cube (0 : Vec d) 0)) :=
    fun k ↦ sopath_integrable_normSq (hVm k)
  have h3 : ∫ x in cube (0 : Vec d) 0, vecNormSq (G x) ≤ (2 * (M k₀ * M k₁)) ^ 2 := by
    have h4 := integral_mono_ae (sopath_integrable_normSq hGm)
      (((hi k₁).const_mul (2 * M k₀ ^ 2)).add ((hi k₀).const_mul (2 * M k₁ ^ 2)))
      ((ae_restrict_iff' ivneg_measurableSet_cube).2 (Filter.Eventually.of_forall hpt))
    simp only [Pi.add_apply] at h4
    rw [integral_add ((hi k₁).const_mul _) ((hi k₀).const_mul _), integral_const_mul,
      integral_const_mul] at h4
    nlinarith [mul_le_mul_of_nonneg_left (hV k₁) (by positivity : 0 ≤ 2 * M k₀ ^ 2),
      mul_le_mul_of_nonneg_left (hV k₀) (by positivity : 0 ≤ 2 * M k₁ ^ 2)]
  have h5 := (sodir_energy hGm).trans h3
  have h6 : 0 ≤ 2 * (M k₀ * M k₁) := mul_nonneg zero_le_two (mul_nonneg (hM0 _) (hM0 _))
  exact (Real.sqrt_le_sqrt h5).trans_eq (Real.sqrt_sq h6)

end IntermittentField
