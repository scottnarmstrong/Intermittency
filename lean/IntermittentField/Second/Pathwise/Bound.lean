module

public import IntermittentField.Second.Pathwise.Mixed
public import IntermittentField.Second.Pathwise.Fields
public import IntermittentField.Second.Flip.Basic
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.unitShell
import IntermittentField.Second.Dirichlet.Shell

/-!
# The pathwise bound (e.second.pathwise)

`sections/10-second.tex:40-52`. For every realization `ω` of the shells (with the lower tail event of the
shell law) the functional of `secondVariation_rate`,
`Φ ↦ ∫ 𝟙_D(δB e - t₀t₁A₀₁e) · Φ e`, has `(H^{1/4})^*` norm at most `C Θ² ℰ(1+ℰ)⁵`. The sign fields are
`A_{b₀b₁} = σ̄_m⁻¹ a_m^{b₀b₁}(3^m ·)` (`sopathCoeff`) and `t_i J_i = σ̄_m⁻¹ j_{m-k_i}(3^m ·)`, so that
`A_{b₀b₁} = A_{11} + 2 t₀J₀(1-b₀) + 2 t₁J₁(1-b₁)` (`soflip_coeffField`); then `sopath_fields`, `sopath_mixed`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support MatrixChaos
open scoped Matrix Matrix.Norms.Elementwise ENNReal

variable {d : ℕ}

/-- `t_k J^{[k]}(3^k x) = σ⁻¹ j_{m-k}(3^m x)` for `t_k = 3^{γ(m-k)}/σ`. -/
theorem sopath_shell_eq {γ σ : ℝ} (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (x : Vec d) :
    ((3 : ℝ) ^ (γ * ((m : ℝ) - k)) / σ) • unitShell γ m k ω ((3 : ℝ) ^ k • x) =
      σ⁻¹ • ω (m - k) ((3 : ℝ) ^ m • x) := by
  rw [sodir_unitShell_eq, smul_smul, Real.rpow_neg (by norm_num)]
  congr 1
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']

/-- The coefficient of a flipped sample in the coordinates of `D` (`soflip_coeffField` at the cutoff `m`):
each negated shell `j_{m-k_i}` contributes `-2 j_{m-k_i}`. -/
theorem sopath_coeff_flip [NeZero d] (ν σ : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (m : ℤ) {k₀ k₁ : ℕ} (hk : k₀ < k₁) (b₀ b₁ : Bool) (x : Vec d) :
    sopathCoeff ν σ m k₀ k₁ b₀ b₁ ω x = σ⁻¹ • (coeffField ν m ω ((3 : ℝ) ^ m • x) -
      (if b₀ then (2 : ℝ) • ω (m - k₀) ((3 : ℝ) ^ m • x) else 0) -
      (if b₁ then (2 : ℝ) • ω (m - k₁) ((3 : ℝ) ^ m • x) else 0)) := by
  have h0 : m - (k₀ : ℤ) ≤ m := by omega
  have h1 : m - (k₁ : ℤ) ≤ m := by omega
  rw [sopathCoeff]
  show σ⁻¹ • coeffField ν m (flipShells m k₀ k₁ b₀ b₁ ω) ((3 : ℝ) ^ m • x) = _
  rw [soflip_coeffField ν hω m m (Nat.ne_of_lt hk) b₀ b₁]
  cases b₀ <;> cases b₁ <;> simp [h0, h1]

/-- `∇𝓡(c₀J₀ ∇𝓡(c₁J₁e) + c₁J₁ ∇𝓡(c₀J₀e)) = c₀c₁ ∇𝓡(J₀ V₁ + J₁ V₀)` a.e. (`V_i = ∇𝓡(J_i e)`). -/
theorem sopath_gstar [NeZero d] {J₀ J₁ : Vec d → Mat d} (h₀ : ContDiff ℝ 2 J₀)
    (h₁ : ContDiff ℝ 2 J₁) (c₀ c₁ : ℝ) (e : Vec d) :
    shellResponseGrad (fun x ↦ (c₀ • J₀ x) *ᵥ shellResponseGrad (fun y ↦ (c₁ • J₁ y) *ᵥ e) x +
        (c₁ • J₁ x) *ᵥ shellResponseGrad (fun y ↦ (c₀ • J₀ y) *ᵥ e) x) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun y ↦ (c₀ * c₁) • shellResponseGrad
        (fun x ↦ J₀ x *ᵥ shellResponseGrad (fun y ↦ J₁ y *ᵥ e) x +
          J₁ x *ᵥ shellResponseGrad (fun y ↦ J₀ y *ᵥ e) x) y := by
  have hJ0 : MemLp (fun y ↦ J₀ y *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    sodir_memLp_of_continuous (h₀.continuous.matrix_mulVec continuous_const)
  have hJ1 : MemLp (fun y ↦ J₁ y *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    sodir_memLp_of_continuous (h₁.continuous.matrix_mulVec continuous_const)
  have hρ0 := sodir_memLp_grad (fun y ↦ J₀ y *ᵥ e)
  have hρ1 := sodir_memLp_grad (fun y ↦ J₁ y *ᵥ e)
  have s1 : shellResponseGrad (fun y ↦ (c₁ • J₁ y) *ᵥ e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ c₁ • shellResponseGrad (fun y ↦ J₁ y *ᵥ e) x := by
    have : (fun y ↦ (c₁ • J₁ y) *ᵥ e) = fun y ↦ c₁ • (J₁ y *ᵥ e) :=
      funext fun y ↦ Matrix.smul_mulVec _ _ _
    rw [this]; exact sodir_smul c₁ hJ1
  have s0 : shellResponseGrad (fun y ↦ (c₀ • J₀ y) *ᵥ e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ c₀ • shellResponseGrad (fun y ↦ J₀ y *ᵥ e) x := by
    have : (fun y ↦ (c₀ • J₀ y) *ᵥ e) = fun y ↦ c₀ • (J₀ y *ᵥ e) :=
      funext fun y ↦ Matrix.smul_mulVec _ _ _
    rw [this]; exact sodir_smul c₀ hJ0
  have hF : MemLp (fun x ↦ J₀ x *ᵥ shellResponseGrad (fun y ↦ J₁ y *ᵥ e) x +
      J₁ x *ᵥ shellResponseGrad (fun y ↦ J₀ y *ᵥ e) x) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_memLp_mulVec h₀ hρ1).add (sopath_memLp_mulVec h₁ hρ0)
  have hG : MemLp (fun x ↦ (c₀ • J₀ x) *ᵥ shellResponseGrad (fun y ↦ (c₁ • J₁ y) *ᵥ e) x +
      (c₁ • J₁ x) *ᵥ shellResponseGrad (fun y ↦ (c₀ • J₀ y) *ᵥ e) x) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_memLp_mulVec (h₀.const_smul c₀) (sodir_memLp_grad _)).add
      (sopath_memLp_mulVec (h₁.const_smul c₁) (sodir_memLp_grad _))
  have hae : (fun x ↦ (c₀ • J₀ x) *ᵥ shellResponseGrad (fun y ↦ (c₁ • J₁ y) *ᵥ e) x +
      (c₁ • J₁ x) *ᵥ shellResponseGrad (fun y ↦ (c₀ • J₀ y) *ᵥ e) x) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun x ↦ (c₀ * c₁) • (J₀ x *ᵥ shellResponseGrad
        (fun y ↦ J₁ y *ᵥ e) x + J₁ x *ᵥ shellResponseGrad (fun y ↦ J₀ y *ᵥ e) x) := by
    filter_upwards [s1, s0] with x a b
    rw [a, b, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
    module
  rw [sopath_srg_congr hG (hF.const_smul (c₀ * c₁)) hae]
  exact sodir_smul _ hF

/-- **The pathwise bound** (`sections/10-second.tex:40-52`, (e.second.pathwise)). For every realization
`ω` with the lower tail event, `E` bounding `ℰ_{1/64}(D; A_{b₀b₁}, 1)` for the four sign fields
`A_{b₀b₁} = σ̄_m⁻¹ a_m^{b₀b₁}(3^m ·)`, and `Θ` bounding `t_iJ_ie`, `∇·(t_iJ_i)` and their Lipschitz
constants on `D`, the functional of `secondVariation_rate` has `(H^{1/4})^*` norm at most
`C Θ² E(1+E)⁵`, `C = C(d)`. -/
theorem sopath_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ), k₀ < k₁ →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ e : Vec d, e ⬝ᵥ e = 1 →
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let t : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((m : ℝ) - k)) / sigmaBar M m
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad (fun x ↦ J k ω x *ᵥ e)
        let A : (ℤ → ShellField d) → Vec d → Vec d := fun ω ↦
          shellResponseGrad (fun x ↦ J k₀ ω x *ᵥ V k₁ ω x + J k₁ ω x *ᵥ V k₀ ω x)
        ∀ E Θ : ℝ, 0 ≤ Θ →
        (∀ b₀ b₁ : Bool, homogErrorS (1 / 64) 1 0 0
          (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ b₀ b₁ ω) 1 ≤ E) →
        sopathBdd (fun x ↦ t k₀ • J k₀ ω x) e Θ → sopathBdd (fun x ↦ t k₁ • J k₁ ω x) e Θ →
        MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
            (cube (0 : Vec d) 0).indicator
              (fun y ↦ secondVariation M.nu_pos m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y)
              (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) ≤
          ENNReal.ofReal (C * (Θ ^ 2 * (E * (1 + E) ^ 5))) := by
  obtain ⟨C, hC, H⟩ := sopath_mixed d hd
  refine ⟨C, hC, fun M γ m k₀ k₁ hk ω hω e he ↦ ?_⟩
  intro J t V A E Θ hΘ hE hB0 hB1
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hν := M.nu_pos
  have hν' : 0 < M.nu / sigmaBar M m := div_pos hν hσ
  have hT : ∀ (k : ℕ) x, t k • J k ω x = (sigmaBar M m)⁻¹ • ω (m - k) ((3 : ℝ) ^ m • x) :=
    fun k x ↦ sopath_shell_eq m k ω x
  have hflip := sopath_coeff_flip M.nu (sigmaBar M m) hω m hk
  have hJ0 : ContDiff ℝ 2 (J k₀ ω) := sodir_unitShell_contDiff γ m k₀ ω
  have hJ1 : ContDiff ℝ 2 (J k₁ ω) := sodir_unitShell_contDiff γ m k₁ ω
  obtain ⟨z00, hB00, hz00⟩ := sopath_fields hν hσ m k₀ k₁ false false ω e
  obtain ⟨z01, hB01, hz01⟩ := sopath_fields hν hσ m k₀ k₁ false true ω e
  obtain ⟨z10, hB10, hz10⟩ := sopath_fields hν hσ m k₀ k₁ true false ω e
  obtain ⟨z11, hB11, hz11⟩ := sopath_fields hν hσ m k₀ k₁ true true ω e
  have hmix := H (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ false false ω)
    (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ false true ω)
    (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ true false ω)
    (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ true true ω) (fun x ↦ t k₀ • J k₀ ω x)
    (fun x ↦ t k₁ • J k₁ ω x) (sopath_isUniformlyElliptic hν hσ m k₀ k₁ _ _ ω)
    (sopath_isUniformlyElliptic hν hσ m k₀ k₁ _ _ ω) (sopath_isUniformlyElliptic hν hσ m k₀ k₁ _ _ ω)
    (sopath_isUniformlyElliptic hν hσ m k₀ k₁ _ _ ω) (M.nu / sigmaBar M m) hν'
    (sopath_symmPart M.nu (sigmaBar M m) m k₀ k₁ _ _ ω) (sopath_symmPart M.nu (sigmaBar M m) m k₀ k₁ _ _ ω)
    (sopath_symmPart M.nu (sigmaBar M m) m k₀ k₁ _ _ ω) (sopath_symmPart M.nu (sigmaBar M m) m k₀ k₁ _ _ ω)
    E Θ (hE _ _) (hE _ _) (hE _ _) (hE _ _) hΘ
    (fun x ↦ by rw [hflip, hflip, hT]; simp; module)
    (fun x ↦ by rw [hflip, hflip, hT]; simp; module)
    (fun x ↦ by rw [hflip, hflip, hT]; simp; module)
    (fun x ↦ by rw [hflip, hflip, hT]; simp; module)
    (hJ0.const_smul _) (hJ1.const_smul _)
    (fun x ↦ by rw [Matrix.transpose_smul, sodir_unitShell_skew, smul_neg])
    (fun x ↦ by rw [Matrix.transpose_smul, sodir_unitShell_skew, smul_neg]) e he hB0 hB1
    z00 z01 z10 z11 hz00 hz01 hz10 hz11
  have hcongr := sopath_functional_congr (e := e) (f := fun y ↦
      secondVariation M.nu_pos m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y) (g := fun y ↦
      (1 / 4 : ℝ) • ((z00.grad y - z01.grad y) - (z10.grad y - z11.grad y)) -
        shellResponseGrad (fun x ↦ (t k₀ • J k₀ ω x) *ᵥ shellResponseGrad
          (fun y ↦ (t k₁ • J k₁ ω y) *ᵥ e) x + (t k₁ • J k₁ ω x) *ᵥ shellResponseGrad
          (fun y ↦ (t k₀ • J k₀ ω y) *ᵥ e) x) y) (by
    filter_upwards [hB00, hB01, hB10, hB11, sopath_gstar hJ0 hJ1 (t k₀) (t k₁) e] with y a b c d' g
    have hA : A ω y = shellResponseGrad (fun x ↦ J k₀ ω x *ᵥ shellResponseGrad
        (fun y ↦ J k₁ ω y *ᵥ e) x + J k₁ ω x *ᵥ shellResponseGrad (fun y ↦ J k₀ ω y *ᵥ e) x) y := rfl
    rw [g, hA]
    simp only [secondVariation, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      sopath_matVecMul_eq] at a b c d' ⊢
    rw [a, b, c, d']
    module)
  change sobolevNegNorm (1 / 4) (sopathFunctional _ e) ≤ _
  rw [hcongr]
  exact hmix

end IntermittentField
