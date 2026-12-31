module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.flipShells
public import IntermittentField.Frozen.Defs.shellResponseC1
public import IntermittentField.Frozen.Defs.shellResponseGrad
import IntermittentField.Second.Law.Basic
import IntermittentField.Second.Law.Moments
import IntermittentField.Second.Meas.Basic
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Dirichlet.Linear
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Pathwise.Skew
import AnomalousScaling.Root.Defs.Measurability

/-! # The marks `L_k` and the first-order field `A₀₁`

`sections/10-second.tex:142`. The marks `L_k = ∂_w v_{k,e}(x_*)`, `k = k₀, k₁`: the product
`L_{k₀} L_{k₁}` has a second moment bounded in terms of the law `μ₀` of `j₀` only
(`scgrad_marks_moment`), and the marks change sign with their shell (`scgrad_mark_flip`). The
pairing of `F = J_{k₀} V_{k₁} + J_{k₁} V_{k₀}` with a continuous field is measurable in the shells
(`scgrad_measurable_mixed`).
-/

public section

open MeasureTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The mark is a measurable function of the shells. -/
theorem scgrad_measurable_mark [NeZero d] (γ : ℝ) (m : ℤ) (k : ℕ) (e : Vec d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (w : Vec d) :
    Measurable fun ω : ℤ → ShellField d ↦
      fderiv ℝ (shellResponseC1 fun y ↦ unitShell γ m k ω ((3 : ℝ) ^ k • y) *ᵥ e) x w := by
  simp only [← srlawShell_apply]
  exact (srmeas_point k e hx w).comp (measurable_srlawShell γ m k)

/-- The second moment of the product of two marks is bounded in terms of `μ₀` only. -/
theorem scgrad_marks_moment [NeZero d] (μ₀ : Measure (ShellField d)) (M₁ : ABKModel d)
    {γ₁ cstar : ℝ} (hM₁ : IsShellModel M₁ γ₁ cstar)
    (hlaw₁ : M₁.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (k₀ k₁ : ℕ) (a b : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (M : ABKModel d) (γ cstar' : ℝ), IsShellModel M γ cstar' →
      M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
      ∫⁻ ω, ‖fderiv ℝ (shellResponseC1 fun y ↦
            unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ Pi.single a 1) x (Pi.single b 1) *
          fderiv ℝ (shellResponseC1 fun y ↦
            unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ Pi.single a 1) x (Pi.single b 1)‖ₑ ^ (2 : ℝ)
        ∂M.P.toMeasure ≤ C := by
  set Λ : ℕ → ShellField d → ℝ := fun k G ↦
    fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) x (Pi.single b 1)
    with hΛ
  have hΛm : ∀ k, Measurable (Λ k) := fun k ↦ srmeas_point k _ hx _
  set I : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ G, ‖Λ k G‖ₑ ^ (4 : ℝ) ∂μ₀ with hI
  have hIt : ∀ k, I k ≠ ⊤ := fun k ↦
    (srlaw_mark_moment μ₀ M₁ hM₁ hlaw₁ k 4 (by norm_num) a b hx).ne
  refine ⟨I k₀ ^ (1 / 2 : ℝ) * I k₁ ^ (1 / 2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hIt _))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hIt _)), fun M γ cstar' hM hlaw m ↦ ?_⟩
  simp only [← srlawShell_apply]
  change ∫⁻ ω, ‖Λ k₀ (srlawShell γ m k₀ ω) * Λ k₁ (srlawShell γ m k₁ ω)‖ₑ ^ (2 : ℝ)
    ∂M.P.toMeasure ≤ _
  have hm : ∀ k, Measurable fun ω : ℤ → ShellField d ↦ ‖Λ k (srlawShell γ m k ω)‖ₑ ^ (2 : ℝ) :=
    fun k ↦ (((hΛm k).comp (measurable_srlawShell γ m k)).enorm).pow_const _
  have hval : ∀ k, ∫⁻ ω, (‖Λ k (srlawShell γ m k ω)‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂M.P.toMeasure =
      I k := fun k ↦ by
    simp only [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
    simp only [hI]
    rw [← srlaw_map M hM μ₀ hlaw m k,
      lintegral_map ((hΛm k).enorm.pow_const _) (measurable_srlawShell γ m k)]
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq M.P.toMeasure Real.HolderConjugate.two_two
    (hm k₀).aemeasurable (hm k₁).aemeasurable).trans_eq ?_
  rw [hval, hval]

/-- Flipping the shells `k₀ < k₁` multiplies the unit shell `k_i` by its sign. -/
private theorem scgrad_unitShell_flip (γ : ℝ) (m : ℤ) {k₀ k₁ : ℕ} (hk : k₀ ≠ k₁)
    (b₀ b₁ : Bool) (ω : ℤ → ShellField d) (x : Vec d) :
    unitShell γ m k₀ (flipShells m k₀ k₁ b₀ b₁ ω) x =
        (if b₀ then (-1 : ℝ) else 1) • unitShell γ m k₀ ω x ∧
      unitShell γ m k₁ (flipShells m k₀ k₁ b₀ b₁ ω) x =
        (if b₁ then (-1 : ℝ) else 1) • unitShell γ m k₁ ω x := by
  have hne : (m - (k₀ : ℤ)) ≠ m - k₁ := by omega
  constructor
  · simp only [unitShell, flipShells, Function.update_of_ne hne, Function.update_self]
    cases b₀ <;> simp
  · simp only [unitShell, flipShells, Function.update_self]
    cases b₁ <;> simp

/-- The potential is odd in the datum, so is its derivative. -/
private theorem scgrad_deriv_sign [NeZero d] {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) (e : Vec d)
    (b : Bool) (x w : Vec d) :
    fderiv ℝ (shellResponseC1 fun y ↦ ((if b then (-1 : ℝ) else 1) • J y) *ᵥ e) x w =
      (if b then (-1 : ℝ) else 1) * fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x w := by
  cases b
  · simp
  · have h : (shellResponseC1 fun y ↦ ((-1 : ℝ) • J y) *ᵥ e) =
        -shellResponseC1 fun y ↦ J y *ᵥ e := by
      have h2 := srone_lin hJ hJ e e (-2)
      have h3 : (fun y ↦ J y *ᵥ e + (-2 : ℝ) • (J y *ᵥ e)) = fun y ↦ ((-1 : ℝ) • J y) *ᵥ e := by
        funext y
        rw [smul_mulVec]
        module
      rw [h3] at h2
      rw [h2]
      module
    simp only [ite_true]
    rw [h, fderiv_neg]
    simp

/-- The marks of the flipped shells: `L_{k_i}` is multiplied by `s_i`. -/
theorem scgrad_mark_flip [NeZero d] (γ : ℝ) (m : ℤ) {k₀ k₁ : ℕ} (hk : k₀ ≠ k₁) (b₀ b₁ : Bool)
    (ω : ℤ → ShellField d) (e x w : Vec d) :
    fderiv ℝ (shellResponseC1 fun y ↦
        unitShell γ m k₀ (flipShells m k₀ k₁ b₀ b₁ ω) ((3 : ℝ) ^ k₀ • y) *ᵥ e) x w =
        (if b₀ then (-1 : ℝ) else 1) * fderiv ℝ (shellResponseC1 fun y ↦
          unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ e) x w ∧
      fderiv ℝ (shellResponseC1 fun y ↦
        unitShell γ m k₁ (flipShells m k₀ k₁ b₀ b₁ ω) ((3 : ℝ) ^ k₁ • y) *ᵥ e) x w =
        (if b₁ then (-1 : ℝ) else 1) * fderiv ℝ (shellResponseC1 fun y ↦
          unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ e) x w := by
  constructor
  · rw [← scgrad_deriv_sign (sodir_unitShell_contDiff γ m k₀ ω) e b₀ x w]
    simp only [(scgrad_unitShell_flip γ m hk b₀ b₁ ω _).1]
  · rw [← scgrad_deriv_sign (sodir_unitShell_contDiff γ m k₁ ω) e b₁ x w]
    simp only [(scgrad_unitShell_flip γ m hk b₀ b₁ ω _).2]

/-- `F = J_{k₀} V_{k₁} + J_{k₁} V_{k₀}` is in `L²(D)`. -/
theorem scgrad_memLp_mixed [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : ℤ → ShellField d)
    (e : Vec d) :
    MemLp (fun x ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • x) *ᵥ
          shellResponseGrad (fun y ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ e) x +
        unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • x) *ᵥ
          shellResponseGrad (fun y ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ e) x) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
  (sopath_memLp_mulVec (sodir_unitShell_contDiff γ m k₀ ω) (sodir_memLp_grad _)).add
    (sopath_memLp_mulVec (sodir_unitShell_contDiff γ m k₁ ω) (sodir_memLp_grad _))

/-- The pairing of `F = J_{k₀} V_{k₁} + J_{k₁} V_{k₀}` with a continuous field is measurable in
the shells. -/
theorem scgrad_measurable_mixed [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (e : Vec d)
    {φ : Vec d → Vec d} (hφ : Continuous φ) :
    Measurable fun ω : ℤ → ShellField d ↦ ∫ x in cube (0 : Vec d) 0,
      (unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • x) *ᵥ
          shellResponseGrad (fun y ↦ unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • y) *ᵥ e) x +
        unitShell γ m k₁ ω ((3 : ℝ) ^ k₁ • x) *ᵥ
          shellResponseGrad (fun y ↦ unitShell γ m k₀ ω ((3 : ℝ) ^ k₀ • y) *ᵥ e) x) ⬝ᵥ φ x := by
  -- jointly measurable representatives of `J_k` and of `V_k`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → Fin d → Fin d → (ℤ → ShellField d) × Vec d → ℝ,
      J = fun k i j q ↦ srlawShell γ m k q.1 ((3 : ℝ) ^ k • q.2) i j := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → (ℤ → ShellField d) × Vec d → Vec d, V = fun k q l ↦
      fderiv ℝ (shellResponseC1 fun y ↦ srlawShell γ m k q.1 ((3 : ℝ) ^ k • y) *ᵥ e) q.2
        (Pi.single l 1) := ⟨_, rfl⟩
  have hJm : ∀ k i j, Measurable (J k i j) := fun k i j ↦ by
    have h : Measurable fun q : Vec d × ShellField d ↦ (q.2 : Vec d → Mat d) q.1 i j :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (x : Vec d) (G : ShellField d) ↦ (G : Vec d → Mat d) x i j)
        (fun G ↦ (continuous_apply j).comp ((continuous_apply i).comp G.contDiff_two.continuous))
        fun x ↦ ShellField.measurable_eval_entry x i j
    rw [hJ]
    exact h.comp ((measurable_snd.const_smul ((3 : ℝ) ^ k)).prodMk
      ((measurable_srlawShell γ m k).comp measurable_fst))
  have hVm : ∀ k, Measurable (V k) := fun k ↦ by
    obtain ⟨g, hg, hgm⟩ : ∃ g : ShellField d × Vec d → (Vec d →L[ℝ] ℝ),
        (∀ G x, g (G, x) =
          fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x) ∧ Measurable g :=
      ⟨_, fun _ _ ↦ rfl, srmeas_joint_response k e⟩
    have h : V k = fun q l ↦ g (srlawShell γ m k q.1, q.2) (Pi.single l 1) := by
      rw [hV]
      funext q l
      rw [hg]
    have hp : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ (srlawShell γ m k q.1, q.2) :=
      ((measurable_srlawShell γ m k).comp measurable_fst).prodMk measurable_snd
    rw [h]
    exact Measurable.of_eval fun l ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1 : Vec d)).measurable.comp (hgm.comp hp)
  obtain ⟨F, hF⟩ : ∃ F : (ℤ → ShellField d) × Vec d → ℝ, F = fun q ↦
      ∑ i, ((∑ j, J k₀ i j q * V k₁ q j) + ∑ j, J k₁ i j q * V k₀ q j) * φ q.2 i := ⟨_, rfl⟩
  have hS : ∀ (k k' : ℕ) (i : Fin d), Measurable fun q ↦ ∑ j, J k i j q * V k' q j :=
    fun k k' i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hJm k i j).mul ((measurable_pi_apply j).comp (hVm k'))
  have hψ : ∀ i : Fin d, Measurable fun q : (ℤ → ShellField d) × Vec d ↦ φ q.2 i := fun i ↦
    (measurable_pi_apply i).comp (hφ.measurable.comp measurable_snd)
  have hFm : Measurable F := by
    rw [hF]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((hS k₀ k₁ i).add (hS k₁ k₀ i)).mul (hψ i)
  have h : Measurable fun ω : ℤ → ShellField d ↦
      ∫ x in cube (0 : Vec d) 0, F (ω, x) :=
    (hFm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cube (0 : Vec d) 0))).measurable
  refine Eq.subst (motive := Measurable) (funext fun ω ↦ integral_congr_ae ?_) h
  have hgrad : ∀ k, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      V k (ω, x) = shellResponseGrad (fun y ↦ unitShell γ m k ω ((3 : ℝ) ^ k • y) *ᵥ e) x :=
    fun k ↦ by
      have h1 := srone_grad_ae (sodir_unitShell_contDiff γ m k ω) e
      simp only [← srlawShell_apply] at h1 ⊢
      rw [hV]
      exact h1
  filter_upwards [hgrad k₀, hgrad k₁] with x h₀ h₁
  rw [← h₀, ← h₁]
  simp only [hF, hJ, srlawShell_apply]
  rfl

end

end IntermittentField
