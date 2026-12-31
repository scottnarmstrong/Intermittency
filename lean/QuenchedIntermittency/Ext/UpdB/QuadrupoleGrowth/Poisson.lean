module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Readout
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Campanato

/-!
# Solutions of the constant-coefficient Dirichlet problem

Uniqueness, linear dependence on the vector `ξ`, and the energy bound for the Dirichlet problems
`-σ Δψ = ∇·(G ξ)` in `□_r` of Step D6.1 of *Quenched intermittency*
(`sections/13-bshells.tex:262–267`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ}

/-- `ψ ∈ H¹₀(U)` solves `-σ Δψ = ∇·g`. -/
@[expose] def IsPoisson (σ : ℝ) {U : Set (Vec d)} (ψ : H10Function U) (g : Vec d → Vec d) : Prop :=
  IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U ψ.toH1Function g

theorem IsPoisson.add {σ : ℝ} {U : Set (Vec d)} {ψ φ : H10Function U} {f g : Vec d → Vec d}
    (h1 : IsPoisson σ ψ f) (h2 : IsPoisson σ φ g) (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    IsPoisson σ (ψ + φ) (f + g) :=
  laplacian_add hf hg h1 h2

theorem IsPoisson.smul {σ : ℝ} {U : Set (Vec d)} {ψ : H10Function U} {f : Vec d → Vec d}
    (h : IsPoisson σ ψ f) (c : ℝ) : IsPoisson σ (c • ψ) (c • f) := by
  intro φ
  have h1 := h φ
  rw [laplacian_pairing] at h1 ⊢
  change σ * ∫ x in U, vecDot (c • ψ.toH1Function.grad x) (φ.toH1Function.grad x) =
    -∫ x in U, vecDot (c • f x) (φ.toH1Function.grad x)
  simp only [vecDot_smul_left, integral_const_mul]
  linear_combination c * h1

variable [NeZero d]

/-- The energy and Poincaré inequalities. -/
theorem exists_value_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ G : ℝ), 0 < σ → 0 ≤ G → ∀ (r : ℤ)
      (ψ : H10Function (cube (0 : Vec d) r)) (g : Vec d → Vec d), IsPoisson σ ψ g →
      MemVectorL2 (cube (0 : Vec d) r) g → (∀ x ∈ cube (0 : Vec d) r, vecNorm (g x) ≤ G) →
      (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r) ψ.toH1Function.toFun ≤ C * (σ⁻¹ * G) := by
  exact ⟨schauderDirichletPoincareConst d * d,
    mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _),
    fun σ G hσ hG r ψ g h hg hb ↦ ShellQuadrupole.dirichlet_value_le hσ hG hg hb ψ h⟩

theorem IsPoisson.unique {σ : ℝ} (hσ : 0 < σ) {r : ℤ} {ψ φ : H10Function (cube (0 : Vec d) r)}
    {g : Vec d → Vec d} (h1 : IsPoisson σ ψ g) (h2 : IsPoisson σ φ g)
    (hg : MemVectorL2 (cube (0 : Vec d) r) g) :
    ψ.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) r)] φ.toH1Function.toFun := by
  have hU := isBox_cube (0 : Vec d) r
  have h := h1.add (h2.smul (-1)) hg (hg.const_smul (-1))
  have h0 : g + (-1 : ℝ) • g = 0 := by module
  rw [h0] at h
  obtain ⟨C, -, hC⟩ := exists_value_bound d
  have hb := hC σ 0 hσ le_rfl r _ _ h MemLp.zero (fun x _ ↦ by
    have : vecNorm ((0 : ℝ) • (0 : Vec d)) = 0 := by rw [chain_vecNorm_smul, abs_zero, zero_mul]
    rw [zero_smul] at this
    exact this.le)
  rw [mul_zero, mul_zero] at hb
  set z := (ψ + (-1 : ℝ) • φ).toH1Function with hz
  have hn : normalizedL2On (cube (0 : Vec d) r) z.toFun = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb (by positivity)) (normalizedL2On_nonneg _ _)
  have hint : ∫ x in cube (0 : Vec d) r, z.toFun x ^ 2 = 0 := by
    have hpos : 0 ≤ ∫ x in cube (0 : Vec d) r, z.toFun x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    rw [normalizedL2On, volumeAverage, Real.sqrt_eq_zero
      (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hpos), mul_eq_zero] at hn
    exact hn.resolve_left (inv_ne_zero hU.volume_toReal_pos.ne')
  rw [integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) z.memL2.integrable_sq] at hint
  filter_upwards [hint] with x hx
  have h3 : ψ.toH1Function.toFun x + -1 * φ.toH1Function.toFun x = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 hx
  linarith only [h3]

theorem exists_isPoisson {σ : ℝ} (hσ : 0 < σ) {r : ℤ} {g : Vec d → Vec d}
    (hg : MemVectorL2 (cube (0 : Vec d) r) g) :
    ∃ ψ : H10Function (cube (0 : Vec d) r), IsPoisson σ ψ g :=
  compare_exists_dirichlet (compare_cube_domain (0 : Vec d) r).1 (compare_cube_domain (0 : Vec d) r).2.1
    (const_isUniformlyElliptic hσ _) hg

omit [NeZero d] in
private theorem osc_smul (t : ℝ) (l : ℤ) (U : Set (Vec d)) (f : Vec d → ℝ) :
    cubeOscillation U l (fun x ↦ t * f x) = |t| * cubeOscillation U l f := by
  have hn (g : Vec d → ℝ) : 0 ≤ cubeOscillation U l g :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have h := twoLevel_cubeOscillation_smul t U l f
  rwa [← ENNReal.ofReal_mul (abs_nonneg t), ENNReal.ofReal_eq_ofReal_iff (hn _)
    (mul_nonneg (abs_nonneg t) (hn _))] at h

omit [NeZero d] in
theorem memVectorL2_field {G : Vec d → Mat d} (hG : ∀ i j, Continuous fun x ↦ G x i j) (r : ℤ)
    (ξ : Vec d) : MemVectorL2 (cube (0 : Vec d) r) fun x ↦ matVecMul (G x) ξ := by
  have hU := isBox_cube (0 : Vec d) r
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hf : Continuous fun x ↦ matVecMul (G x) ξ := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (hG i j).mul continuous_const
  obtain ⟨K, hK⟩ := hU.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable K
    (ae_restrict_of_forall_mem hU.measurableSet fun y hy ↦ hK y (subset_closure hy))

/-- If the solutions for the coordinate vectors have oscillation at most `B` at the scales in `T`,
there is a solution for `ξ` with oscillation at most `d B |ξ|` at these scales. -/
theorem exists_linear_response {σ B : ℝ} (hσ : 0 < σ) {r : ℤ} {T : Set ℤ}
    (hT : ∀ l ∈ T, l ≤ r) {G : Vec d → Mat d} (hG : ∀ i j, Continuous fun x ↦ G x i j)
    (hosc : ∀ (a : Fin d) (ψ : H10Function (cube (0 : Vec d) r)),
      IsPoisson σ ψ (fun x ↦ matVecMul (G x) (basisVec a)) →
      ∀ l ∈ T, cubeOscillation (cube 0 l) l ψ.toH1Function.toFun ≤ B) (ξ : Vec d) :
    ∃ ψ : H10Function (cube (0 : Vec d) r), IsPoisson σ ψ (fun x ↦ matVecMul (G x) ξ) ∧
      ∀ l ∈ T, cubeOscillation (cube 0 l) l ψ.toH1Function.toFun ≤ d * B * vecNorm ξ := by
  have key (s : Finset (Fin d)) : ∃ ψ : H10Function (cube (0 : Vec d) r),
      IsPoisson σ ψ (fun x ↦ matVecMul (G x) (∑ a ∈ s, ξ a • basisVec a)) ∧
      ∀ l ∈ T, cubeOscillation (cube 0 l) l ψ.toH1Function.toFun ≤ s.card * B * vecNorm ξ := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ψ, hψ⟩ := exists_isPoisson hσ (memVectorL2_field hG r (basisVec 0))
      refine ⟨(0 : ℝ) • ψ, ?_, fun l hl ↦ ?_⟩
      · convert hψ.smul 0 using 1
        funext x
        rw [Finset.sum_empty, zero_smul]
        exact Matrix.mulVec_zero _
      · refine (osc_smul 0 l _ _).le.trans ?_
        simp
    | insert a s ha ih =>
      obtain ⟨ψ, hψ, hb⟩ := ih
      obtain ⟨φ, hφ⟩ := exists_isPoisson hσ (memVectorL2_field hG r (basisVec a))
      refine ⟨ψ + ξ a • φ, ?_, fun l hl ↦ ?_⟩
      · convert hψ.add (hφ.smul (ξ a)) (memVectorL2_field hG r _)
          ((memVectorL2_field hG r _).const_smul _) using 1
        funext x
        rw [Finset.sum_insert ha, add_comm]
        exact (Matrix.mulVec_add _ _ _).trans (congrArg _ (Matrix.mulVec_smul _ _ _))
      · have hmono : volume.restrict (cube (0 : Vec d) l) ≤ volume.restrict (cube 0 r) :=
          Measure.restrict_mono (compare_cube_mono 0 (hT l hl)) le_rfl
        have h1 := osa_cubeOscillation_sub_le 0 l (ψ.toH1Function.memL2.mono_measure hmono)
          ((φ.toH1Function.memL2.mono_measure hmono).const_mul (-ξ a))
        rw [osc_smul, abs_neg] at h1
        have h2 : (ψ + ξ a • φ).toH1Function.toFun =
            fun y ↦ ψ.toH1Function.toFun y - -ξ a * φ.toH1Function.toFun y := by
          funext y
          change ψ.toH1Function.toFun y + ξ a * φ.toH1Function.toFun y = _
          ring
        have h3 : |ξ a| * cubeOscillation (cube 0 l) l φ.toH1Function.toFun ≤ vecNorm ξ * B :=
          mul_le_mul (compare_abs_le_vecNorm ξ a) (hosc a φ hφ l hl)
            (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)) (vecNorm_nonneg ξ)
        rw [h2, Finset.card_insert_of_notMem ha]
        push_cast
        linarith only [h1, h3, hb l hl]
  obtain ⟨ψ, hψ, hb⟩ := key Finset.univ
  have hξ : ∑ a, ξ a • basisVec a = ξ := by
    funext i
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  rw [hξ] at hψ
  rw [Finset.card_univ, Fintype.card_fin] at hb
  exact ⟨ψ, hψ, hb⟩

end QuenchedIntermittency.QuadrupoleGrowth
