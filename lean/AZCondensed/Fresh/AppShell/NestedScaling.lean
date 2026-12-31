module

public import AZCondensed.Fresh.AppShell.NestedMoments
public import AZCondensed.Fresh.AppShell.PointwiseScaling
import AZCondensed.Fresh.AppShell.NormMoment

/-! Simultaneous scaling of the nested response and its interior boundary margin. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The Euclidean interior distance condition is invariant under triadic dilation. -/
private theorem shell_rescale_frontier_distance (z : Vec d) (m k : ℤ) (x : Vec d)
    (hx : ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) :
    ∀ a ∈ frontier (cube ((3 : ℝ) ^ (-k) • z) (m - k)),
      (3 : ℝ) ^ (m - k) / 4 ≤ vecNorm ((3 : ℝ) ^ (-k) • x - a) := by
  let r := (3 : ℝ) ^ k
  let Q := cube z m
  let U := cube ((3 : ℝ) ^ (-k) • z) (m - k)
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : Q = r • U := shell_cube_rescale z m k
  have hf : r • frontier U = frontier Q :=
    ((Homeomorph.smulOfNeZero r hr.ne' : Vec d ≃ₜ Vec d).image_frontier U).trans (congrArg frontier hQ.symm)
  intro a ha
  have h := hx (r • a) (hf ▸ Set.smul_mem_smul_set (a := r) ha)
  have hb : (3 : ℝ) ^ (-k) = r⁻¹ := zpow_neg _ _
  have he : x - r • a = r • ((3 : ℝ) ^ (-k) • x - a) := by
    rw [smul_sub, hb, smul_inv_smul₀ hr.ne']
  rw [he] at h
  have hnorm (v : Vec d) : vecNorm (r • v) = r * vecNorm v := by
    change ‖WithLp.toLp 2 (r • v)‖ = r * ‖WithLp.toLp 2 v‖
    rw [show (WithLp.toLp 2 (r • v) : EuclideanSpace ℝ (Fin d)) = r • WithLp.toLp 2 v from rfl,
      norm_smul, Real.norm_of_nonneg hr.le]
  rw [hnorm] at h
  have hp : r * (3 : ℝ) ^ (m - k) = (3 : ℝ) ^ m := by
    change (3 : ℝ) ^ k * (3 : ℝ) ^ (m - k) = (3 : ℝ) ^ m
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show k + (m - k) = m by omega]
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_div_assoc, hp]
  exact h

omit [NeZero d] in
private theorem nested_shell_rescale_subset (z : Vec d) (m N k : ℤ)
    (hQ : cube z m ⊆ cube (0 : Vec d) N) :
    cube ((3 : ℝ) ^ (-k) • z) (m - k) ⊆ cube (0 : Vec d) (N - k) := by
  let r := (3 : ℝ) ^ k
  have hr : r ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h := shell_cube_rescale (0 : Vec d) N k
  rw [smul_zero] at h
  intro a ha
  have ha' : r • a ∈ cube z m := (shell_cube_rescale z m k).symm ▸ Set.smul_mem_smul_set ha
  have hb := hQ ha'
  rw [h, Set.mem_smul_set_iff_inv_smul_mem₀ hr, inv_smul_smul₀ hr] at hb
  exact hb

/-- Equation (4.9). The pointwise boundary contribution on nested cubes decays with the ratio
between the smaller cube and the shell scale. -/
theorem eLpNorm_one_shell_tensor_nested_sub_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ x : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N),
    ∀ q : ℝ, 1 ≤ q →
    AEStronglyMeasurable (fun ω ↦ oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
      (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
        (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2)) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_one_shell_tensor_nested_unit_le (d := d)
  refine ⟨C, hC, ?_⟩
  intro γ cstar M hM hR z m k hkm x hx N hQ q hq
  let z' := (3 : ℝ) ^ (-k) • z
  let x' : cube z' (m - k) := ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩
  let U := cube (0 : Vec d) (N - k)
  let hQ' : cube z' (m - k) ⊆ U := nested_shell_rescale_subset z m N k hQ
  let y' : U := ⟨x'.1, hQ' x'.2⟩
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : c = a⁻¹ := by
    dsimp only [c, a]
    rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hsub : Measurable (fun p : Mat d × Mat d ↦ p.1 - p.2) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    have L : Measurable (fun A : Mat d ↦ A i l) := (measurable_pi_apply l).comp (measurable_pi_apply i)
    exact (L.comp measurable_fst).sub (L.comp measurable_snd)
  let R (w : ℤ → ShellField d) := ShellField.rescale c ((3 : ℝ) ^ k) (w k)
  let F (j : ShellField d) := matrixOperatorNorm
    (oneShellTensorAt 0 (N - k) j y' - oneShellTensorAt z' (m - k) j x')
  have hF : Measurable F := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (hsub.comp ((measurable_one_shell_tensor_at _ _ y').prodMk (measurable_one_shell_tensor_at _ _ x')))
  have hRm : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hLaw : IdentDistrib (F ∘ R) (fun w : ℤ → ShellField d ↦ F (w 0))
      M.P.toMeasure M.P.toMeasure :=
    ⟨(hF.comp hRm).aemeasurable, (hF.comp (ShellField.measurable_shellCoordinate 0)).aemeasurable,
      map_normalized_shell_readout_eq M γ cstar hM k hF⟩
  have he₁ (j : ShellField d) : oneShellTensorAt 0 (N - k) (ShellField.rescale c ((3 : ℝ) ^ k) j) y' =
      c • oneShellTensorAt 0 N j ⟨x.1, hQ x.2⟩ := by
    have H (w : Vec d) (t : cube w N) := one_shell_tensor_at_rescale w N k c j t
    have hn (w : Vec d) (hw : w = 0) : ∀ t : cube w N,
        ∀ y : cube (0 : Vec d) (N - k), y.1 = (3 : ℝ) ^ (-k) • t.1 →
        oneShellTensorAt 0 (N - k) (ShellField.rescale c ((3 : ℝ) ^ k) j) y = c • oneShellTensorAt w N j t := by
      intro t y hy
      have hz : (3 : ℝ) ^ (-k) • w = (0 : Vec d) := by rw [hw, smul_zero]
      have hfun (u v : Vec d) (huv : u = v) (p : cube u (N - k)) (p' : cube v (N - k))
          (hp : p.1 = p'.1) : oneShellTensorAt u (N - k) (ShellField.rescale c ((3 : ℝ) ^ k) j) p =
            oneShellTensorAt v (N - k) (ShellField.rescale c ((3 : ℝ) ^ k) j) p' := by
        subst v
        rw [Subtype.ext hp]
      exact (hfun _ _ hz _ y hy.symm).symm.trans (H w t)
    exact hn 0 rfl ⟨x.1, hQ x.2⟩ y' rfl
  have he (w : ℤ → ShellField d) : matrixOperatorNorm
      (oneShellTensorAt 0 N (w k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (w k) x) = a * (F ∘ R) w := by
    have he₂ := one_shell_tensor_at_rescale z m k c (w k) x
    change oneShellTensorAt z' (m - k) (R w) x' = c • oneShellTensorAt z m (w k) x at he₂
    change _ = a * matrixOperatorNorm (oneShellTensorAt 0 (N - k) (R w) y' -
      oneShellTensorAt z' (m - k) (R w) x')
    rw [he₁, he₂, ← smul_sub, shell_matrix_operator_smul, hc, abs_of_nonneg (inv_nonneg.2 ha.le),
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hm : Measurable (fun w : ℤ → ShellField d ↦ oneShellTensorAt 0 N (w k) ⟨x.1, hQ x.2⟩ -
      oneShellTensorAt z m (w k) x) :=
    (hsub.comp ((measurable_one_shell_tensor_at 0 N ⟨x.1, hQ x.2⟩).prodMk
      (measurable_one_shell_tensor_at z m x))).comp (ShellField.measurable_shellCoordinate k)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [show (fun w : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt 0 N (w k) ⟨x.1, hQ x.2⟩ -
    oneShellTensorAt z m (w k) x)) = a • (F ∘ R) from funext he, eLpNorm_const_smul,
    Real.enorm_of_nonneg ha.le, hLaw.eLpNorm_eq]
  have hb := (h γ cstar M hM hR z' (m - k) (sub_nonneg.2 hkm) x'
    (shell_rescale_frontier_distance z m k x.1 hx) (N - k) hQ' q hq).2
  refine (mul_le_mul_right hb (ENNReal.ofReal a)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha.le, Int.cast_sub]
  congr 1
  dsimp only [a]
  ring

end AZCondensed
