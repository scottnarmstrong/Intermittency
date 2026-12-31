module

public import IntermittentField.Second.Dirichlet.Linear
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Model.Solution.Poincare

/-! # `∇𝓡 = −P_D`: orthogonality and the `H¹₀` representative

`sections/10-second.tex:3-9`: `𝓡 g = G_D(∇·g)` and `∇𝓡 g = −P_D g`, i.e. `∇𝓡g ∈ ∇H¹₀(D)` and
`g + ∇𝓡g ⟂ ∇H¹₀(D)`. Consequently `∇𝓡 g` depends only on the pairings of `g` with `∇H¹₀(D)`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling
open scoped RealInnerProductSpace

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d] {F G : Vec d → Vec d}

/-- `𝓡 F = G_D(∇·F) ∈ H¹₀(D)` as a function: the value part of `sodirSol (l2OnUnitCube F)`. -/
abbrev sodirR (F : Vec d → Vec d) : Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (fun _ ↦ (1 : ℝ) • (1 : Mat d))
    (const_isUniformlyElliptic one_pos _) 0 (l2OnUnitCube F)

/-- The value of `𝓡F` is the `L²` part of `sodirSol (l2OnUnitCube F)`. -/
theorem sodirR_eq (F : Vec d → Vec d) (x : Vec d) :
    sodirR F x = ZeroTraceSobolev.toL2 (sodirSol (l2OnUnitCube F)) x := by
  simp only [sodirR, TwoLevel.solutionFun, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add]

/-- `𝓡F` as a function is the `L²` part of `sodirSol (l2OnUnitCube F)`. -/
theorem sodirR_fun (F : Vec d → Vec d) :
    sodirR F = ⇑(ZeroTraceSobolev.toL2 (sodirSol (l2OnUnitCube F))) :=
  funext (sodirR_eq F)

/-- Every element of `H¹₀(D)` (AZ's completion) has an `H10Function` representative, with the same
value and gradient a.e. -/
theorem sodir_exists_h10 (v : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ∃ z : H10Function (cube (0 : Vec d) 0),
      (z.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ⇑(ZeroTraceSobolev.toL2 v)) ∧
      (z.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] sodirGrad v) := by
  obtain ⟨z, h1, h2⟩ := ZeroTraceSobolev.exists_h10Function (compare_cube_domain (0 : Vec d) 0).1 v
  refine ⟨z, ?_, ?_⟩
  · rw [← h1]
    exact (z.toH1Function.coeFn_toScalarL2).symm
  · filter_upwards [z.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with x hx hx'
    rw [sodirGrad, hx', ← h2, hx]
    rfl

omit [NeZero d] in
/-- The gradient of the `H¹₀` element of an `H10Function` is its weak gradient. -/
theorem sodir_grad_ofH10 (z : H10Function (cube (0 : Vec d) 0)) :
    sodirGrad (ZeroTraceSobolev.ofH10Function z) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z.grad := by
  filter_upwards [z.toH1Function.coeFn_gradToHilbertVectorL2,
    coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function z))]
    with x hx hx'
  rw [sodirGrad, hx', ZeroTraceSobolev.gradient_ofH10Function, hx]
  rfl

/-- `𝓡F ∈ H¹₀(D)` with weak gradient `∇𝓡F = shellResponseGrad F`: there is an `H10Function` with
value `𝓡F` and gradient `shellResponseGrad F` a.e. in `D`. -/
theorem sodir_h10 (F : Vec d → Vec d) :
    ∃ u : H10Function (cube (0 : Vec d) 0),
      (u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] sodirR F) ∧
      (u.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad F) := by
  obtain ⟨z, h1, h2⟩ := sodir_exists_h10 (sodirSol (l2OnUnitCube F))
  exact ⟨z, h1.trans (Filter.Eventually.of_forall fun x ↦ (sodirR_eq F x).symm),
    by rwa [sodir_eq_grad]⟩

/-- `∇𝓡F = −P_D F`: `∇𝓡F` pairs with every `∇z`, `z ∈ H¹₀(D)`, as `−F` does (so `F + ∇𝓡F ⟂ ∇H¹₀(D)`,
and `∇𝓡F ∈ ∇H¹₀(D)` by `sodir_h10`). -/
theorem sodir_proj (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (z : H10Function (cube (0 : Vec d) 0)) :
    ∫ x in cube (0 : Vec d) 0, vecDot (shellResponseGrad F x) (z.grad x) =
      -∫ x in cube (0 : Vec d) 0, vecDot (F x) (z.grad x) := by
  have h := (sodir_eq_iff (l2OnUnitCube F) _).1 rfl (ZeroTraceSobolev.ofH10Function z)
  rw [← sodir_eq_grad] at h
  refine (integral_congr_ae ?_).symm.trans (h.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [sodir_grad_ofH10 z] with x hx
    rw [hx]
  · filter_upwards [sodir_grad_ofH10 z, sodir_ae_eq hF] with x hx hx'
    rw [hx, hx']

/-- `∇𝓡F` depends only on the pairings of `F` with `∇H¹₀(D)`: fields with the same pairings (equal
divergence in `H^{-1}(D)`) have the same response. -/
theorem sodir_eq_of_pairing (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : ∀ z : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (F x) (z.grad x) =
        ∫ x in cube (0 : Vec d) 0, vecDot (G x) (z.grad x)) :
    shellResponseGrad F = shellResponseGrad G := by
  rw [sodir_eq_grad, sodir_eq_grad]
  congr 1
  rw [sodir_eq_iff]
  intro v
  obtain ⟨z, -, hz⟩ := sodir_exists_h10 v
  have key := (sodir_eq_iff (l2OnUnitCube F) _).1 rfl v
  rw [key]
  congr 1
  refine (integral_congr_ae ?_).trans ((h z).trans (integral_congr_ae ?_))
  · filter_upwards [hz, sodir_ae_eq hF] with x hx hx'; rw [hx, hx']
  · filter_upwards [hz, sodir_ae_eq hG] with x hx hx'; rw [hx, hx']

/-- `H¹` bound: `‖𝓡F‖²_{L²(D)} + ‖∇𝓡F‖²_{L²(D)} ≤ C ‖F‖²_{L²(D)}`, with `C` depending only on `d`. -/
theorem sodir_h1_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) →
      (∫ x in cube (0 : Vec d) 0, (sodirR F x) ^ 2) +
        ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad F x) ≤
        C * ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) := by
  obtain ⟨P, hP, hPoin⟩ := Model.exists_poincare_zeroTraceSobolev
    (cube_isDomain (0 : Vec d) 0).1 (cube_isDomain (0 : Vec d) 0).2.1
  refine ⟨P ^ 2 + 1, by positivity, fun F hF ↦ ?_⟩
  set w := sodirSol (l2OnUnitCube F)
  have hv : ∫ x in cube (0 : Vec d) 0, (sodirR F x) ^ 2 = ‖ZeroTraceSobolev.toL2 w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [sodirR_eq, w]
    simp [sq]
  have hg : ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad F x) =
      ‖ZeroTraceSobolev.gradient w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sodir_inner, sodir_eq_grad]; rfl
  have hn := sodir_norm_gradient_le (l2OnUnitCube F)
  have hF2 : ‖vectorL2ToHilbertVectorL2 (l2OnUnitCube F)‖ ^ 2 =
      ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) := by
    rw [← real_inner_self_eq_norm_sq, sodir_inner, hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2]
    refine integral_congr_ae ?_
    filter_upwards [sodir_ae_eq hF] with x hx
    simp only [vecNormSq, hx]
  rw [hv, hg, ← hF2]
  have h1 := hPoin w
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg ‖ZeroTraceSobolev.gradient w‖, mul_pow P ‖ZeroTraceSobolev.gradient w‖ 2]

/-- Linearity of `𝓡` (additivity), a.e. in `D`. -/
theorem sodirR_add (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    sodirR (fun x ↦ F x + G x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ sodirR F x + sodirR G x := by
  have h := Lp.coeFn_add (ZeroTraceSobolev.toL2 (sodirSol (l2OnUnitCube F)))
    (ZeroTraceSobolev.toL2 (sodirSol (l2OnUnitCube G)))
  rw [sodirR_fun, sodirR_fun F, sodirR_fun G, sodir_l2_add hF hG, sodirSol_add, map_add]
  exact h

/-- Linearity of `𝓡` (homogeneity), a.e. in `D`. -/
theorem sodirR_smul (c : ℝ) (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    sodirR (fun x ↦ c • F x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ c • sodirR F x := by
  have h := Lp.coeFn_smul c (ZeroTraceSobolev.toL2 (sodirSol (l2OnUnitCube F)))
  rw [sodirR_fun, sodirR_fun F, sodir_l2_smul c hF, sodirSol_smul, map_smul]
  exact h

omit [NeZero d] in
/-- Dot products of `L²(D)` fields are integrable. -/
theorem sodir_integrable_vecDot (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    Integrable (fun x ↦ vecDot (F x) (G x)) (volume.restrict (cube (0 : Vec d) 0)) :=
  integrable_finsetSum _ fun i _ ↦ (memLp_pi_iff.1 hF i).integrable_mul (memLp_pi_iff.1 hG i)


end

end IntermittentField
