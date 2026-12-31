module

public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential
import IntermittentField.Second.Difference.Bounds
import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.H10.Mem
import IntermittentField.Second.H10.Extend
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Pathwise.Skew

/-! Proof of `IntermittentField.coefficient_difference`: (e.F.difference),
`sections/01-statements.tex:437-439` and `10-second.tex:88-89`. With `z₀₁ = 𝓡(J₀V₁e + J₁V₀e)` and
`z_c = ψ₁ · ∇v_{0,e} ∈ H¹₀(D)`, the weak identities of `z₀₁` and `z_c` against `C_c^∞(D)` are
subtracted and then extended to `H¹₀(D)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem coefficient_difference [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : ℤ → ShellField d)
    (e : Vec d) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    let v : ℕ → Vec d → ℝ := fun k ↦ shellResponseC1 fun x ↦ J k x *ᵥ e
    let ψ₁ : Vec d → Vec d := shellPotential (J k₁)
    let b : ℕ → Vec d → Vec d := fun k x a ↦ ∑ l, fderiv ℝ (fun y ↦ J k y l a) x (Pi.single l 1)
    let V : ℕ → Vec d → Vec d := fun k ↦ shellResponseGrad fun x ↦ J k x *ᵥ e
    let A : Vec d → Vec d :=
      shellResponseGrad fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x
    let zc : Vec d → ℝ := compositionPotential (J k₀) (J k₁) e
    let f : Vec d → ℝ := fun x ↦
      2 * ∑ a, ∑ l, fderiv ℝ (fun y ↦ ψ₁ y a) x (Pi.single l 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (v k₀) y (Pi.single a 1)) x (Pi.single l 1) -
        ψ₁ x ⬝ᵥ (fun l ↦ fderiv ℝ (fun y ↦ b k₀ y ⬝ᵥ e) x (Pi.single l 1)) +
        b k₀ x ⬝ᵥ (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))
    MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) ∧
    ∃ z : ZeroTraceSobolev (cube (0 : Vec d) 0),
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x =
          A x - fun l ↦ fderiv ℝ zc x (Pi.single l 1)) ∧
      ∀ u : ZeroTraceSobolev (cube (0 : Vec d) 0),
        ∫ x in cube (0 : Vec d) 0, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x) =
          ∫ x in cube (0 : Vec d) 0, f x * ZeroTraceSobolev.toL2 u x := by
  intro J v ψ₁ b V A zc f
  have hDo := (cube_isDomain (0 : Vec d) 0).1
  have hJ (k : ℕ) : ContDiff ℝ 2 (J k) := sodir_unitShell_contDiff γ m k ω
  have hs (k : ℕ) (x : Vec d) : (J k x).transpose = -J k x := sodir_unitShell_skew γ m k ω x
  have hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    sdiff_memLp_source (hJ k₀) (hJ k₁) e
  have hflux (i j : ℕ) : MemLp (fun x ↦ J i x *ᵥ V j x) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    sopath_memLp_mulVec (hJ i) (sodir_memLp_grad _)
  set F : Vec d → Vec d := fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x with hFdef
  have hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)) := (hflux k₀ k₁).add (hflux k₁ k₀)
  -- `z₀₁ = 𝓡 F` and `z_c`, both in `H¹₀(D)`
  obtain ⟨hzc, hzcL, C, hdist⟩ := sdiff_zc (hJ k₀) (hJ k₁) e
  obtain ⟨Z, -, hZ⟩ := srh10_mem hzc hzcL hdist
  set z : ZeroTraceSobolev (cube (0 : Vec d) 0) := sodirSol (l2OnUnitCube F) - Z with hzdef
  have hgrad : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      sodirGrad z x = A x - fun l ↦ fderiv ℝ zc x (Pi.single l 1) := by
    have hsub : sodirGrad z =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        fun x ↦ sodirGrad (sodirSol (l2OnUnitCube F)) x - sodirGrad Z x := by
      have h : sodirGrad z = ⇑(hilbertVectorL2ToVectorL2
            (ZeroTraceSobolev.gradient (sodirSol (l2OnUnitCube F))) -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient Z)) := by
        rw [← map_sub]
        rfl
      rw [h]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hZ] with x hx hxZ
    rw [hx, hxZ, ← sodir_eq_grad]
  refine ⟨hf, z, hgrad, fun u ↦ srh10_extend z hf (fun φ hφ hφc hφD ↦ ?_) u⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set Dφ : Vec d → Vec d := fun x l ↦ fderiv ℝ φ x (Pi.single l 1) with hDφ
  have hDφL : MemLp Dφ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    memLp_pi_iff.2 fun l ↦ sodir_memLp_of_continuous
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hφL : MemLp φ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    sodir_memLp_of_continuous hφ1.continuous
  -- the weak equation of `z₀₁`
  have hproj : ∫ x in cube (0 : Vec d) 0, vecDot (A x) (Dφ x) =
      -∫ x in cube (0 : Vec d) 0, vecDot (F x) (Dφ x) :=
    sodir_proj hF (H10Function.ofContDiff hDo hφ hφc hφD)
  have h01 : ∫ x in cube (0 : Vec d) 0, vecDot (F x) (Dφ x) =
      (-∫ x in cube (0 : Vec d) 0, φ x * vecDot (b k₀ x)
          (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))) +
        -∫ x in cube (0 : Vec d) 0, φ x * vecDot (b k₁ x)
          (fun a ↦ fderiv ℝ (v k₀) x (Pi.single a 1)) := by
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (sdiff_flux (hJ k₀) (hs k₀) (hJ k₁) e hφ hφc hφD)
      (sdiff_flux (hJ k₁) (hs k₁) (hJ k₀) e hφ hφc hφD))
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (integral_add
      (sodir_integrable_vecDot (hflux k₀ k₁) hDφL) (sodir_integrable_vecDot (hflux k₁ k₀) hDφL))
    simp only [hFdef, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rfl
  have hcomp := sdiff_comp (hJ k₀) (hJ k₁) e hφ hφc hφD
  have hint1 : Integrable (fun x ↦ φ x * vecDot (b k₀ x)
      (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))) (volume.restrict (cube (0 : Vec d) 0)) :=
    hφL.integrable_mul (sdiff_memLp_flux (hJ k₀) (hJ k₁) e)
  have hint2 : Integrable (fun x ↦ φ x * vecDot (b k₁ x)
      (fun a ↦ fderiv ℝ (v k₀) x (Pi.single a 1))) (volume.restrict (cube (0 : Vec d) 0)) :=
    hφL.integrable_mul (sdiff_memLp_flux (hJ k₁) (hJ k₀) e)
  have hintf : Integrable (fun x ↦ f x * φ x) (volume.restrict (cube (0 : Vec d) 0)) :=
    hf.integrable_mul hφL
  -- the equation of `z_c`, whose right side is `b₀·∇v₁ + b₁·∇v₀ - f`
  have hc : ∫ x in cube (0 : Vec d) 0,
        vecDot (fun l ↦ fderiv ℝ zc x (Pi.single l 1)) (Dφ x) =
      (∫ x in cube (0 : Vec d) 0, φ x * vecDot (b k₀ x)
          (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))) +
        (∫ x in cube (0 : Vec d) 0, φ x * vecDot (b k₁ x)
          (fun a ↦ fderiv ℝ (v k₀) x (Pi.single a 1))) -
        ∫ x in cube (0 : Vec d) 0, f x * φ x := by
    have h12 : Integrable (fun x ↦ φ x * vecDot (b k₀ x)
          (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1)) +
        φ x * vecDot (b k₁ x) (fun a ↦ fderiv ℝ (v k₀) x (Pi.single a 1)))
        (volume.restrict (cube (0 : Vec d) 0)) := hint1.add hint2
    rw [← integral_add hint1 hint2, ← integral_sub h12 hintf]
    refine hcomp.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    simp only [f, vecDot, dotProduct, b, v, ψ₁, sopathDiv]
    ring
  have hsplit : ∫ x in cube (0 : Vec d) 0, vecDot (sodirGrad z x) (Dφ x) =
      (∫ x in cube (0 : Vec d) 0, vecDot (A x) (Dφ x)) -
        ∫ x in cube (0 : Vec d) 0, vecDot (fun l ↦ fderiv ℝ zc x (Pi.single l 1)) (Dφ x) := by
    rw [← integral_sub (sodir_integrable_vecDot (sodir_memLp_grad F) hDφL)
      (sodir_integrable_vecDot (memLp_pi_iff.2 hzcL) hDφL)]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    rw [hx]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rfl
  rw [hsplit, hproj, h01, hc]
  ring

end

end IntermittentField.Provider
