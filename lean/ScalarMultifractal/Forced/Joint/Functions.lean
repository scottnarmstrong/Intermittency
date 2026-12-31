module

public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import ScalarMultifractal.Forced.Resolvent.Basic

/-!
# The viscous scalar as a function

`sections/14-forced.tex:9`. The library states the equation `λ u - ∇·(ν Id + k̂)∇u = f` on `ℝ^d` for
classes `(u, ∇u)` in `L²` (`isWholeSpaceWeakResolvent`). Here the same equation is written out for
functions `u : ℝ^d → ℝ` and `g : ℝ^d → ℝ^d`: `u` and the components of `g` are in `L²(ℝ^d)`, `g` is
the weak gradient of `u`, and `λ ∫ u φ + ∫ ∇φ · (ν g + k̂ g) = ∫ f φ` for every `φ ∈ C_c^∞(ℝ^d)`.
The two forms are equivalent, so `u` and `g` exist and are unique almost everywhere. The stream acts
on `g`, not on `∇φ`: `(k̂ g)_i = ∑_k k̂_{ik} g_k`. The dissipation `ν ∑_i g_i²` is that of the
class, whose gradient has the Euclidean norm.
-/

public section

open MeasureTheory Homogenization TopologicalSpace
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
  {ν : {v : ℝ // 0 < v}} {lam : ℝ}
  {f u : Vec d → ℝ} {g : Vec d → Vec d}

/-- The equation of a class, tested with functions which represent it. -/
private theorem weakResolvent_iff_tests_of_ae (hf : MemLp f 2 volume)
    {U : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) × Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume : Measure (Vec d))}
    (hu : U.1 =ᵐ[volume] u) (hg : (fun x ↦ WithLp.ofLp (U.2 x)) =ᵐ[volume] g) :
    isWholeSpaceWeakResolvent hγ j ν lam (MemLp.toLp f (hf.restrict _)) U ↔
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∀ i, ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g x i * φ x) ∧
        lam * (∫ x, u x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
          (ν.1 • g x + matVecMul (anchoredStream hγ j x) (g x)) = ∫ x, f x * φ x := by
  have hf' : (MemLp.toLp f (hf.restrict Set.univ) : Vec d → ℝ) =ᵐ[volume] f := by
    simpa only [Measure.restrict_univ] using (MemLp.coeFn_toLp (hf.restrict Set.univ))
  have e1 (φ : Vec d → ℝ) (i : Fin d) :
      ∫ x, U.1 x * fderiv ℝ φ x (basisVec i) = ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) :=
    integral_congr_ae (hu.mono fun x hx ↦ by simp only [hx, basisVec])
  have e2 (φ : Vec d → ℝ) (i : Fin d) : ∫ x, WithLp.ofLp (U.2 x) i * φ x = ∫ x, g x i * φ x :=
    integral_congr_ae (hg.mono fun x hx ↦ congrArg (fun y : Vec d ↦ y i * φ x) hx)
  have e3 (φ : Vec d → ℝ) : lam * (∫ x, U.1 x * φ x) + (∫ x, vecDot
        (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (U.2 x))) fun i ↦
          fderiv ℝ φ x (basisVec i)) =
      lam * (∫ x, u x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
          (ν.1 • g x + matVecMul (anchoredStream hγ j x) (g x)) := by
    congr 1
    · exact congrArg _ (integral_congr_ae (hu.mono fun x hx ↦ congrArg (· * φ x) hx))
    · refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
      have h1 : matVecMul (1 : Mat d) (g x) = g x := Matrix.one_mulVec (g x)
      dsimp only at hx ⊢
      rw [hx, vecDot_comm, add_matVecMul, smul_matVecMul, h1]
      rfl
  have e4 (φ : Vec d → ℝ) : ∫ x, (MemLp.toLp f (hf.restrict Set.univ) : Vec d → ℝ) x * φ x =
    ∫ x, f x * φ x :=
    integral_congr_ae (hf'.mono fun x hx ↦ congrArg (· * φ x) hx)
  refine ⟨fun h φ hφ hφc ↦ ⟨fun i ↦ ?_, ?_⟩, fun h ↦ ⟨fun i φ hφ hφc _ ↦ ?_, fun φ ↦ ?_⟩⟩
  · have := h.1 i φ hφ hφc (Set.subset_univ _)
    rwa [setIntegral_univ, setIntegral_univ, e1, e2] at this
  · rw [← e3, ← e4]
    exact h.2 ⟨φ, hφ, hφc, Set.subset_univ _⟩
  · rw [setIntegral_univ, setIntegral_univ, e1, e2]
    exact (h φ hφ hφc).1 i
  · rw [e3, e4]
    exact (h φ φ.contDiff φ.hasCompactSupport).2

/-- **The viscous scalar as a function** (`sections/14-forced.tex:9`). Functions `u`, `g` satisfy
the written-out equation `λ u - ∇·(ν Id + k̂) g = f`, `g = ∇u`, if and only if they represent a
viscous resolvent of the library. -/
theorem viscousResolvent_functions_iff (hf : MemLp f 2 volume) :
    (MemLp u 2 volume ∧ (∀ i, MemLp (fun x ↦ g x i) 2 volume) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∀ i, ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g x i * φ x) ∧
        lam * (∫ x, u x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
          (ν.1 • g x + matVecMul (anchoredStream hγ j x) (g x)) = ∫ x, f x * φ x) ↔
    ∃ U, isWholeSpaceWeakResolvent hγ j ν lam (MemLp.toLp f (hf.restrict _)) U ∧
      U.1 =ᵐ[volume] u ∧ (fun x ↦ WithLp.ofLp (U.2 x)) =ᵐ[volume] g := by
  constructor
  · rintro ⟨hu, hg, h⟩
    have hG : MemLp (fun x ↦ (WithLp.toLp 2 (g x) : EuclideanSpace ℝ (Fin d))) 2 volume :=
      .of_eval_piLp hg
    have h1 : (MemLp.toLp u (hu.restrict Set.univ) : Vec d → ℝ) =ᵐ[volume] u := by
      simpa only [Measure.restrict_univ] using (MemLp.coeFn_toLp (hu.restrict Set.univ))
    have h2 : (fun x ↦ WithLp.ofLp (hG.toLp _ x)) =ᵐ[volume] g :=
      hG.coeFn_toLp.mono fun x hx ↦ congrArg WithLp.ofLp hx
    exact ⟨(MemLp.toLp u (hu.restrict _), hG.toLp _), (weakResolvent_iff_tests_of_ae hf h1 h2).2 h,
      h1, h2⟩
  · rintro ⟨U, h, h1, h2⟩
    refine ⟨MemLp.ae_eq h1 ?_, fun i ↦ ((Lp.memLp U.2).eval_piLp i).ae_eq
      (h2.mono fun x hx ↦ congrFun hx i), (weakResolvent_iff_tests_of_ae hf h1 h2).1 h⟩
    simpa only [Measure.restrict_univ] using Lp.memLp U.1

/-- The dissipation of functions which represent a class is that of the class. -/
theorem integral_dissipation_eq_of_ae (ν : ℝ) (χ : Vec d → ℝ)
    {G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hg : (fun x ↦ WithLp.ofLp (G x)) =ᵐ[volume] g) :
    ∫ x, χ x * (ν * ∑ i, g x i ^ 2) = ∫ x, χ x * (ν * ‖G x‖ ^ 2) :=
  integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [EuclideanSpace.real_norm_sq_eq, ← hx])

end ScalarMultifractal.Forced
