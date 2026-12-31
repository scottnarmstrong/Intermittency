module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Gauge.Weak

/-!
# The viscous resolvents of a translated sample

`sections/14-forced.tex:120-130` (the cubes `x_U + □_{m'}` of Lemma 13.5 are moved to the origin).
The stream of the translated sample `T_z j = j(· + z)` is `k̂(· + z)` minus a constant antisymmetric
matrix, which the equation does not see. So the resolvent of the load `f(· + z)` for `T_z j` is
`θ^ν(· + z)`, with the gradient `∇θ^ν(· + z)`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
  {ν : {v : ℝ // 0 < v}} {lam : ℝ}
  {f f' : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
  {u u' : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- A constant antisymmetric matrix does not contribute to the weak form on the whole space. -/
private theorem integral_flux_sub_skew {A : Vec d → Mat d} {c : Mat d} (hc : matTranspose c = -c)
    (w : H1Function (Set.univ : Set (Vec d))) (ψ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    (∫ x, vecDot (matVecMul (A x - c) (w.grad x)) fun i ↦ fderiv ℝ ψ x (basisVec i)) =
      ∫ x, vecDot (matVecMul (A x) (w.grad x)) fun i ↦ fderiv ℝ ψ x (basisVec i) := by
  let φ := H10Function.ofContDiff isOpen_univ ψ.contDiff ψ.hasCompactSupport (Set.subset_univ _)
  have h0 : ∫ x, vecDot (matVecMul c (w.grad x)) (fun i ↦ fderiv ℝ ψ x (basisVec i)) = 0 := by
    have h := Gauge.integral_constantSkew_eq_zero hc w φ
    simp_rw [vecDot_comm (φ.toH1Function.grad _), Measure.restrict_univ] at h
    exact h
  have hi : Integrable fun x ↦ vecDot (matVecMul c (w.grad x))
    (fun i ↦ fderiv ℝ ψ x (basisVec i)) := by
    have hw : MemVectorL2 Set.univ fun x ↦ matVecMul c (w.grad x) :=
      MemLp.of_eval fun i ↦ memLp_finsetSum _ fun k _ ↦ (w.gradMemL2 k).const_mul (c i k)
    have h := integrableOn_vecDot_of_memVectorL2 hw (MemLp.of_eval φ.toH1Function.gradMemL2)
    rwa [integrableOn_univ] at h
  have he (x : Vec d) : vecDot (matVecMul (A x - c) (w.grad x))
    (fun i ↦ fderiv ℝ ψ x (basisVec i)) =
      vecDot (matVecMul (A x) (w.grad x)) (fun i ↦ fderiv ℝ ψ x (basisVec i)) -
        vecDot (matVecMul c (w.grad x)) (fun i ↦ fderiv ℝ ψ x (basisVec i)) := by
    rw [sub_matVecMul]
    exact sub_dotProduct _ _ _
  simp only [he]
  by_cases hA : Integrable fun x ↦ vecDot (matVecMul (A x) (w.grad x)) fun i ↦
    fderiv ℝ ψ x (basisVec i)
  · rw [integral_sub hA hi, h0, sub_zero]
  · rw [integral_undef hA, integral_undef fun h ↦
      hA ((h.add hi).congr (.of_forall fun x ↦ sub_add_cancel _ _))]

/-- **The equation of a translated sample.** If `u` solves the equation for the sample `j` and the
load `f`, then `u(· + z)` solves it for the sample `j(· + z)` and the load `f(· + z)`. -/
theorem viscousResolvent_translate (z : Vec d) (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hf : ∀ᵐ x, f' x = f (x + z)) (h1 : ∀ᵐ x, u'.1 x = u.1 (x + z))
    (h2 : ∀ᵐ x, u'.2 x = u.2 (x + z)) :
    isWholeSpaceWeakResolvent hγ (Gauge.translateOmegaReg z j) ν lam f' u' := by
  have hs {φ : Vec d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ φ (x - z) :=
    h.comp (contDiff_id.sub contDiff_const)
  have hsc {φ : Vec d → ℝ} (h : HasCompactSupport φ) : HasCompactSupport fun x ↦ φ (x - z) :=
    h.comp_homeomorph (Homeomorph.subRight z)
  have hD (φ : Vec d → ℝ) (x : Vec d) : fderiv ℝ (fun x ↦ φ (x - z)) (x + z) = fderiv ℝ φ x := by
    rw [fderiv_comp_sub, add_sub_cancel_right]
  refine ⟨fun i φ hφ hφc _ ↦ ?_, fun φ ↦ ?_⟩
  · have h := hu.1 i _ (hs hφ) (hsc hφc) (Set.subset_univ _)
    simp only [Measure.restrict_univ] at h ⊢
    rw [← integral_add_right_eq_self _ z, ← integral_add_right_eq_self (fun x ↦
      WithLp.ofLp (u.2 x) i * _) z] at h
    simp only [hD, add_sub_cancel_right] at h
    refine (integral_congr_ae (h1.mono fun x hx ↦ ?_)).trans (h.trans (congrArg _ (integral_congr_ae
      (h2.mono fun x hx ↦ ?_))))
    · exact congrArg (· * _) hx
    · exact congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ WithLp.ofLp y i * φ x) hx.symm
  · let ψ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
      ⟨fun x ↦ φ (x - z), hs φ.contDiff, hsc φ.hasCompactSupport, Set.subset_univ _⟩
    have hψ (x : Vec d) : ψ x = φ (x - z) := rfl
    have hψD (x : Vec d) : fderiv ℝ ψ (x + z) = fderiv ℝ φ x := hD φ x
    obtain ⟨w, -, hw⟩ := exists_h1Function_viscousResolvent hu
    obtain ⟨hc, hA⟩ := Gauge.anchoredStream_translate_omegaReg hγ j z
    set c : Mat d := ∑' n : ℕ, (j.1 ((n : ℤ) + 1) z - j.1 ((n : ℤ) + 1) 0)
    have h := hu.2 ψ
    have hk := integral_flux_sub_skew (A := fun x ↦ ν.1 • (1 : Mat d) + anchoredStream hγ j x) hc w
      ψ
    simp only [hw] at hk
    rw [← hk, ← integral_add_right_eq_self _ z, ← integral_add_right_eq_self (fun x ↦ vecDot _ _) z,
      ← integral_add_right_eq_self (fun x ↦ f x * _) z] at h
    simp only [hψ, hψD, add_sub_cancel_right] at h
    refine (congrArg₂ (fun s t ↦ lam * s + t) (integral_congr_ae (h1.mono fun x hx ↦ ?_))
      (integral_congr_ae (h2.mono fun x hx ↦ ?_))).trans
        (h.trans (integral_congr_ae (hf.mono fun x hx ↦ ?_)))
    · exact congrArg (· * φ x) hx
    · simp only [hx, hA, ← add_sub_assoc]
    · exact congrArg (· * φ x) hx.symm

/-- Translation by `z` preserves Lebesgue measure on `ℝ^d`, in the carrier of the resolvents. -/
private theorem measurePreserving_add_right_univ (z : Vec d) :
    MeasurePreserving (· + z) (volume.restrict (Set.univ : Set (Vec d)))
      (volume.restrict Set.univ) := by
  simpa only [Measure.restrict_univ] using measurePreserving_add_right (volume : Measure (Vec d)) z

/-- The translates of a load and of its resolvent exist in `L²`, with the same norm of the load. -/
theorem exists_viscousResolvent_translate (z : Vec d)
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    ∃ f' u', (∀ᵐ x, f' x = f (x + z)) ∧ ‖f'‖ = ‖f‖ ∧ (∀ᵐ x, u'.1 x = u.1 (x + z)) ∧
      (∀ᵐ x, u'.2 x = u.2 (x + z)) ∧ isWholeSpaceWeakResolvent hγ (Gauge.translateOmegaReg z j) ν
        lam f' u' := by
  have hz := measurePreserving_add_right_univ z
  have hL (g : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
      ∀ᵐ x, Lp.compMeasurePreserving _ hz g x = g (x + z) := by
    have h := Lp.coeFn_compMeasurePreserving g hz
    simp only [Measure.restrict_univ] at h
    exact h
  have h2 := Lp.coeFn_compMeasurePreserving u.2 (measurePreserving_add_right volume z)
  exact ⟨Lp.compMeasurePreserving _ hz f, (Lp.compMeasurePreserving _ hz u.1,
    Lp.compMeasurePreserving _ _ u.2), hL f,
    Lp.norm_compMeasurePreserving f hz, hL u.1, h2, viscousResolvent_translate z hu (hL f)
      (hL u.1) h2⟩

/-- **Moving the cube.** The resolvent `θ^ν` of the sample `j(· + z)` and the load `f(· + z)` is the
translate of the resolvent of `j` and `f`, and its gradient is the translate of the gradient. -/
theorem viscousResolvent_translate_ae (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) (hlam : 0 < lam) (z : Vec d) (hf : ∀ᵐ x, f' x = f (x + z))
    (hz : ShellField.translateSequence z j.1 ∈ OmegaReg d γ)
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hu' : isWholeSpaceWeakResolvent hγ ⟨_, hz⟩ ν lam f' u') :
    (∀ᵐ x, u'.1 x = u.1 (x + z)) ∧ ∀ᵐ x, u'.2 x = u.2 (x + z) := by
  obtain ⟨g, v, hg, -, h1, h2, hv⟩ := exists_viscousResolvent_translate z hu
  have hgf : g = f' := by
    have h : ⇑g =ᵐ[volume] ⇑f' := by filter_upwards [hg, hf] with x hx hx' using hx.trans hx'.symm
    exact Lp.ext (by simpa only [Measure.restrict_univ] using h)
  subst hgf
  rw [(existsUnique_viscousResolvent hd hγ ⟨_, hz⟩ ν hlam g).unique hu' hv]
  exact ⟨h1, h2⟩

end ScalarMultifractal.Forced
