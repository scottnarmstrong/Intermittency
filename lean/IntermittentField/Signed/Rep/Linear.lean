module

public import IntermittentField.Signed.Rep.Sub
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# Linearity of the two functionals

`sections/01-statements.tex:186`, `sections/07-inviscid.tex:172`. `inviscidSolution 0 ξ ω` is continuous and equals
`ℓ_ξ` off `□_0` for every `ω` (the chosen limit if it exists, `ℓ_ξ` otherwise), so `w_ξ = u⁰_0[ξ] − ℓ_ξ` is continuous
with compact support and `Φ ↦ signedGradientPairing ω Φ` is linear on matrix test functions; so is
`Φ ↦ ⟨Φ, 𝟙_D J^ν_0⟩` for `ν > 0`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- `u⁰_m[ξ]` is continuous and equals `ℓ_ξ` off `□_m`, for every `ω`. -/
theorem sgrep_inviscidSolution_spec [NeZero d] (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Continuous (inviscidSolution m ξ ω) ∧ ∀ x, x ∉ cube 0 m → inviscidSolution m ξ ω x = vecDot ξ x := by
  unfold inviscidSolution
  split_ifs with h
  · have := (Classical.choose_spec h).1
    exact ⟨this.1, this.2.1⟩
  · exact ⟨by unfold vecDot; fun_prop, fun _ _ ↦ rfl⟩

/-- `w_ξ = u⁰_0[ξ] − ℓ_ξ`, as a function on `ℝ^d`, is continuous with compact support. -/
theorem sgrep_hasCompactSupport [NeZero d] (ξ : Vec d) (ω : ℤ → ShellField d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x)) ∧
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
      inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x)) := by
  obtain ⟨hc, hz⟩ := sgrep_inviscidSolution_spec 0 ξ ω
  have hD := cube_isDomain (d := d) 0 0
  refine ⟨(hc.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous).sub
    (by unfold vecDot; fun_prop), ?_⟩
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  refine HasCompactSupport.intro (e.isCompact_preimage.2 hD.2.1.isCompact_closure) fun x hx ↦ ?_
  rw [hz (WithLp.ofLp x) (fun h ↦ hx (subset_closure h)), sub_self]

/-- The derivative term `∫ w_{e_k} ∂_i a` of `signedGradientPairing`. -/
private noncomputable def sgrepT [NeZero d] (ω : ℤ → ShellField d) (k i : Fin d) (a : TF d) : ℝ :=
  ∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
    vecDot (Pi.single k 1) (WithLp.ofLp x)) * fderiv ℝ (fun y ↦ a y) x (EuclideanSpace.single i 1)

private theorem sgrepT_add [NeZero d] (ω : ℤ → ShellField d) (k i : Fin d) (a b : TF d) :
    sgrepT ω k i (a + b) = sgrepT ω k i a + sgrepT ω k i b := by
  obtain ⟨hc, hK⟩ := sgrep_hasCompactSupport (d := d) (Pi.single k 1) ω
  have hint : ∀ c : TF d, Integrable (fun x ↦ (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      vecDot (Pi.single k 1) (WithLp.ofLp x)) * fderiv ℝ (fun y ↦ c y) x
        (EuclideanSpace.single i 1)) := fun c ↦
    (hc.mul ((c.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hK.mul_right
  unfold sgrepT
  rw [← integral_add (hint a) (hint b)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have : (fun y ↦ (a + b) y) = (fun y ↦ a y) + fun y ↦ b y := rfl
  dsimp only
  rw [this, fderiv_add (f := fun y ↦ a y) (g := fun y ↦ b y)
    (a.contDiff.differentiable (by simp) x) (b.contDiff.differentiable (by simp) x)]
  simp [mul_add]

private theorem sgrepT_smul [NeZero d] (ω : ℤ → ShellField d) (k i : Fin d) (c : ℝ) (a : TF d) :
    sgrepT ω k i (c • a) = c * sgrepT ω k i a := by
  unfold sgrepT
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have : (fun y : EuclideanSpace ℝ (Fin d) ↦ (c • a) y) = c • fun y ↦ a y := rfl
  dsimp only
  rw [this, fderiv_const_smul (f := fun y ↦ a y) (a.contDiff.differentiable (by simp) x) c]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private theorem sgrep_integrableOn_preimage (a : TF d) (S : Set (Vec d)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ a x) (WithLp.ofLp ⁻¹' S) :=
  (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport).integrableOn

/-- `Φ ↦ ⟨𝟙_D J⁰₀, Φ⟩` is linear on matrix test functions (for every `ω`). -/
theorem sgrep_isLinearMap [NeZero d] (ω : ℤ → ShellField d) :
    IsLinearMap ℝ (fun Φ : Fin d → Fin d → TF d ↦
      signedGradientPairing ω (MatrixChaos.testMatrix Φ)) := by
  have e : ∀ Φ : Fin d → Fin d → TF d, signedGradientPairing ω (MatrixChaos.testMatrix Φ) =
      (∑ i, ∑ k, -sgrepT ω k i (Φ i k)) +
        ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, (Φ k k) x := fun Φ ↦ rfl
  refine ⟨fun Φ Φ' ↦ ?_, fun c Φ ↦ ?_⟩
  · have h2 : ∀ (a b : TF d) (x : EuclideanSpace ℝ (Fin d)), (a + b) x = a x + b x := fun _ _ _ ↦ rfl
    have hS : ∀ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, ((Φ k k) x + (Φ' k k) x) =
        (∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, (Φ k k) x) +
          ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, (Φ' k k) x := fun k ↦
      integral_add (sgrep_integrableOn_preimage _ _) (sgrep_integrableOn_preimage _ _)
    simp only [e, Pi.add_apply, h2, sgrepT_add, neg_add, Finset.sum_add_distrib, hS]
    ring
  · have h2 : ∀ (a : TF d) (x : EuclideanSpace ℝ (Fin d)), (c • a) x = c * a x := fun _ _ ↦ rfl
    have hS : ∀ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, (c • Φ k k) x =
        c * ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, (Φ k k) x := fun k ↦ by
      simp only [h2]; rw [integral_const_mul]
    simp only [e, Pi.smul_apply, sgrepT_smul, hS, smul_eq_mul, mul_add, Finset.mul_sum, mul_neg]

/-- `Φ ↦ ⟨Φ, 𝟙_D J^ν_0⟩` is linear on matrix test functions, for `ν > 0`. -/
theorem sgrep_isLinearMap_visc [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) :
    IsLinearMap ℝ (fun Φ : Fin d → Fin d → TF d ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x))) := by
  choose u w hw using fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  have hI : ∀ (a : TF d) (i k : Fin d), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      a x * ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) :=
    fun a i k ↦ sgrep_integrable_gradMatrix hν ω k i (hw k).2.2.1 (hw k).2.2.2.2 a.continuous
  have hI' : ∀ (Φ : Fin d → Fin d → TF d), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i, ∑ k, Φ i k x * ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) :=
    fun Φ ↦ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hI (Φ i k) i k
  have e : ∀ Φ : Fin d → Fin d → TF d, MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) =
      ∫ x : EuclideanSpace ℝ (Fin d), ∑ i, ∑ k, Φ i k x *
        ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k := fun Φ ↦ by
    simp only [MatrixChaos.funPairing, MatrixChaos.frob_eq_sum_entries]; rfl
  refine ⟨fun Φ Φ' ↦ ?_, fun c Φ ↦ ?_⟩
  · have h2 : ∀ (a b : TF d) (x : EuclideanSpace ℝ (Fin d)), (a + b) x = a x + b x := fun _ _ _ ↦ rfl
    simp only [e, Pi.add_apply, h2, add_mul, Finset.sum_add_distrib]
    exact integral_add (hI' Φ) (hI' Φ')
  · have h2 : ∀ (a : TF d) (x : EuclideanSpace ℝ (Fin d)), (c • a) x = c * a x := fun _ _ ↦ rfl
    simp only [e, Pi.smul_apply, h2, mul_assoc, ← Finset.mul_sum, smul_eq_mul]
    exact integral_const_mul _ _

end IntermittentField
