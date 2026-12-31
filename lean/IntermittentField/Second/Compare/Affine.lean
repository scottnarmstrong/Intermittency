module

public import IntermittentField.Second.Compare.Post
public import AnomalousScaling.Prelim.Compare.Comparison
import IntermittentField.Second.Compare.Norm
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.FirstOrder.OneShellA.Affine

/-!
# Lemma 13.1: the affine datum

`sections/10-second.tex:36-37`, (e.second.affine): for the solution `u` of `-∇·A∇u = 0` in `D` with
`u - ℓ_ξ ∈ H¹₀(D)`, `‖u - ℓ_ξ‖_{H^{3/4}(D)} ≤ C ℰ(1 + ℰ)`, and hence the same with `H^{1/4}(D)`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix

variable {d : ℕ}

/-- Two `H¹(U)` functions which agree a.e. on an open set have a.e. equal gradients. -/
private theorem socomp_grad_ae {U : Set (Vec d)} (hU : IsOpen U) (p q : H1Function U)
    (h : p.toFun =ᵐ[volume.restrict U] q.toFun) : p.grad =ᵐ[volume.restrict U] q.grad := by
  have hi : ∀ i, (fun x ↦ p.grad x i) =ᵐ[volume.restrict U] fun x ↦ q.grad x i := fun i ↦ by
    refine HasWeakPartialDerivOn.ae_eq hU
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((p.gradMemL2 i).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((q.gradMemL2 i).locallyIntegrable (by norm_num))) (fun φ h1 h2 h3 ↦ ?_) (q.hasWeakGradient i)
    rw [← p.hasWeakGradient i φ h1 h2 h3]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  filter_upwards [ae_all_iff.2 hi] with x hx
  exact funext hx

/-- **Lemma 13.1, (e.second.affine).** There is `C = C(d)` such that, for `A` uniformly elliptic on `D`
with symmetric part `ν̄ I`, every `E ≥ ℰ_{1/64}(D; A, 1)`, every unit vector `ξ` and every solution `u`
of `-∇·A∇u = 0` in `D` with `u - ℓ_ξ ∈ H¹₀(D)`, `ℓ_ξ(x) = ξ·x`: `‖u - ℓ_ξ‖_{H^{3/4}(D)}`, measured through
`(u - ℓ_ξ) e` for a unit vector `e`, is at most `C E (1 + E)`. -/
theorem socomp_affine_threeQuarter (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CoeffField d, IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 a 1 ≤ E →
      ∀ ξ : Vec d, ξ ⬝ᵥ ξ = 1 →
      ∀ u : H1Function (cube (0 : Vec d) 0),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) u 0 →
        (∃ z : H10Function (cube (0 : Vec d) 0), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u.toFun x - vecDot ξ x) →
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (3 / 4) (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≠ ⊤ ∧
        fracFullNorm (3 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≤
          C * (E * (1 + E)) := by
  obtain ⟨C₀, hC₀, HC⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  obtain ⟨K, hK, HP⟩ := socomp_post_threeQuarter d
  have hV : rotCube (1 : Mat d) 0 0 = cube (0 : Vec d) 0 := compare_rotCube_one 0 0
  have HC1 := HC 1 (one_mem _) 0 0
  rw [hV] at HC1
  refine ⟨K * (2 * C₀), by positivity,
    fun a ha ν hν has E hE ξ hξ u hu hbc e he => ?_⟩
  obtain ⟨z, hz⟩ := hbc
  have HEn := compare_energy_affine_le (d := d) (R := (1 : Mat d)) (hR := one_mem _) (x := 0)
    (l := 0) (a := a)
  rw [hV] at HEn
  have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 a 1).trans hE
  have hE1 : homogErrorS (1 / 16) 1 0 0 a 1 ≤ E :=
    (homogErrorS_antitone (by norm_num) (by norm_num) 1 0 0 a 1).trans hE
  set ℓ := TwoLevel.twoRemAffine (0 : Vec d) 0 ξ with hℓ
  have hℓfun : ℓ.toFun = fun p ↦ vecDot ξ p := TwoLevel.twoRemAffine_toFun 0 0 ξ
  have hℓgrad : ℓ.grad = fun _ ↦ ξ := TwoLevel.twoRemAffine_grad 0 0 ξ
  have hfs : ∀ s : ℝ, fracSeminorm s (cube (0 : Vec d) 0) (0 : Vec d → Vec d) = 0 := fun s ↦ by
    simp [fracSeminorm, vecNormSq, vecDot]
  have hdiff : ∃ w : H10Function (cube (0 : Vec d) 0), w.toFun
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u.toFun x - ℓ.toFun x :=
    ⟨z, by rw [hℓfun]; exact hz⟩
  set Y := volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecNormSq (u.grad x) with hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₀ * (homogErrorS (1 / 16) 1 0 0 a 1 * (Real.sqrt ν * Real.sqrt Y)) :=
    ⟨_, rfl⟩
  obtain ⟨hL, hdual⟩ := HC1 a ha ν hν has 1 one_pos 0 MemLp.zero (by rw [hfs]; exact ENNReal.zero_ne_top)
    u ℓ hu
    (FirstOrder.osa_affine_solution 0 0 1 ξ ℓ (congrFun hℓgrad)) hdiff B (by rw [hB, hfs]; simp [hY])
  -- the energy bound
  have hX : Real.sqrt ν * Real.sqrt Y ≤ 1 + 2 * E := by
    have h1 := HEn ha one_pos ξ u hu ⟨z, hz⟩ (t := 1 / 64) (by norm_num)
    rw [compare_sqrt_energy hν.le has] at h1
    have hn : Homogenization.Book.Ch02.vecNorm ξ = 1 := by
      have h2 := Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq ξ
      have h3 : vecNormSq ξ = 1 := by rw [← hξ]; simp [vecNormSq, vecDot, dotProduct]
      rw [h3] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    rw [hn, Real.sqrt_one, mul_one] at h1
    exact h1.trans (by nlinarith)
  have hX0 : 0 ≤ Real.sqrt ν * Real.sqrt Y := by positivity
  have hBB : B ≤ 2 * C₀ * (E * (1 + E)) := by
    rw [hB]
    have := mul_le_mul hE1 hX hX0 hE0
    nlinarith
  have hB'0 : 0 ≤ 2 * C₀ * (E * (1 + E)) := by positivity
  have hgr : z.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u.grad x - ξ := by
    have h := socomp_grad_ae (compare_cube_domain (0 : Vec d) 0).1.isOpen z.toH1Function (u - ℓ) (by
      rw [H1Function.sub_toFun, hℓfun]; exact hz)
    rwa [H1Function.sub_grad, hℓgrad] at h
  have hL' : normalizedL2On (cube (0 : Vec d) 0) (fun x ↦ u.toFun x - ℓ.toFun x) ≤ B := by
    simpa using hL
  have hdual' : ∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
      |volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (u.grad x - ξ) (ψ x)| ≤
        B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ := fun ψ h1 h2 ↦ by
    simpa [hℓgrad] using hdual ψ h1 h2
  obtain ⟨H2, -⟩ := HP z _ hB'0 (by
      rw [socomp_norm_toScalarL2]
      refine le_trans (le_of_eq ?_) (hL'.trans hBB)
      unfold normalizedL2On
      rw [Book.Ch03.volumeAverage_eq_of_ae_eq (g := fun x ↦ (u.toFun x - ℓ.toFun x) ^ 2)]
      filter_upwards [hz] with x hx
      rw [hx, hℓfun])
    (fun ψ h1 h2 ↦ by
      refine le_trans (le_of_eq ?_) ((hdual' ψ h1 h2).trans
        (mul_le_mul_of_nonneg_right hBB (fracFullNorm_nonneg _ _ _ _)))
      rw [Book.Ch03.volumeAverage_eq_of_ae_eq (g := fun x ↦ vecDot (u.grad x - ξ) (ψ x))]
      filter_upwards [hgr] with x hx
      rw [hx])
  have hfe : (fun x ↦ z.toH1Function.toFun x • e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ (u.toFun x - vecDot ξ x) • e := by
    filter_upwards [hz] with x hx
    rw [hx]
  obtain ⟨H3, H4⟩ := H2 e he
  rw [sofrac_seminorm_congr hfe] at H3
  rw [sofrac_fullNorm_congr hfe] at H4
  refine ⟨H3, H4.trans (le_of_eq ?_)⟩
  ring

/-- **Lemma 13.1, (e.second.affine).** There is `C = C(d)` such that, for `A` uniformly elliptic on `D`
with symmetric part `ν̄ I`, every `E ≥ ℰ_{1/64}(D; A, 1)`, every unit vector `ξ` and every solution `u`
of `-∇·A∇u = 0` in `D` with `u - ℓ_ξ ∈ H¹₀(D)`, `ℓ_ξ(x) = ξ·x`: `‖u - ℓ_ξ‖_{H^{1/4}(D)}`, measured through
`(u - ℓ_ξ) e` for a unit vector `e`, is at most `C E (1 + E)`. (The `H^{3/4}` norm of the paper is
weakened to `H^{1/4}`, the only one used afterwards; the printed bound is `socomp_affine_threeQuarter`.) -/
theorem socomp_affine (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CoeffField d, IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 a 1 ≤ E →
      ∀ ξ : Vec d, ξ ⬝ᵥ ξ = 1 →
      ∀ u : H1Function (cube (0 : Vec d) 0),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) u 0 →
        (∃ z : H10Function (cube (0 : Vec d) 0), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ u.toFun x - vecDot ξ x) →
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≠ ⊤ ∧
        fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ (u.toFun x - vecDot ξ x) • e) ≤
          C * (E * (1 + E)) := by
  obtain ⟨C, hC, H⟩ := socomp_affine_threeQuarter d hd
  obtain ⟨K, hK, HK⟩ := sofrac_fullNorm_mono (d := d) (s := 1 / 4) (s' := 3 / 4) (by norm_num)
    (by norm_num)
  refine ⟨K * C, by positivity, fun a ha ν hν has E hE ξ hξ u hu hbc e he => ?_⟩
  obtain ⟨h1, h2⟩ := H a ha ν hν has E hE ξ hξ u hu hbc e he
  obtain ⟨h3, h4⟩ := HK _ h1
  exact ⟨h3, h4.trans (by linarith [mul_le_mul_of_nonneg_left h2 hK.le])⟩

end IntermittentField
