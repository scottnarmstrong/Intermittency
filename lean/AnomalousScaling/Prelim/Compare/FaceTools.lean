module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Tools for the cubes meeting a face

For `l.pre.compare`(b): on a cube `x + □_l` inside `y + □_n` with `n - l ≤ 5`, off the triadic
grid, the error `ℰ_{1/16}` is controlled by `ℰ_{s/8}(y + □_n)` uniformly in `s ∈ (0, 1/4]`, and
an `a`-harmonic function is close to the harmonic function with the same boundary values.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- `ℰ_{1/16}(x+□_l) ≤ C(d) ℰ_{s/8}(y+□_n)` if `x + □_l ⊆ y + □_n`, `n - l ≤ 5`, `s ≤ 1/4`. -/
theorem exists_compare_error_sub (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (l n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a → ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      l ≤ n → n - l ≤ 5 → cube x l ⊆ cube y n →
        homogErrorS (1 / 16) 1 x l a σ ≤ C * homogErrorS (s / 8) 1 y n a σ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨Real.sqrt (77 * d) * 3, mul_pos (Real.sqrt_pos.2 (by positivity)) three_pos,
    fun x y l n a ha σ hσ s hs hs4 hln h5 hsub ↦ ?_⟩
  have hxy : y + (x - y) = x := add_sub_cancel y x
  have h := compare_homogErrorS_offGrid (w := x - y) ha hσ (t := 1 / 16) (u := s / 8)
    (by linarith) (by linarith) (by norm_num) hln (by rwa [hxy])
  rw [hxy] at h
  have hE : 0 ≤ homogErrorS (s / 8) 1 y n a σ := homogErrorS_nonneg (by linarith) ..
  have hc : offGridStabilityConst d (1 / 16) (s / 8) ≤ 77 * d := by
    have h1 : (1 / 32 : ℝ) ≤ 1 / 16 - s / 8 := by linarith
    have h2 : (15 / 16 : ℝ) ≤ 1 - 2 * (s / 8) := by linarith
    unfold offGridStabilityConst
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have h3 : (1 / 32 : ℝ) * (15 / 16) ≤ (1 / 16 - s / 8) * (1 - 2 * (s / 8)) :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 77 * d by positivity), hd]
  have h3 : (3 : ℝ) ^ (s / 8 * ((n : ℝ) - l)) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
    have h4 : (n : ℝ) - l ≤ 5 := by exact_mod_cast h5
    have h5' : (0 : ℝ) ≤ (n : ℝ) - l := sub_nonneg.2 (by exact_mod_cast hln)
    nlinarith only [h4, h5', hs, hs4]
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul (Real.sqrt_le_sqrt hc) (mul_le_mul_of_nonneg_right h3 hE)
    (mul_nonneg (Real.rpow_nonneg three_pos.le _) hE) (Real.sqrt_nonneg _)

/-- The harmonic function with the boundary values of `u`. -/
theorem compare_exists_harmonic [NeZero d] {x : Vec d} {l : ℤ} {σ : ℝ} (hσ : 0 < σ)
    (u : H1Function (cube x l)) :
    ∃ h : H1Function (cube x l),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x l) h 0 ∧
      ∃ w : H10Function (cube x l), (∀ y, h.toFun y = u.toFun y + w.toH1Function.toFun y) ∧
        ∀ y, h.grad y = u.grad y + w.toH1Function.grad y := by
  have hdom : IsOpenBoundedConvexDomain (cube x l) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) x l
  have hne : (cube x l).Nonempty := by
    rw [← compare_rotCube_one]
    exact (rotCube_isDomain (one_mem _) x l).2.2
  have hell : IsUniformlyElliptic (cube x l) fun _ ↦ σ • (1 : Mat d) := by
    have : IsFiniteMeasure (volume.restrict (cube x l)) := by
      refine isFiniteMeasure_restrict.2 ?_
      rw [← compare_rotCube_one]
      exact (rotCube_isDomain (one_mem _) x l).2.1.measure_lt_top.ne
    refine ⟨fun i j ↦ memLp_const _, σ, hσ, .of_forall fun y ζ ↦ le_of_eq ?_⟩
    rw [show matVecMul (σ • (1 : Mat d)) ζ = σ • ζ from matVecMul_scalarMatrix σ ζ]
    exact (dotProduct_smul σ ζ ζ).symm
  have hσu : MemVectorL2 (cube x l) fun y ↦ σ • u.grad y := u.grad_memVectorL2.const_smul σ
  obtain ⟨z, hz⟩ := compare_exists_dirichlet hdom hne hell hσu
  refine ⟨u + z.toH1Function, fun φ ↦ ?_, z, fun y ↦ rfl, fun y ↦ rfl⟩
  have h := hz φ
  have hmat : ∀ v : Vec d, matVecMul (σ • (1 : Mat d)) v = σ • v := matVecMul_scalarMatrix σ
  have hzint : IntegrableOn (fun y ↦ vecDot (σ • z.toH1Function.grad y) (φ.toH1Function.grad y))
      (cube x l) := integrableOn_vecDot_of_memVectorL2
    (z.toH1Function.grad_memVectorL2.const_smul σ) φ.toH1Function.grad_memVectorL2
  have huint : IntegrableOn (fun y ↦ vecDot (σ • u.grad y) (φ.toH1Function.grad y))
      (cube x l) := integrableOn_vecDot_of_memVectorL2 hσu φ.toH1Function.grad_memVectorL2
  have hsum : ∀ y, vecDot (matVecMul (σ • (1 : Mat d)) ((u + z.toH1Function).grad y))
        (φ.toH1Function.grad y) =
      vecDot (σ • u.grad y) (φ.toH1Function.grad y) +
        vecDot (σ • z.toH1Function.grad y) (φ.toH1Function.grad y) := fun y ↦ by
    rw [hmat, H1Function.add_grad, smul_add]
    exact add_dotProduct _ _ _
  have hzero : ∫ y in cube x l, vecDot ((0 : Vec d → Vec d) y) (φ.toH1Function.grad y) = 0 :=
    integral_eq_zero_of_ae (.of_forall fun y ↦ by simp [vecDot])
  simp only [hmat] at h
  rw [hzero, neg_zero]
  simp only [hsum]
  rw [integral_add huint hzint, h, add_neg_cancel]

/-- Harmonic replacement on a cube off the grid:
`3^{-l}‖u - h‖_{L̲²(x+□_l)} ≤ C ℰ_{s/8}(y+□_n) σ^{-1/2} √ν ‖∇u‖_{L̲²(x+□_l)}`. -/
theorem exists_compare_harmonic_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (l n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (cube y n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      l ≤ n → n - l ≤ 5 → cube x l ⊆ cube y n →
      ∀ u h : H1Function (cube x l), IsDivFormWeakSolutionOn a (cube x l) u 0 →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x l) h 0 →
        (∃ w : H10Function (cube x l), w.toH1Function.toFun
          =ᵐ[volume.restrict (cube x l)] fun p ↦ u.toFun p - h.toFun p) →
        (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun p ↦ u.toFun p - h.toFun p) ≤
          C * homogErrorS (s / 8) 1 y n a σ * (Real.sqrt σ)⁻¹ *
            (Real.sqrt ν * Real.sqrt (volumeAverage (cube x l) fun p ↦ vecNormSq (u.grad p))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  obtain ⟨C₂, hC₂, H₂⟩ := exists_compare_error_sub d
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂,
    fun x y l n a ha ν hν has σ hσ s hs hs4 hln h5 hsub u h hu hh hdiff ↦ ?_⟩
  have hx : rotCube (1 : Mat d) x l = cube x l := compare_rotCube_one x l
  have ha' : IsUniformlyElliptic (cube x l) a := compare_isUniformlyElliptic_mono ha hsub
  have has' := ae_restrict_of_ae_restrict_of_subset hsub has
  have h0 : fracSeminorm (1 / 8) (cube x l) (0 : Vec d → Vec d) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have key := H₁ 1 (one_mem _) x l a
  rw [hx] at key
  have h1 := (key ha' ν hν has' σ hσ 0 MemLp.zero (h0 ▸ ENNReal.zero_ne_top) u h hu hh hdiff
    _ rfl).1
  rw [h0, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at h1
  refine h1.trans ?_
  have hE := H₂ x y l n a ha σ hσ s hs hs4 hln h5 hsub
  set X := Real.sqrt ν * Real.sqrt (volumeAverage (cube x l) fun p ↦ vecNormSq (u.grad p))
  have hX : 0 ≤ (Real.sqrt σ)⁻¹ * X :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc C₁ * (homogErrorS (1 / 16) 1 x l a σ * (Real.sqrt σ)⁻¹ * X)
      = C₁ * homogErrorS (1 / 16) 1 x l a σ * ((Real.sqrt σ)⁻¹ * X) := by ring
    _ ≤ C₁ * (C₂ * homogErrorS (s / 8) 1 y n a σ) * ((Real.sqrt σ)⁻¹ * X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC₁.le) hX
    _ = C₁ * C₂ * homogErrorS (s / 8) 1 y n a σ * (Real.sqrt σ)⁻¹ * X := by ring

end AnomalousScaling
