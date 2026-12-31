module

public import AnomalousScaling.Ext.Statements.SmoothDualPairing
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Ext.Statements.PoissonGradient
import AnomalousScaling.Ext.Statements.ScaleSynthesis
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpDuality
import Homogenization.Sobolev.Fractional.ExactOverlapEuclideanLpComparison

/-!
# Functionals built from the scales

For `k < N` let `f_k` be a function on `□_m` which lives at the scale `ℓ_k = 3^{m-k}`: for a number
`b_k`, `‖f_k‖_{L^q} ≤ ℓ_k^{s-1} b_k`, and `|⨍ f_k z| ≤ ℓ_k^s b_k ‖∇z‖_{L^p}` for `z ∈ H¹₀(□_m)`. Then,
for `u ∈ H¹₀(□_m)`, `0 < s ≤ 1/2` and `1/p + 1/q = 1`,
`|∑_k ⨍ f_k u| ≤ C(p, d) s⁻¹ ‖∇u‖_{W^{-s,p}(□_m)} (∑_k b_k^q)^{1/q}`.

For the proof, `-Δw_k = f_k` with zero boundary values. The oscillation of `∇w_k` on the cubes of
scale `m - i` is at most `C min(ℓ_k^s, ℓ_i ℓ_k^{s-1}) b_k`, so `∑_k ∇w_k` is in `W^{s,q}`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.CubeCalderonZygmund.INTERNAL
open scoped ENNReal

namespace AnomalousScaling

/-- The pairing of `u ∈ H¹₀(□_m)` with a sum of functions which live at the scales `3^{m-k}`. -/
theorem exists_ofReal_abs_sum_integral_mul_le (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (s : FractionalOrder), s.1 ≤ 1 / 2 →
      ∀ (u : H10Function (openCubeSet (originCube d m)))
        (G : CubeEuclideanLpField (originCube d m) FiniteLpExponent.two),
        G.toField = u.toH1Function.grad →
        cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G ≠ ∞ →
        ∀ (N : ℕ) (f : ℕ → Vec d → ℝ) (b : ℕ → ℝ≥0∞), (∀ k, b k ≠ ∞) →
          (∀ k < N, MemLp (f k) 2 (normalizedCubeMeasure (originCube d m))) →
          (∀ k < N, MemLp (f k) p.conjugate.exponent (normalizedCubeMeasure (originCube d m))) →
          (∀ k < N, eLpNorm (f k) p.conjugate.exponent (normalizedCubeMeasure (originCube d m)) ≤
            ENNReal.ofReal ((cubeScaleFactor (originCube d m) / 3 ^ k) ^ (s.1 - 1)) * b k) →
          (∀ k < N, ∀ z : H10Function (openCubeSet (originCube d m)),
            ENNReal.ofReal |∫ x, f k x * z.toH1Function x ∂normalizedCubeMeasure (originCube d m)| ≤
              ENNReal.ofReal ((cubeScaleFactor (originCube d m) / 3 ^ k) ^ s.1) * b k *
                eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
                  (normalizedCubeMeasure (originCube d m))) →
          ENNReal.ofReal |∑ k ∈ Finset.range N,
              ∫ x, f k x * u.toH1Function x ∂normalizedCubeMeasure (originCube d m)| ≤
            ENNReal.ofReal (C / s.1) *
              cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G *
              (∑ k ∈ Finset.range N, b k ^ p.conjugate.exponent.toReal) ^
                p.conjugate.exponent.toReal⁻¹ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_grad_le_of_pairing d p.conjugate
  obtain ⟨C₂, hC₂, h₂⟩ := exists_overlapDepth_grad_le d p.conjugate
  simp only [FiniteLpExponent.conjugate_conjugate] at h₁
  set K := cubeEuclideanWspOverlapDimensionConstant d with hK
  have hKtop : K ≠ ∞ := (cubeEuclideanWspOverlapDimensionConstant_lt_top d).ne
  refine ⟨6 * C₁ + K.toReal * (6 * (C₂ * (1 + C₁))), by positivity,
    fun m s hs2 u G hG hD N f b hb hf2 hfq hfn hfz ↦ ?_⟩
  set μ := normalizedCubeMeasure (originCube d m) with hμ
  set D := cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G
  have hs := s.2.1
  have hq0 : 0 ≤ p.conjugate.exponent.toReal⁻¹ := by positivity
  set B := (∑ k ∈ Finset.range N, b k ^ p.conjugate.exponent.toReal) ^
    p.conjugate.exponent.toReal⁻¹ with hB
  have hBtop : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0 (ENNReal.sum_ne_top.2 fun k _ ↦
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hb k))
  -- the solutions
  have hex : ∀ k, ∃ w : H10Function (openCubeSet (originCube d m)), k < N →
      ∀ z : H10Function (openCubeSet (originCube d m)),
        ∫ x, vecDot (w.toH1Function.grad x) (z.toH1Function.grad x) ∂μ =
          ∫ x, f k x * z.toH1Function x ∂μ := by
    intro k
    by_cases hk : k < N
    · obtain ⟨w, hw⟩ := exists_h10_poisson (originCube d m) (hf2 k hk)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨u, fun h ↦ absurd h hk⟩
  choose w hw using hex
  set F : ℕ → Vec d → Vec d := fun k ↦ (w k).toH1Function.grad with hF
  have hF2 : ∀ k, MemLp (fun x ↦ HilbertVec.ofVec (F k x)) 2 μ := fun k ↦
    memLp_two_ofVec_grad (w k).toH1Function
  have hgrad : ∀ k < N, eLpNorm (fun x ↦ HilbertVec.ofVec (F k x)) p.conjugate.exponent μ ≤
      ENNReal.ofReal C₁ *
        (ENNReal.ofReal ((cubeScaleFactor (originCube d m) / 3 ^ k) ^ s.1) * b k) := fun k hk ↦
    h₁ m (f k) (w k) _ (hw k hk) (hfz k hk)
  obtain ⟨hWn, hWs⟩ := overlapESeminorm_sum_le (originCube d m) p.conjugate s hs2 hC₂ hC₁ N F b
    (fun k hk ↦ (h₂ m (f k) (w k) (hf2 k hk) (hfq k hk) (hw k hk)).1) hgrad fun k hk i ↦ by
      obtain ⟨h3, h4⟩ := (h₂ m (f k) (w k) (hf2 k hk) (hfq k hk) (hw k hk)).2 i
      exact ⟨h3.trans (mul_le_mul_right (hfn k hk) _), h4⟩
  have hsumF : ∀ (t : ℝ≥0∞) (M : ℕ), (∀ k < M, MemLp (fun x ↦ HilbertVec.ofVec (F k x)) t μ) →
      MemLp (fun x ↦ HilbertVec.ofVec (∑ k ∈ Finset.range M, F k x)) t μ := by
    intro t M hM
    have h := memLp_finsetSum (Finset.range M) fun k hk ↦ hM k (Finset.mem_range.1 hk)
    refine (congrArg (fun g ↦ MemLp g t μ) (funext fun x ↦ ?_)).mp h
    exact (map_sum (HilbertVec.ofVecL d) (fun k ↦ F k x) (Finset.range M)).symm
  have hWq := hsumF p.conjugate.exponent N fun k hk ↦
    (h₂ m (f k) (w k) (hf2 k hk) (hfq k hk) (hw k hk)).1
  have hWsp := (cubeEuclideanWsp_le_dimensionConstant_mul_overlap (originCube d m) s p.conjugate
    ⟨_, hWq⟩).trans (mul_le_mul_right hWs K)
  let W : CubeEuclideanWspL2Field (originCube d m) s p.conjugate :=
    ⟨⟨⟨fun x ↦ ∑ k ∈ Finset.range N, F k x, hWq⟩, hWsp.trans_lt (ENNReal.mul_lt_top hKtop.lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop.lt_top))⟩, hsumF 2 N fun k _ ↦ hF2 k⟩
  have hpair := ofReal_abs_integral_vecDot_le_smoothDual (originCube d m) s p G hD W
  have hsum : ∑ k ∈ Finset.range N, ∫ x, f k x * u.toH1Function x ∂μ =
      ∫ x, vecDot (G.toField x) (W.toField x) ∂μ := by
    have hint : ∀ k, Integrable (fun x ↦ vecDot (u.toH1Function.grad x) (F k x)) μ := fun k ↦
      memLp_one_iff_integrable.1 ((eLpNorm_vecDot_le_mul (p := 2) (r := 2)
        (memLp_two_ofVec_grad u.toH1Function) (hF2 k)).trans_lt (ENNReal.mul_lt_top
          (memLp_two_ofVec_grad u.toH1Function).eLpNorm_lt_top (hF2 k).eLpNorm_lt_top))
    have h5 : ∀ x, vecDot (G.toField x) (W.toField x) =
        ∑ k ∈ Finset.range N, vecDot (u.toH1Function.grad x) (F k x) := by
      intro x
      rw [hG]
      simp only [W, vecDot, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    simp only [h5]
    rw [integral_finsetSum _ fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← hw k (Finset.mem_range.1 hk) u]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ vecDot_comm _ _)
  rw [hsum]
  refine (hpair.trans (mul_le_mul_right (add_le_add hWn hWsp) _)).trans (le_of_eq ?_)
  have h6 : ENNReal.ofReal ((6 * C₁ + K.toReal * (6 * (C₂ * (1 + C₁)))) / s.1) =
      ENNReal.ofReal (6 * C₁ / s.1) + K * ENNReal.ofReal (6 * (C₂ * (1 + C₁)) / s.1) := by
    rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), mul_div_assoc K.toReal,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKtop]
  rw [h6]
  ring

end AnomalousScaling
