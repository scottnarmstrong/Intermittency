module

public import SpontaneousStochasticity.Cellpair.LocalGradient
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Domain.Close.LocalProjection
import SpontaneousStochasticity.Domain.Close.LocalScaleSum

/-! # The cell-scale estimate for compact gradient pairings -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ}

private theorem domain_local_test_norm_le {W U : Set (Vec d)} (hU : U ⊆ W)
    {ψ : Vec d → Vec d} (hW : MemVectorL2 W ψ) (hψ : MemVectorL2 U ψ) :
    ‖toHilbertVectorL2OfVecField hψ‖ ≤ ‖toHilbertVectorL2OfVecField hW‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [cellpair_vector_L2_sq_eq hψ, cellpair_vector_L2_sq_eq hW]
  exact integral_mono_measure (Measure.restrict_mono hU le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (memHilbertVectorL2_hilbertifyVecField hW).norm.integrable_sq

/-- Step 6's pairing bound on a union of cells of side (r).
The viscous energy and the divergence norm are restricted to the union,
while the test norm and the Poincaré error can use the parent cube. -/
theorem domain_local_cell_pairing {d : ℕ} [NeZero d] {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {gamma : ℝ}
      (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
      (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hg s (cubeDomain R) ν false)) ≤
          K * cubeScaleFactor R ^ (-a))
      (v : H1Function (openCubeSet Q))
      (J : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
      (m : ℕ) (S : Finset (Homogenization.TriadicCube d)) (_ : S ⊆ descendantsAtDepth Q m)
      (t : Fin d → H1Function (openCubeSet Q)),
      let N := ⋃ R ∈ S, openCubeSet R
      let r := cubeScaleFactor Q / (3 : ℝ) ^ m
      let Z : DoubledField d := ⟨v.grad, fun x i => J.1.1 x i⟩
      let ψ (x : Vec d) (i : Fin d) := t i x
      ∀ hψ : MemVectorL2 (openCubeSet Q) ψ,
        |∫ x in N, vecDot (v.grad x) (ψ x)| ≤ C * K *
          (r ^ (-a / 2) * Real.sqrt (∫ x in N, doubledBlockPairingIntegrand (cubeDomain Q)
            (anchoredCellCoeff hg s (cubeDomain Q) ν false) Z Z x) +
            r ^ (1 - a) * Real.sqrt (∫ x in N, (J.1.2 x) ^ 2)) *
          (‖toHilbertVectorL2OfVecField hψ‖ + r * (Real.sqrt (d : ℝ) / Real.pi *
            Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((t i).grad x j) ^ 2))) := by
  obtain ⟨C₀, hC₀, hsum⟩ := domain_local_scale_sum ha ha'
  let H := max 1 (Real.sqrt (d : ℝ))
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left ..)
  refine ⟨C₀ * H, mul_nonneg (zero_le_one.trans hC₀) hH, ?_⟩
  intro gamma hg s Q ν K hK hcost v J m S hS t N r Z ψ hψ
  let μ := volume.restrict N
  have hN : N ⊆ openCubeSet Q := by
    intro x hx
    obtain ⟨R, hR, hRx⟩ := Set.mem_iUnion₂.mp hx
    exact openCubeSet_subset_of_mem_descendantsAtDepth (hS hR) hRx
  have hμ : μ ≤ volume.restrict (openCubeSet Q) := Measure.restrict_mono hN le_rfl
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  let AA := Real.sqrt (∫ x in N, doubledBlockPairingIntegrand (cubeDomain Q)
    (anchoredCellCoeff hg s (cubeDomain Q) ν false) Z Z x)
  let LL := Real.sqrt (∫ x in N, (J.1.2 x) ^ 2)
  let E := Real.sqrt K * AA
  let F := (Real.sqrt (d : ℝ) * K) * LL
  let T := ‖toHilbertVectorL2OfVecField hψ‖
  let D := Real.sqrt (d : ℝ) / Real.pi *
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((t i).grad x j) ^ 2)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity [Real.pi_pos]
  have hT₀ : 0 ≤ T := norm_nonneg _
  have hE₀ : 0 ≤ E := by dsimp only [E, AA]; positivity
  have hF₀ : 0 ≤ F := by dsimp only [F, LL]; positivity
  let p n := cubeProjectionVec Q (m + n) v.grad
  let q n := cubeProjectionVec Q (m + n) ψ
  have hp (n : ℕ) : MemVectorL2 N (p n) :=
    (memVectorL2_cellpair_projection Q (m + n) v.grad).mono_measure hμ
  have hq (n : ℕ) : MemVectorL2 N (q n) :=
    (memVectorL2_cellpair_projection Q (m + n) ψ).mono_measure hμ
  have hψN : MemVectorL2 N ψ := hψ.mono_measure hμ
  have hrn (n : ℕ) : cubeScaleFactor Q / (3 : ℝ) ^ (m + n) = r / (3 : ℝ) ^ n := by
    dsimp only [r]
    rw [pow_add, div_div]
  have hproj (n : ℕ) : ‖toHilbertVectorL2OfVecField (hp n)‖ ≤
      E * (r / (3 : ℝ) ^ n) ^ (-a / 2) + F * (r / (3 : ℝ) ^ n) ^ (1 - a) := by
    obtain ⟨R, hR, hNR⟩ := domain_subcell_union_refine S hS n
    have H := sqrt_integral_cellpair_local_gradient_le hg s Q ν false hK ha ha' hcost v J (m + n) R hR
    dsimp only at H
    simp_rw [← setIntegral_congr_set hNR] at H
    rw [← cellpair_vector_L2_sq_eq (hp n), Real.sqrt_sq (norm_nonneg _), hrn n] at H
    simpa only [E, F, AA, LL, mul_assoc, mul_comm, mul_left_comm] using H
  have hres (n : ℕ) : ‖toHilbertVectorL2OfVecField (hψN.sub (hq n))‖ ≤ D * (r / (3 : ℝ) ^ n) := by
    have H := domain_local_projection_error_le hN t (m + n) hψN (hq n)
    rwa [hrn n] at H
  have h0 : ‖toHilbertVectorL2OfVecField (hq 0)‖ ≤ T + r * D := by
    have he : toHilbertVectorL2OfVecField (hq 0) =
        toHilbertVectorL2OfVecField hψN - toHilbertVectorL2OfVecField (hψN.sub (hq 0)) := by
      rw [toHilbertVectorL2OfVecField_sub hψN (hq 0), sub_sub_cancel]
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (domain_local_test_norm_le hN hψ hψN) ?_)
    simpa only [pow_zero, div_one, mul_comm D] using hres 0
  have hinc (n : ℕ) : ‖toHilbertVectorL2OfVecField ((hq (n + 1)).sub (hq n))‖ ≤
      2 * (r / (3 : ℝ) ^ n) * D := by
    have he : toHilbertVectorL2OfVecField ((hq (n + 1)).sub (hq n)) =
        toHilbertVectorL2OfVecField (hψN.sub (hq n)) -
          toHilbertVectorL2OfVecField (hψN.sub (hq (n + 1))) := by
      rw [toHilbertVectorL2OfVecField_sub (hq (n + 1)) (hq n),
        toHilbertVectorL2OfVecField_sub hψN (hq n), toHilbertVectorL2OfVecField_sub hψN (hq (n + 1))]
      abel
    rw [he]
    have hrle : r / (3 : ℝ) ^ (n + 1) ≤ r / (3 : ℝ) ^ n := by
      rw [pow_succ, ← div_div]
      exact div_le_self (by positivity) (by norm_num)
    calc
      _ ≤ D * (r / (3 : ℝ) ^ n) + D * (r / (3 : ℝ) ^ (n + 1)) :=
        (norm_sub_le _ _).trans (add_le_add (hres n) (hres (n + 1)))
      _ ≤ D * (r / (3 : ℝ) ^ n) + D * (r / (3 : ℝ) ^ n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrle hD₀)
      _ = _ := by ring
  let B := ∫ x in N, vecDot (p 0 x) (q 0 x)
  let I n := ∫ x in N, vecDot (p (n + 1) x) (q (n + 1) x - q n x)
  have ht : Tendsto (fun N => B + ∑ n ∈ Finset.range N, I n) atTop
      (𝓝 (∫ x in N, vecDot (v.grad x) (ψ x))) :=
    tendsto_cellpair_telescope_on_union Q m S hS v.grad_memVectorL2 hψ
  have hb : |B| ≤ (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D) := by
    refine (abs_integral_cellpair_vecDot_le (hp 0) (hq 0)).trans
      (mul_le_mul ?_ h0 (norm_nonneg _) (by positivity))
    simpa only [pow_zero, div_one] using hproj 0
  have hi (n : ℕ) : |I n| ≤
      (E * (r / (3 : ℝ) ^ (n + 1)) ^ (-a / 2) + F * (r / (3 : ℝ) ^ (n + 1)) ^ (1 - a)) *
        (2 * (r / (3 : ℝ) ^ n) * D) :=
    (abs_integral_cellpair_vecDot_le (hp (n + 1)) ((hq (n + 1)).sub (hq n))).trans
      (mul_le_mul (hproj (n + 1)) (hinc n) (norm_nonneg _) (by positivity))
  have h := hsum r E F T D hr hE₀ hF₀ hT₀ hD₀ B I _ ht hb hi
  refine h.trans ?_
  have hEK : E ≤ (H * K) * AA := by
    have hs : Real.sqrt K ≤ K := (Real.sqrt_le_iff).mpr ⟨hK₀, by nlinarith only [hK, hK₀]⟩
    exact mul_le_mul_of_nonneg_right (hs.trans (le_mul_of_one_le_left hK₀ (le_max_left ..)))
      (Real.sqrt_nonneg _)
  have hFK : F ≤ (H * K) * LL :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hK₀) (Real.sqrt_nonneg _)
  calc
    _ ≤ C₀ * (((H * K) * AA) * r ^ (-a / 2) + ((H * K) * LL) * r ^ (1 - a)) * (T + r * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hEK (by positivity))
          (mul_le_mul_of_nonneg_right hFK (by positivity))) (zero_le_one.trans hC₀)) (by positivity)
    _ = _ := by dsimp only [AA, LL, T, D, H]; ring

end SpontaneousStochasticity.Domain
