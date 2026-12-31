module

public import Homogenization.Book.Ch02.DoubledResponse
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Sobolev.L2Ambient
public import Mathlib.Analysis.Distribution.TestFunction
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import SpontaneousStochasticity.Frozen.Defs.CurrentWithDivergence
import SpontaneousStochasticity.Domain.Close.LocalPairing
import SpontaneousStochasticity.Domain.ViscousEnergy

/-! # The local pairing bound in the molecular energy -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Filter Function Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

variable {d : ℕ}

/-- The local cell estimate with the physical current. The doubled energy
on the selected cells is bounded by the molecular dissipation against a
cutoff equal to one there. -/
theorem domain_physical_local_pairing {d : ℕ} [NeZero d] {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {gamma : ℝ}
      (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
      (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hg s (cubeDomain R) ν false)) ≤
          K * cubeScaleFactor R ^ (-a))
      {G : Opens (Vec d)} (_ : openCubeSet Q ⊆ (G : Set (Vec d)))
      (v : H1Function (G : Set (Vec d)))
      (J : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
      (_ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), J.1.1 x =
        HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg s x) (v.grad x)))
      (m : ℕ) (S : Finset (Homogenization.TriadicCube d)) (_ : S ⊆ descendantsAtDepth Q m)
      (χ : 𝓓(G, ℝ)) (_ : ∀ x, 0 ≤ χ x)
      (t : Fin d → H1Function (openCubeSet Q)),
      let N := ⋃ R ∈ S, openCubeSet R
      let r := cubeScaleFactor Q / (3 : ℝ) ^ m
      let ψ (x : Vec d) (i : Fin d) := t i x
      (∀ x ∈ N, χ x = 1) → (∀ᵐ x ∂volume, x ∉ N → ψ x = 0) →
      ∀ hψ : MemVectorL2 (openCubeSet Q) ψ,
        |∫ x in (G : Set (Vec d)), vecDot (v.grad x) (ψ x)| ≤ C * K *
          (r ^ (-a / 2) * Real.sqrt (∫ x in (G : Set (Vec d)), χ x * ν.1 * vecNormSq (v.grad x)) +
            r ^ (1 - a) * ‖J.1.2‖) *
          (‖toHilbertVectorL2OfVecField hψ‖ +
            r * Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((t i).grad x j) ^ 2)) := by
  obtain ⟨C, hC, hpair⟩ := domain_local_cell_pairing (d := d) ha ha'
  let c := Real.sqrt (d : ℝ) / Real.pi
  let M := max 1 c
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  refine ⟨2 * C * M, by positivity, ?_⟩
  intro gamma hg s Q ν K hK hcost G hWG v J hJ m S hS χ hχ t N r ψ hχN hψN hψ
  let V := v.restrict (isOpen_openCubeSet Q) hWG
  let Z : DoubledField d := ⟨v.grad, fun x i => J.1.1 x i⟩
  let I := ∫ x in (G : Set (Vec d)), χ x * ν.1 * vecNormSq (v.grad x)
  let F (x : Vec d) := ν.1 * vecNormSq (v.grad x)
  have hN : N ⊆ openCubeSet Q := by
    intro x hx
    obtain ⟨R, hR, hRx⟩ := Set.mem_iUnion₂.mp hx
    exact openCubeSet_subset_of_mem_descendantsAtDepth (hS hR) hRx
  have hmN : MeasurableSet N := (isOpen_iUnion fun R => isOpen_iUnion fun _ : R ∈ S => isOpen_openCubeSet R).measurableSet
  have hpair := hpair hg s Q ν hK hcost V J m S hS t hψ
  have hG : IntegrableOn (fun x => χ x * F x) (G : Set (Vec d)) volume := by
    have H := (memHilbertVectorL2_hilbertifyVecField v.grad_memVectorL2).norm.integrable_sq
    have hF : IntegrableOn F (G : Set (Vec d)) volume := by
      refine (H.const_mul ν.1).congr (.of_forall fun x => ?_)
      change ν.1 * ‖HilbertVec.ofVec (v.grad x)‖ ^ 2 = F x
      rw [HilbertVec.norm_sq_ofVec]
      rfl
    have hχL : MemLp (⇑χ) ∞ (volume.restrict (G : Set (Vec d))) :=
      χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
    exact memLp_one_iff_integrable.mp (hχL.fun_mul (r := 1) (memLp_one_iff_integrable.mpr hF))
  have hIN : ∫ x in N, F x ≤ I := by
    calc
      _ = ∫ x in N, χ x * F x := by
        apply setIntegral_congr_fun hmN
        intro x hx
        change F x = χ x * F x
        rw [hχN x hx, one_mul]
      _ ≤ ∫ x in (G : Set (Vec d)), χ x * F x :=
        integral_mono_measure (Measure.restrict_mono (hN.trans hWG) le_rfl)
          (.of_forall fun x => mul_nonneg (hχ x) (mul_nonneg ν.2.le (vecNormSq_nonneg _))) hG
      _ = I := integral_congr_ae (.of_forall fun x => (mul_assoc ..).symm)
  have hE := (domain_physical_current_energy hg s ν (cubeDomain Q) hWG v J hJ N hN).2.1
  change (∫ x in N, doubledBlockPairingIntegrand (cubeDomain Q)
    (anchoredCellCoeff hg s (cubeDomain Q) ν false) Z Z x) =
      2 * ν.1 * (∫ x in N, vecNormSq (v.grad x)) at hE
  have hE' : Real.sqrt (∫ x in N, doubledBlockPairingIntegrand (cubeDomain Q)
      (anchoredCellCoeff hg s (cubeDomain Q) ν false) Z Z x) ≤ 2 * Real.sqrt I := by
    rw [hE, mul_assoc, ← integral_const_mul]
    have hi : 0 ≤ I := integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (hχ x) ν.2.le) (vecNormSq_nonneg _)
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hIN (by norm_num))).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.sqrt_nonneg I)
  have hdiv : Real.sqrt (∫ x in N, (J.1.2 x) ^ 2) ≤ ‖J.1.2‖ := by
    have H := L2.inner_def (𝕜 := ℝ) J.1.2 J.1.2
    rw [real_inner_self_eq_norm_sq] at H
    simp only [Real.inner_apply, ← pow_two] at H
    rw [← Real.sqrt_sq (norm_nonneg J.1.2), H]
    apply Real.sqrt_le_sqrt
    exact integral_mono_measure (Measure.restrict_mono hN le_rfl)
      (.of_forall fun _ => sq_nonneg _) ((Lp.memLp J.1.2).integrable_sq)
  have he : (∫ x in N, vecDot (v.grad x) (ψ x)) =
      ∫ x in (G : Set (Vec d)), vecDot (v.grad x) (ψ x) := by
    rw [← integral_indicator hmN, ← integral_indicator G.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hψN] with x hx
    by_cases h : x ∈ N
    · rw [indicator_of_mem h, indicator_of_mem (hWG (hN h))]
    · by_cases hG : x ∈ (G : Set (Vec d))
      · rw [indicator_of_notMem h, indicator_of_mem hG, hx h, vecDot_zero_right]
      · rw [indicator_of_notMem h, indicator_of_notMem hG]
  change |∫ x in N, vecDot (v.grad x) (ψ x)| ≤ _ at hpair
  rw [← he]
  refine hpair.trans ?_
  let D := Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((t i).grad x j) ^ 2)
  let T := ‖toHilbertVectorL2OfVecField hψ‖
  let P := r ^ (-a / 2) * Real.sqrt I
  let R := r ^ (1 - a) * ‖J.1.2‖
  have hr : 0 ≤ r := by dsimp [r, cubeScaleFactor]; positivity
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc : 0 ≤ c := by dsimp only [c]; positivity [Real.pi_pos]
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hT₀ : 0 ≤ T := norm_nonneg _
  have hR₀ : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hr _) (norm_nonneg _)
  have HH := add_le_add (mul_le_mul_of_nonneg_left hE' (Real.rpow_nonneg hr (-a / 2)))
    (mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hr (1 - a)))
  calc
    _ ≤ C * K * (2 * P + R) * (T + r * (c * D)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (HH.trans_eq ?_) (by positivity))
        (by positivity)
      dsimp only [P, R]
      ring
    _ ≤ C * K * (2 * (P + R)) * (T + r * (c * D)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hR₀]) (by positivity)) (by positivity)
    _ ≤ C * K * (2 * (P + R)) * (M * (T + r * D)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        T + r * (c * D) ≤ M * T + r * (M * D) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hD₀) hr)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M from le_max_left ..) hT₀
        _ = _ := by ring
    _ = _ := by dsimp only [P, R, I, T, D]; ring

end SpontaneousStochasticity.Domain
