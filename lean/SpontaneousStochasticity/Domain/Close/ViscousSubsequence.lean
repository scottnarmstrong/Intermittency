module

public import Homogenization.Book.Ch02.DoubledResponse
public import Homogenization.Sobolev.H1.Definitions
public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import SpontaneousStochasticity.Frozen.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Cellpair.NegativeGradient
import SpontaneousStochasticity.Domain.CellSubsequence
import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy

/-! # The common cost-controlled viscous subsequence on a cell cube -/

public section

namespace SpontaneousStochasticity.Domain

open Cellprob Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped Topology

/-- Step 2's cost-controlled subsequence, retaining its viscosity indices
and restricted physical currents for the local defect and rigidity arguments. -/
theorem domain_viscous_subsequence {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (M : ℕ+) {Ac : Set (ShellSequence d)} (hc : isCurrentsCellEvent hg M Ac) (hjc : j.1 ∈ Ac)
    (θ : ℝ) (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma) :
    let Q := originCube d (M : ℤ)
    let W := openCubeSet Q
    let s : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
    ∃ (eta : ℚ) (indices : ℕ → ℕ) (K C : ℝ),
      0 < (eta : ℝ) ∧ gamma + eta < 2 * θ ∧ StrictMono indices ∧ 1 ≤ K ∧ 0 ≤ C ∧
      let ν (n : ℕ) := cellDyadicViscosity (indices n)
      Tendsto ν atTop (comap Subtype.val (𝓝[Set.Ioi 0] (0 : ℝ))) ∧
      (∀ n l : ℕ, ∀ R ∈ descendantsAtDepth Q l,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (Cellpair.anchoredCellCoeff hg s (cubeDomain R) (ν n) false)) ≤
          K * cubeScaleFactor R ^ (-(gamma + eta))) ∧
      ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G → W ⊆ (G : Set (Vec d)) →
        ∀ f u : ScalarL2 (G : Set (Vec d)), isKilledGraphResolvent (L j) G 1 f u →
          ∃ (v : ℕ → ScalarL2 (G : Set (Vec d))) (w : ℕ → H1Function (G : Set (Vec d)))
            (J : ℕ → CurrentWithDivergence (⟨W, isOpen_openCubeSet Q⟩ : Opens (Vec d))),
            Tendsto v atTop (𝓝 u) ∧ ∀ n, (w n).toScalarL2 = v n ∧ ‖v n‖ ≤ ‖f‖ ∧
              2 * (ν n).1 * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
              (∀ᵐ x ∂volume.restrict W, (J n).1.1 x =
                HilbertVec.ofVec (matVecMul ((ν n).1 • (1 : Mat d) + anchoredStream hg s x) ((w n).grad x))) ∧
              (∀ᵐ x ∂volume.restrict W, (J n).1.2 x = f x - v n x) ∧ ‖(J n).1.2‖ ≤ 2 * ‖f‖ ∧
              ∃ B : Fin d → ℝ, (∀ i, HasSobolevNormLE (-θ)
                (W.indicator (fun x => (w n).grad x i)) (B i)) ∧
                Real.sqrt (∑ i, B i ^ 2) ≤ C * ‖f‖ := by
  intro Q W s
  have heta₀ : 0 < 2 * θ - gamma := by linarith only [hθ₁]
  obtain ⟨η, hη₀, hη⟩ := exists_rat_btwn heta₀
  let a := gamma + (η : ℝ)
  have ha : 0 < a := add_pos hg.1 hη₀
  have haθ : a / 2 < θ := by dsimp only [a]; linarith only [hη]
  have ha' : a ≤ 1 / 2 := by linarith only [haθ, hθ₂, hg.2]
  have hθ' : θ < 1 := by linarith only [hθ₂, hg.2]
  obtain ⟨indices, K, hm, hK, hν, hcost⟩ := domain_cell_subsequence hg s M hc hjc η hη₀
  obtain ⟨B, hB, hbound⟩ := Cellpair.exists_cellpair_gradient_negative_sobolev_le Q ha ha' haθ hθ'
  let C := B * (Real.sqrt K + 2 * K)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC : 0 ≤ C := mul_nonneg hB (add_nonneg (Real.sqrt_nonneg _) (by positivity))
  let ν (n : ℕ) := cellDyadicViscosity (indices n)
  refine ⟨η, indices, K, C, hη₀, by linarith only [hη], hm, hK, hC, hν,
    fun n l R hR => hcost n l R hR false, ?_⟩
  intro G hG hW f u hu
  obtain ⟨v, w, hlim, hw⟩ := domain_approx_local_currents hd hg P hAcc hAccSign A hAreg L hL j hj hG f u hu
  let Dom := cubeDomain Q
  have hjν (n : ℕ) := (hw (ν n)).2.2.2.2 Dom hW
  choose J hJ hdiv hnorm using hjν
  refine ⟨fun n => v (ν n), fun n => w (ν n), J, hlim.comp hν, fun n => ?_⟩
  obtain ⟨hvalue, _, hvnorm, henergy, _⟩ := hw (ν n)
  let wW : H1Function W := (w (ν n)).restrict Dom.isOpen hW
  have hE := (domain_physical_current_energy hg s (ν n) Dom hW (w (ν n)) (J n) (hJ n) W
    (by rfl)).2.2.trans henergy
  obtain ⟨D, hD, hBD⟩ := hbound hg s (ν n) false hK
    (fun l R hR => hcost n l R hR false) wW (J n)
  have hE' := (Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq (norm_nonneg f))
  have hdivSq : Real.sqrt (∫ x in W, ((J n).1.2 x) ^ 2) = ‖(J n).1.2‖ := by
    have hh := L2.inner_def (𝕜 := ℝ) (J n).1.2 (J n).1.2
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [Real.inner_apply, ← pow_two] at hh
    exact (congrArg Real.sqrt hh.symm).trans (Real.sqrt_sq (norm_nonneg _))
  refine ⟨hvalue, hvnorm, henergy, hJ n, hdiv n, hnorm n, D, hD, hBD.trans ?_⟩
  calc
    _ ≤ B * (Real.sqrt K * ‖f‖ + K * (2 * ‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hE' (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (hdivSq.le.trans (hnorm n)) hK₀)) hB
    _ = C * ‖f‖ := by dsimp only [C]; ring

end SpontaneousStochasticity.Domain
