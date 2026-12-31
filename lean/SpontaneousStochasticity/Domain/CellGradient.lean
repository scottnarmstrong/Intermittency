module

public import SpontaneousStochasticity.Domain.CellSubsequence
public import SpontaneousStochasticity.Domain.ViscousCurrent
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Cellpair.NegativeGradient

/-! # Negative Sobolev bounds for the gradients of the viscous approximants -/

public section

namespace SpontaneousStochasticity.Domain

open Cellprob Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped Topology

/-- On one viscosity subsequence, the zero-extended gradient restricted to
the cell cube satisfies the negative Sobolev bound in the first part of Step 2.
Both the subsequence and the coefficient of `‖f‖` are fixed before the
ambient domain and the source. -/
theorem domain_subcritical_cell_gradients {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (M : ℕ+) {Ac : Set (ShellSequence d)} (hc : isCurrentsCellEvent hg M Ac) (hjc : j.1 ∈ Ac)
    (θ : ℝ) (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma) :
    let Q := originCube d (M : ℤ)
    let W := openCubeSet Q
    ∃ (indices : ℕ → ℕ) (C : ℝ), StrictMono indices ∧ 0 ≤ C ∧
      ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G → W ⊆ (G : Set (Vec d)) →
        ∀ f u : ScalarL2 (G : Set (Vec d)), isKilledGraphResolvent (L j) G 1 f u →
          ∃ (v : ℕ → ScalarL2 (G : Set (Vec d))) (w : ℕ → H1Function (G : Set (Vec d))),
            Tendsto v atTop (𝓝 u) ∧ ∀ n, (w n).toScalarL2 = v n ∧ ‖v n‖ ≤ ‖f‖ ∧
              ((∃ (m : ℕ+), G = triadicCube d m) →
                ∃ w₀ : H10Function (G : Set (Vec d)), w₀.toH1Function = w n) ∧
              ∃ B : Fin d → ℝ,
                (∀ i, HasSobolevNormLE (-θ) (W.indicator (fun x => (w n).grad x i)) (B i)) ∧
                Real.sqrt (∑ i, B i ^ 2) ≤ C * ‖f‖ := by
  intro Q W
  let k : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  have heta₀ : 0 < 2 * θ - gamma := by linarith only [hθ₁]
  obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn heta₀
  let eta : ℝ := q
  let a := gamma + eta
  have ha : 0 < a := add_pos hg.1 hq₀
  have haθ : a / 2 < θ := by dsimp only [a, eta]; linarith only [hq]
  have ha' : a ≤ 1 / 2 := by linarith only [haθ, hθ₂, hg.2]
  have hθ' : θ < 1 := by linarith only [hθ₂, hg.2]
  obtain ⟨indices, K, hm, hK, hν, hcost⟩ := domain_cell_subsequence hg k M hc hjc eta hq₀
  obtain ⟨B, hB, hbound⟩ := Cellpair.exists_cellpair_gradient_negative_sobolev_le Q ha ha' haθ hθ'
  let C := B * (Real.sqrt K + 2 * K)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC : 0 ≤ C := mul_nonneg hB (add_nonneg (Real.sqrt_nonneg _) (by positivity))
  refine ⟨indices, C, hm, hC, fun G hG hW f u hu => ?_⟩
  obtain ⟨v, w, hlim, hw⟩ := domain_approx_local_currents hd hg P hAcc hAccSign A hAreg L hL j hj hG f u hu
  let ν (n : ℕ) := cellDyadicViscosity (indices n)
  refine ⟨fun n => v (ν n), fun n => w (ν n), hlim.comp hν, fun n => ?_⟩
  obtain ⟨hvalue, htrace, hnorm, henergy, hjν⟩ := hw (ν n)
  let Dom := cubeDomain Q
  obtain ⟨J, hJ, _, hdiv⟩ := hjν Dom hW
  let wW : H1Function (openCubeSet Q) := (w (ν n)).restrict Dom.isOpen hW
  have hE := (domain_physical_current_energy hg k (ν n) Dom hW (w (ν n)) J hJ W
    (by rfl)).2.2.trans henergy
  obtain ⟨D, hD, hBD⟩ := hbound hg k (ν n) false hK
    (fun l R hR => hcost n l R hR false) wW J
  have hE' := (Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq (norm_nonneg f))
  have hdivSq : Real.sqrt (∫ x in openCubeSet Q, (J.1.2 x) ^ 2) = ‖J.1.2‖ := by
    have hh := L2.inner_def (𝕜 := ℝ) J.1.2 J.1.2
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [Real.inner_apply, ← pow_two] at hh
    exact (congrArg Real.sqrt hh.symm).trans (Real.sqrt_sq (norm_nonneg _))
  refine ⟨hvalue, hnorm, htrace, D, hD, hBD.trans ?_⟩
  calc
    _ ≤ B * (Real.sqrt K * ‖f‖ + K * (2 * ‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hE' (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (hdivSq.le.trans hdiv) hK₀)) hB
    _ = C * ‖f‖ := by dsimp only [C]; ring

end SpontaneousStochasticity.Domain
