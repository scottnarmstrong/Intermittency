module

public import SpontaneousStochasticity.Domain.CellGradient
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Subcritical bounds across the Dirichlet cube boundary -/

public section

namespace SpontaneousStochasticity.Domain

open CurrentOperatorLimit Filter Homogenization LineDeriv MeasureTheory TemperedDistribution TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped ENNReal SchwartzMap Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)
local notation "L²" d => Lp ℂ 2 (volume : Measure (E d))

/-- Lowering the Bessel order preserves a representative bound. -/
theorem domain_lower_bessel_gradient {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {D : 𝓢'(E d, ℂ)} {v : L² d} (hv : besselPotential (E d) ℂ b D = Lp.toTemperedDistribution v) :
    ∃ V : L² d, besselPotential (E d) ℂ a D = Lp.toTemperedDistribution V ∧ ‖V‖ ≤ ‖v‖ := by
  obtain ⟨V, hV, hnorm⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff (a - b) v (norm_nonneg v)).2 (by
      calc
        _ ≤ ∫⁻ x, ‖(FourierTransform.fourier v) x‖ₑ ^ (2 : ℕ) := by
          apply lintegral_mono
          intro x
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
            (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
              (sub_nonpos.mpr hab)))
        _ = _ := by
          rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
            ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq])
  refine ⟨V, ?_, hnorm⟩
  rw [← hV, ← hv, besselPotential_besselPotential_apply, add_sub_cancel]

/-- On a centered cube, the distributional gradient of the zero extension
satisfies the subcritical estimate of sections/02-ideas.tex:343. The constant
is fixed before the source and the bound uses the unnormalized L² norm. -/
theorem domain_subcritical_cube {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (M : ℕ+) {Ac : Set (ShellSequence d)} (hc : isCurrentsCellEvent hg M Ac) (hjc : j.1 ∈ Ac)
    (s : ℝ) (hs : s < 1 - gamma / 2) :
    let G := triadicCube d M
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u, isKilledGraphResolvent (L j) G 1 f u →
      hasDomainGradientSobolevNormLE (s - 1) ((G : Set (Vec d)).indicator (⇑u)) (C * ‖f‖) := by
  intro G
  have hroom : gamma / 2 < min gamma (1 - s) := lt_min (by linarith only [hg.1])
    (by linarith only [hs])
  obtain ⟨θ, hθ₁, hθ⟩ := exists_between hroom
  have hθ₂ : θ < gamma := hθ.trans_le (min_le_left _ _)
  have hθs : s - 1 ≤ -θ := by linarith only [hθ.trans_le (min_le_right gamma (1 - s))]
  obtain ⟨_, C, _, hC, hbound⟩ :=
    domain_subcritical_cell_gradients hd hg P hAcc hAccSign A hAreg L hL j hj M hc hjc θ hθ₁ hθ₂
  let Q : Set (Vec d) := G
  have hQ : MeasurableSet Q := G.isOpen.measurableSet
  have hbounded : Bornology.IsBounded Q :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isBoundedDomain.isBounded
  have he : Q = openCubeSet (originCube d (M : ℤ)) :=
    Cellpair.triadicCube_eq_cellpair_openCubeSet d M
  refine ⟨C, hC, fun f u hu => ?_⟩
  obtain ⟨v, w, hv, hw⟩ := hbound G (Or.inr ⟨M, rfl⟩) he.ge f u hu
  have htrace (n : ℕ) : ∃ w₀ : H10Function Q, w₀.toH1Function = w n :=
    (hw n).2.2.1 ⟨M, rfl⟩
  choose w₀ hw₀ using htrace
  have hval (n : ℕ) : (w₀ n).toH1Function.toScalarL2 = v n :=
    (congrArg H1Function.toScalarL2 (hw₀ n)).trans (hw n).1
  have hgrad (n : ℕ) :
      ∃ (R : Fin d → ℝ),
        (∀ i, HasSobolevNormLE (-θ) (Q.indicator (fun x => (w₀ n).toH1Function.grad x i)) (R i)) ∧
        Real.sqrt (∑ i, R i ^ 2) ≤ C * ‖f‖ := by
    rw [hw₀ n]
    simpa only [he] using (hw n).2.2.2
  choose R hR hRC using hgrad
  choose g b hgae hb hnorm using fun n i => hR n i
  let U (n : ℕ) := oplimitZeroExtendL2 hQ (v n)
  let U₀ := oplimitZeroExtendL2 hQ u
  let e (i : Fin d) : E d := EuclideanSpace.single (𝕜 := ℝ) i 1
  have hder (n : ℕ) (i : Fin d) :
      lineDerivOp (e i) (Lp.toTemperedDistribution (U n)) = Lp.toTemperedDistribution (g n i) := by
    have H := domain_dirichlet_fourier_derivative hQ hbounded (w₀ n) i (g n i) (hgae n i)
    rw [hval n, EuclideanSpace.basisFun_apply] at H
    exact H
  have hB (n : ℕ) (i : Fin d) :
      besselPotential (E d) ℂ (-θ) (lineDerivOp (e i) (Lp.toTemperedDistribution (U n))) =
        Lp.toTemperedDistribution (b n i) := by
    rw [hder]
    exact hb n i
  have hsum (n : ℕ) : Real.sqrt (∑ i, ‖b n i‖ ^ 2) ≤ C * ‖f‖ :=
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hnorm n i) _)).trans (hRC n)
  obtain ⟨V, hV, hVc⟩ := domain_gradient_bessel_limit (-θ) e U U₀
    (((isometry_oplimitZeroExtendL2 hQ).continuous.tendsto u).comp hv) b hB _ hsum
  choose V' hV' hVnorm using fun i => domain_lower_bessel_gradient hθs (hV i)
  refine ⟨U₀, V', oplimitZeroExtendL2_ae hQ u, hV', ?_⟩
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hVnorm i) _)).trans hVc

end SpontaneousStochasticity.Domain
