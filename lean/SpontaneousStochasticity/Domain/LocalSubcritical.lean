module

public import SpontaneousStochasticity.Domain.CellGradient
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.CutoffDerivative
import SpontaneousStochasticity.Domain.WeakGradientLimit
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Endpoint.FrozenMultiplier
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The uniform local subcritical gradient bound -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization LineDeriv MeasureTheory Set TemperedDistribution TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped Distributions SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

/-- On the common closed-cube and cell events, the gradient of a localized
resolvent satisfies the subcritical bound of sections/02-ideas.tex:339–342.
The cutoff, order, and sample fix the bound before the ambient domain and
source are chosen. -/
theorem domain_subcritical_local [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (cells : ℕ+ → Set (ShellSequence d))
    (hc : ∀ M, isCurrentsCellEvent hg M (cells M)) (hjc : ∀ M, j.1 ∈ cells M)
    (s : ℝ) (hs : s < 1 - gamma / 2) (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Opens (Vec d)), isScalarGeneratorDomainSet G →
      tsupport (⇑ζ) ⊆ (G : Set (Vec d)) →
      ∀ f u, isKilledGraphResolvent (L j) G 1 f u →
        hasDomainGradientSobolevNormLE (s - 1) (fun x => ζ x * u x) (C * ‖f‖) := by
  have hroom : gamma / 2 < min gamma (1 - s) := lt_min (by linarith only [hg.1])
    (by linarith only [hs])
  obtain ⟨θ, hθ₁, hθ⟩ := exists_between hroom
  have hθ₂ : θ < gamma := hθ.trans_le (min_le_left _ _)
  have hθs : s - 1 ≤ -θ := by linarith only [hθ.trans_le (min_le_right gamma (1 - s))]
  obtain ⟨M, hζW, hM⟩ := domain_smallest_centered_cube (tsupport (⇑ζ)) ζ.hasCompactSupport
  let W := (triadicCube d M : Set (Vec d))
  have hW : IsOpenBoundedConvexDomain W :=
    Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  have he : W = openCubeSet (originCube d (M : ℤ)) :=
    Cellpair.triadicCube_eq_cellpair_openCubeSet d M
  obtain ⟨indices, C, _, hC, hbound⟩ :=
    domain_subcritical_cell_gradients hd hg P hAcc hAccSign A hAreg L hL j hj M (hc M) (hjc M) θ hθ₁ hθ₂
  obtain ⟨D, hD, hζ, hLip, hder⟩ := domain_cutoff_smooth_bounds ζ
  obtain ⟨K, hK, hmult⟩ :=
    Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := θ) (β := 1)
      (by linarith only [hg.1, hθ₁]) (by linarith only [hθ₂, hg.2]) le_rfl
  let Q := K * D * C + D
  have hQ : 0 ≤ Q := by positivity
  let F := Real.sqrt (d : ℝ) * Q
  refine ⟨F, by positivity, fun G hG hζG f u hu => ?_⟩
  have hWG : W ⊆ (G : Set (Vec d)) := by
    rcases hG with hG | ⟨m, hm⟩
    · rw [hG]; exact subset_univ _
    · rw [hm] at hζG ⊢
      exact hM m hζG
  obtain ⟨v, w, hv, hw⟩ := hbound G hG (he ▸ hWG) f u hu
  obtain ⟨T, _, hT⟩ := domain_cutoff_l2 G.isOpen.measurableSet (⇑ζ)
    ζ.continuous (subset_closure.trans hζG) D hD hζ
  have hTi (i : Fin d) := domain_cutoff_l2 G.isOpen.measurableSet
    (fun x => fderiv ℝ (⇑ζ) x (basisVec i)) (hder i).2.1
    ((hder i).2.2.trans hζG) D hD (hder i).1
  choose T' hT'n hT' using hTi
  let e (i : Fin d) : E := EuclideanSpace.single (𝕜 := ℝ) i 1
  have hp (n : ℕ) (i : Fin d) :
      ∃ V : L², B (-θ) (lineDerivOp (e i) (ι₂ (T (v n)))) = ι₂ V ∧ ‖V‖ ≤ Q * ‖f‖ := by
    obtain ⟨R, hR, hRsum⟩ := (hw n).2.2.2
    have hR' : HasSobolevNormLE (-θ) (W.indicator (fun x => (w n).grad x i)) (R i) := by
      rw [he]
      exact hR i
    obtain ⟨g₁, b₁, h₁, hb₁, hn₁⟩ :=
      (hmult (⇑ζ) D hD ζ.continuous hζ hLip _ (R i)).2 hR'
    let g₂ := T' i (v n)
    have hz : B 0 (ι₂ g₂) = ι₂ g₂ := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
    have hnθ : -θ ≤ 0 := by linarith only [hg.1, hθ₁]
    obtain ⟨b₂, hb₂, hn₂⟩ := domain_lower_bessel_gradient hnθ hz
    have hprod := domain_cutoff_derivative hW hWG ζ hζW (w n) (v n) (hw n).1
      (T (v n)) (hT (v n)) i g₁ g₂ h₁ (hT' i (v n))
    have hB : B (-θ) (lineDerivOp (e i) (ι₂ (T (v n)))) = ι₂ (b₁ + b₂) := by
      change lineDerivOp (e i) (ι₂ (T (v n))) = ι₂ (g₁ + g₂) at hprod
      change B (-θ) (ι₂ g₁) = ι₂ b₁ at hb₁
      change B (-θ) (ι₂ g₂) = ι₂ b₂ at hb₂
      rw [hprod, map_add, map_add, hb₁, hb₂, map_add]
    refine ⟨b₁ + b₂, hB, (norm_add_le _ _).trans ?_⟩
    have hRi : R i ≤ C * ‖f‖ := by
      apply le_trans _ hRsum
      have hh : (R i) ^ 2 ≤ ∑ j, R j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (R j)) (Finset.mem_univ i)
      exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh)
    have hn₂' : ‖b₂‖ ≤ D * ‖f‖ := hn₂.trans (((T' i).le_opNorm _).trans
      (mul_le_mul (hT'n i) (hw n).2.1 (norm_nonneg _) hD))
    exact (add_le_add (hn₁.trans (mul_le_mul_of_nonneg_left hRi (mul_nonneg hK hD))) hn₂').trans_eq
      (by dsimp only [Q]; ring)
  choose V hV hVn using hp
  have hVsum (n : ℕ) : Real.sqrt (∑ i, ‖V n i‖ ^ 2) ≤ F * ‖f‖ := by
    calc
      _ ≤ Real.sqrt (∑ _ : Fin d, (Q * ‖f‖) ^ 2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hVn n i) _)
      _ = F * ‖f‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hQ (norm_nonneg _))]
        exact (mul_assoc ..).symm
  obtain ⟨D₀, hD₀, hnorm⟩ := domain_gradient_bessel_limit (-θ) e
    (fun n => T (v n)) (T u) ((T.continuous.tendsto u).comp hv) V hV _ hVsum
  choose D₁ hD₁ hnorm₁ using fun i => domain_lower_bessel_gradient hθs (hD₀ i)
  exact ⟨T u, D₁, hT u, hD₁, (Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm₁ i) _)).trans hnorm⟩

end SpontaneousStochasticity.Domain
