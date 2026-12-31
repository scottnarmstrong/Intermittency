module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import SpontaneousStochasticity.Brown.Forcing
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.LocalStability.Pair.Dual
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.InviscidRes.Viscous.Local
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-!
# The viscous resolvent on a cube

`sections/14-forced.tex:19-26`: `(e.fo.loc)` for the field `ν Id + k̂`, which differs from the
printed field of the cube by a constant antisymmetric matrix, and the bound of the load before
`(e.fo.load)`. On a cube the viscous resolvent solves an equation in divergence form whose load `𝐅`
is the Newtonian field of `f - λu`. As `|f - λu| ≤ 2‖f‖_∞`, the Hölder-`1/2` seminorm of `𝐅` on a
cube of scale `m` is at most `C(d) 3^{m/2} ‖f‖_∞`, for every `λ > 0`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section4.Support AnomalousScaling
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- On a bounded open convex set `Q` the viscous resolvent satisfies
`∫_Q (ν + k̂)∇u·∇φ = ∫_Q (f - λu) φ` for every `φ ∈ H¹₀(Q)`. -/
theorem viscousResolvent_weak_h10 {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
    {ν : {v : ℝ // 0 < v}} {lam : ℝ} {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q)
    (φ : H10Function Q) :
    ∫ x in Q, vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ j x) (WithLp.ofLp (u.2 x)))
        (φ.toH1Function.grad x) =
      ∫ x in Q, (f x - lam * u.1 x) * φ.toH1Function.toFun x := by
  obtain ⟨w, -, hwg⟩ := exists_h1Function_viscousResolvent hu
  have hflux := LagrangianIntermittency.InviscidRes.lrvisc_flux_memL2 hγ j ν.2 hQ
    (w.restrict hQ.isOpen (Set.subset_univ Q))
  have hg : (w.restrict hQ.isOpen (Set.subset_univ Q)).grad = fun x ↦ WithLp.ofLp (u.2 x) := hwg
  rw [hg] at hflux
  have hμ : volume.restrict Q ≤ volume.restrict (Set.univ : Set (Vec d)) :=
    Measure.restrict_mono (Set.subset_univ _) le_rfl
  refine Resolvent.killed_flux_weak_of_smooth
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i : Vec d →L[ℝ] ℝ).comp_memLp' hflux)
    (((Lp.memLp f).sub ((Lp.memLp u.1).const_mul lam)).mono_measure hμ) (fun ψ hψ hc hs ↦ ?_) φ
  have hψ2 : MemLp ψ 2 (volume.restrict (Set.univ : Set (Vec d))) :=
    (hψ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have h1 := integrableOn_univ.1 ((Lp.memLp f).integrable_mul hψ2)
  have h2 := integrableOn_univ.1 (((Lp.memLp u.1).integrable_mul hψ2).const_mul lam)
  have h := hu.2 ⟨ψ, hψ, hc, Set.subset_univ _⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [euclideanGradient, euclideanCoordDeriv, fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h ↦
        hx (hs h)), vecDot],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))]]
  have h3 : ∫ x, (f x - lam * u.1 x) * ψ x = (∫ x, f x * ψ x) - lam * ∫ x, u.1 x * ψ x := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_sub h1 h2)
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  exact (eq_sub_of_add_eq' h).trans h3.symm

/-- The local equation of the viscous resolvent on a cube of scale `m`: the load has Hölder-`1/2`
seminorm at most `C(d) 3^{m/2} c` if `|f| ≤ c`, uniformly in the sample, `ν` and `λ`. -/
theorem viscousResolvent_local (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
      (ν : {v : ℝ // 0 < v}) {lam c : ℝ}, 0 < lam → 0 ≤ c →
      ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      isWholeSpaceWeakResolvent hγ j ν lam f u → (∀ᵐ x, |f x| ≤ c) → ∀ (y : Vec d) (m : ℤ),
      ∃ (U : H1Function (cube y m)) (F : Vec d → Vec d),
        U.toFun =ᵐ[volume.restrict (cube y m)] u.1 ∧
        U.grad =ᵐ[volume.restrict (cube y m)] (fun x ↦ WithLp.ofLp (u.2 x)) ∧
        MemVectorL2 (cube y m) F ∧
        IsDivFormWeakSolutionOn (fun x ↦ ν.1 • (1 : Mat d) + anchoredStream hγ j x) (cube y m) U F ∧
        holderHalfSeminorm (cube y m) F ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2) * c) := by
  obtain ⟨C, hC, hN⟩ := Brown.brownian_newton_divergence d hd
  refine ⟨2 * C, by positivity, fun {γ} hγ j ν {lam c} hlam hc f u hu hf y m ↦ ?_⟩
  obtain ⟨w, hw, hwg⟩ := exists_h1Function_viscousResolvent hu
  have hQ : IsOpenBoundedConvexDomain (cube y m) := by
    rw [IntermittentField.ivcell_cube_eq_openCube]
    exact Resolvent.killed_openCube_domain y _
  -- the scalar load is bounded by `2c`
  have hb : ∀ᵐ x, ‖f x - lam * u.1 x‖ ≤ 2 * c := by
    filter_upwards [hf, (viscousResolvent_bounds hd hγ j ν hlam f u hu).2.2 c hf] with x h1 h2
    have h3 : |lam * u.1 x| ≤ c := by
      rw [abs_mul, abs_of_pos hlam]
      exact (mul_le_mul_of_nonneg_left h2 hlam.le).trans_eq (mul_inv_cancel_left₀ hlam.ne' c)
    exact (abs_sub _ _).trans (by linarith only [h1, h3])
  have hbQ : ∀ᵐ x ∂volume.restrict (cube y m), ‖f x - lam * u.1 x‖ ≤ 2 * c := ae_restrict_of_ae hb
  have hm : AEStronglyMeasurable (fun x ↦ f x - lam * u.1 x) (volume.restrict (cube y m)) :=
    ((Lp.memLp f).sub ((Lp.memLp u.1).const_mul lam)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Set.subset_univ _) le_rfl)
  have hbL := memLp_top_of_bound hm (2 * c) hbQ
  have hB : lpNorm (fun x ↦ f x - lam * u.1 x) ∞ (volume.restrict (cube y m)) ≤ 2 * c := by
    rw [lpNorm, eLpNorm_exponent_top hbL.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound hbQ)
  -- its Newtonian field
  have hN' := hN y m fun x ↦ f x - lam * u.1 x
  dsimp only at hN'
  rw [← IntermittentField.ivcell_cube_eq_openCube] at hN'
  obtain ⟨F, K, hK0, hK, hhol, hdiv⟩ := hN' hbL
  set t : ℝ := (3 : ℝ) ^ ((m : ℝ) / 2) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos three_pos _
  have htt : (3 : ℝ) ^ m = t * t := by
    rw [ht, ← Real.rpow_add three_pos, add_halves, Real.rpow_intCast]
  have hKC : K ≤ 2 * C * t * c := by
    refine le_of_mul_le_mul_left (hK.trans ?_) ht0
    rw [htt]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
  refine ⟨w.restrict hQ.isOpen (Set.subset_univ _), F, .of_eq hw, .of_eq hwg,
    LocalStability.memVectorL2_cube_of_holderHalf fun a ha b hb ↦ by
      simpa only [Real.sqrt_eq_rpow] using hhol a ha b hb, fun φ ↦ ?_, ?_⟩
  · have hg : (w.restrict hQ.isOpen (Set.subset_univ (cube y m))).grad = fun x ↦
      WithLp.ofLp (u.2 x) := hwg
    rw [hg, hdiv φ, neg_neg]
    exact viscousResolvent_weak_h10 hu hQ φ
  · refine iInf₂_le_of_le F .rfl (iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦
      ENNReal.ofReal_le_ofReal ?_)
    refine div_le_of_le_mul₀ (Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity) ?_
    rw [← Real.sqrt_eq_rpow]
    exact (hhol a ha b hb).trans (mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg _))

end ScalarMultifractal.Forced
