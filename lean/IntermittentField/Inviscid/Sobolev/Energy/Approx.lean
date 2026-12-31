module

public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Endpoint.DistributionMollifier
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedTests

/-!
# Smooth approximation of an `H^θ` function with compact support in an open set

`sections/07-inviscid.tex:244`. For a real `g ∈ H^θ(ℝ^d)` (an `L²` representative `v` with `J^θ v = p ∈ L²`) with
compact support in an open set `O`, the dyadic mollifications `S_n g` are smooth, compactly supported in `O` for `n`
large, real, and `J^θ S_n g → p` in `L²` (`ivsob_approx`).
-/

public section

open MeasureTheory TemperedDistribution Filter Topology
open SpontaneousStochasticity SpontaneousStochasticity.Endpoint SpontaneousStochasticity.Domain
open Homogenization
open scoped SchwartzMap

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- **Smooth approximation in `H^θ`** (07:244): `g` real with compact support in the open set `O`,
`v = g`, `J^θ v = p`; there are smooth real `φ k` with compact support in `O`, represented by `S k`, with
`J^θ S k = V k → p` in `L²`. -/
private theorem ivsob_approxE (θ : ℝ) {O : Set (Eucl d)} (hO : IsOpen O) {g : (Eucl d) → ℝ} (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ O) (v p : L2 d) (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (g x))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution p) :
    ∃ (φ : ℕ → (Eucl d) → ℝ) (S V : ℕ → L2 d), (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ O ∧ (S k : (Eucl d) → ℂ) =ᵐ[volume] (fun x ↦ Complex.ofReal (φ k x)) ∧
      besselPotential _ ℂ θ (Lp.toTemperedDistribution (S k)) = Lp.toTemperedDistribution (V k)) ∧
      Tendsto V atTop (𝓝 p) := by
  obtain ⟨S, V, hS, hV, hlim⟩ := domain_exists_mollify_tendsto_bessel θ v p hp
  have hfl : LocallyIntegrable g volume := domain_real_density_locallyIntegrable v g hv
  obtain ⟨δ, hδ, hbuf⟩ := hgc.isCompact.exists_cthickening_subset_open hO hgO
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨fun k ↦ dyadicSmooth (k + N) g, fun k ↦ S (k + N), fun k ↦ V (k + N), fun k ↦ ⟨?_, ?_, ?_, ?_, hV _⟩,
    hlim.comp (tendsto_add_atTop_nat N)⟩
  · exact contDiff_dyadicSmooth_of_locallyIntegrable _ hfl
  · exact (hasCompactSupport_dyadicMollifier _).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgc
  · have hle : (2 : ℝ)⁻¹ ^ (k + N) ≤ δ := ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_left N k)).trans hN.le)
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_cthickening).trans hbuf
    refine Metric.cthickening_mono hle _ ?_
    by_contra hx'
    refine hx ?_
    have h0 : dyadicSmooth (k + N) (fun _ : Eucl d ↦ (0 : ℝ)) x = 0 := by
      have h : (fun _ : Eucl d ↦ (0 : ℝ)) = 0 := rfl
      simp [dyadicSmooth, h, convolution_zero]
    rw [← h0]
    refine dyadicSmooth_congr_ball _ fun y hy ↦ ?_
    by_contra hgy
    refine hx' (Metric.mem_cthickening_of_dist_le x y _ _ (subset_tsupport g (Function.mem_support.2 hgy)) ?_)
    rw [dist_comm]
    exact (Metric.mem_ball.1 hy).le
  · filter_upwards [hS (k + N)] with x hx
    rw [hx, ← domain_ofReal_dyadic_smooth]
    exact congrFun (convolution_congr _ Filter.EventuallyEq.rfl hv) x

/-- **Smooth approximation in `H^θ`, on `Vec d`** (07:244): `g` real with compact support in the open set `O`,
`v = g ∘ ofLp`, `J^θ v = p`; there are smooth real `φ k` with compact support in `O`, represented by `S k`, with
`J^θ S k = V k → p` in `L²`. -/
theorem ivsob_approx (θ : ℝ) {O : Set (Vec d)} (hO : IsOpen O) {g : Vec d → ℝ} (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ O) (v p : L2 d)
    (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (g (WithLp.ofLp x)))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution p) :
    ∃ (φ : ℕ → Vec d → ℝ) (S V : ℕ → L2 d), (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧
      tsupport (φ k) ⊆ O ∧ (S k : (Eucl d) → ℂ) =ᵐ[volume] (fun x ↦ Complex.ofReal (φ k (WithLp.ofLp x))) ∧
      besselPotential _ ℂ θ (Lp.toTemperedDistribution (S k)) = Lp.toTemperedDistribution (V k)) ∧
      Tendsto V atTop (𝓝 p) := by
  let e : (Eucl d) ≃ₜ Vec d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (F : Y → ℝ) :
      tsupport (F ∘ h) = h ⁻¹' tsupport F := by
    rw [tsupport, tsupport, Function.support_comp_eq_preimage, h.preimage_closure]
  obtain ⟨φ, S, V, h, hlim⟩ := ivsob_approxE θ (O := e ⁻¹' O) (hO.preimage e.continuous) (g := g ∘ e)
    (hgc.comp_homeomorph e) (by rw [hts e]; exact fun x hx ↦ hgO hx) v p hv hp
  refine ⟨fun k ↦ φ k ∘ e.symm, S, V, fun k ↦ ⟨?_, ?_, ?_, ?_, (h k).2.2.2.2⟩, hlim⟩
  · exact (h k).1.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff
  · exact (h k).2.1.comp_homeomorph e.symm
  · rw [hts e.symm]
    exact fun x hx ↦ (h k).2.2.1 hx
  · exact (h k).2.2.2.1
end IntermittentField
