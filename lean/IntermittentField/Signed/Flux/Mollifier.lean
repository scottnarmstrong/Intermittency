module

public import IntermittentField.Signed.Flux.Carrier
import IntermittentField.Signed.Pairing.Dense
import IntermittentField.Signed.Dual.Calculus

/-!
# Mollifier fields `ρ_ε(x − ·) e_l` are admissible

`sections/01-statements.tex:192-204`, `sections/07-inviscid.tex:219-225`. For `ρ` smooth with `tsupport ρ ⊆ B(0,1)`, a
compact set `K` inside the open cube and `ε` small, the field `y ↦ ρ_ε(x − y) e_l`, `ρ_ε = ε^{-d} ρ(·/ε)`, is smooth
with compact support in `D` for every `x ∈ K`, hence admissible for the flux (`ivbalAdmissible`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- **Admissibility of the mollifier fields** (07:219-225): for `ε` small (`ε < dist(K, ∂D)`), every `x ∈ K` and
every `l`, `y ↦ ρ_ε(x − y) e_l` is admissible. -/
theorem sgflux_admissible_mollifier [NeZero d] {γ : ℝ} (hγ : 0 < γ) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρs : tsupport ρ ⊆ Metric.ball 0 1) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ l : Fin d,
      ivbalAdmissible γ (sgfluxVec fun y ↦ (ε⁻¹ ^ d * ρ (ε⁻¹ • (x - y))) • (Pi.single l 1 : Vec d)) := by
  have hU : IsOpen (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))) :=
    (cube_isDomain (0 : Vec d) 0).1.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε x hx l
  have hε0 : 0 < ε := hε.1
  set ψ : Vec d → Vec d := sgfluxVec fun y ↦ (ε⁻¹ ^ d * ρ (ε⁻¹ • (x - y))) • (Pi.single l 1 : Vec d) with hψ
  have hρx : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d ↦ ε⁻¹ ^ d * ρ (ε⁻¹ • (x - WithLp.toLp 2 y)) :=
    contDiff_const.mul (hρ.comp ((contDiff_const.sub
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff).const_smul ε⁻¹))
  set K' : Set (Vec d) := WithLp.ofLp '' Metric.closedBall x ε with hK'
  have hKc : IsCompact K' := (isCompact_closedBall x ε).image (PiLp.continuous_ofLp 2 _)
  have hzero : ∀ y ∉ K', ψ y = 0 := fun y hy ↦ by
    have : ρ (ε⁻¹ • (x - WithLp.toLp 2 y)) = 0 := by
      by_contra h
      have h1 := hρs (subset_tsupport _ h)
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, inv_mul_lt_iff₀ hε0, mul_one] at h1
      exact hy ⟨WithLp.toLp 2 y, by simpa [dist_eq_norm, norm_sub_rev] using h1.le, rfl⟩
    simp [hψ, sgfluxVec, this]
  have hsub : tsupport ψ ⊆ cube (0 : Vec d) 0 := by
    refine (closure_minimal (fun y hy ↦ ?_) hKc.isClosed).trans ?_
    · by_contra h; exact hy (hzero y h)
    · rintro _ ⟨z, hz, rfl⟩
      exact hδK (Metric.closedBall_subset_cthickening hx δ (Metric.closedBall_subset_closedBall hε.2.le hz))
  refine ⟨fun i ↦ ?_, HasCompactSupport.intro hKc hzero, hsub⟩
  obtain ⟨T, hT⟩ := sgpair_exists_test (d := d) (φ := fun y ↦ ε⁻¹ ^ d * ρ (ε⁻¹ • (x - WithLp.toLp 2 y)) *
    (Pi.single l 1 : Vec d) i) (hρx.mul contDiff_const) (by
      refine HasCompactSupport.intro hKc fun y hy ↦ ?_
      have := congrFun (hzero y hy) i
      simpa [hψ, sgfluxVec] using this)
  have h := sgdual_hasSobolevNormLE_testNorm (d := d) (s := 3 * γ / 4) (by linarith) (fun _ _ ↦ T) i i
  refine ⟨Real.sqrt (MatrixChaos.sobolevNormSq (3 * γ / 4) fun _ _ ↦ T).toReal, ?_⟩
  convert h using 2 with y
  simp [hψ, sgfluxVec, hT]

end IntermittentField
