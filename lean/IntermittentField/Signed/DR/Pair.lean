module

public import IntermittentField.Signed.DR.Sum
public import IntermittentField.Signed.DR.Ibp
public import IntermittentField.Signed.DR.Conv
import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Signed.Rep.Linear

/-!
# The two limits for the mollified flux

`sections/07-inviscid.tex:219-225`. On `Ω₂`, for `χ ∈ C_c^∞(D)` and `ε` small,
`∫ χ S_ε j_a · ∇ S_ε u_b dx = -∑_l T_{a,l}(S_ε (S_ε u_b ∂_lχ))` (`sgdr_pair_ibp`, from `sgdr_ibp` and `∇·j_a = 0`),
and `∑_l T_{a,l}(S_ε (S_ε u_b ∂_lχ)) → ∑_l T_{a,l}(u_b ∂_lχ)` (`sgdr_pair_tendsto`, from `sgdr_tendsto` and
`sgdr_conv`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)


/-- Neighbourhoods of a compact set `K ⊆ O` (`O` open): for `ε ≤ r`, `B(x, ε) ⊆ O` on `thickening r K ⊇ K`. -/
theorem sgdr_nbhd {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ r > 0, K ⊆ thickening r K ∧ ∀ ε, ε ≤ r → ∀ x ∈ thickening r K, ball x ε ⊆ O := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ / 2, by positivity, self_subset_thickening (by positivity) K, fun ε hε x hx y hy ↦ hδO ?_⟩
  obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
  exact mem_thickening_iff.2 ⟨k, hk, by linarith [dist_triangle y x k, mem_ball.1 hy]⟩

variable [NeZero d]

/-- `∑_l T_{a,l}(S_ε (S_ε u_b ∂_lχ)) → ∑_l T_{a,l}(u_b ∂_lχ)` as `ε ↓ 0` (07:225). -/
theorem sgdr_pair_tendsto (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (hU : ∀ c : Fin d, ∃! u, IsInviscidLimit 0 (Pi.single c 1) ω u)
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x = 1)
    (hsupp : tsupport ρ ⊆ ball 0 1) {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) (a b : Fin d) :
    Tendsto (fun ε ↦ ∑ l, sgdrT M σ₀ ω a l (sgmolS ρ ε fun x ↦
        sgmolS ρ ε (fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x)) x *
          fderiv ℝ χ x (EuclideanSpace.single l 1))) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ l, sgdrT M σ₀ ω a l fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x) *
        fderiv ℝ χ x (EuclideanSpace.single l 1))) := by
  have hDo : IsOpen (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set E) :=
    (cube_isDomain (0 : Vec d) 0).1.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨r, hr, hKr, hball⟩ := sgdr_nbhd hχc.isCompact hDo hχD
  have hu : Continuous fun x : E ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x) :=
    (sgrep_inviscidSolution_spec 0 (Pi.single b 1 : Vec d) ω).1.comp (PiLp.continuous_ofLp 2 _)
  have hadm := sgflux_admissible_cutoff M hγ σ₀ hω (hU b) hχ hχc hχD
  refine tendsto_finsetSum _ fun l _ ↦ ?_
  have hdc : Continuous fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdk : HasCompactSupport fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) := hχc.fderiv_apply ℝ _
  have hdt : tsupport (fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ _
  refine sgdr_tendsto hρ hnn hint hsupp hDo (sgdr_T_lin M hγ σ₀ hω a l) (sgdr_T_bound M hγ σ₀ hω a l)
    (hu.mul hdc) ⟨hdk.mul_left, tsupport_mul_subset_right.trans hdt |>.trans hχD, ?_⟩
    (fun ε x ↦ sgmolS ρ ε (fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x)) x *
      fderiv ℝ χ x (EuclideanSpace.single l 1)) ?_ ?_
  · obtain ⟨C, hC⟩ := (hadm.1 l)
    exact ⟨C, by simpa [sgfluxVec] using hC⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    refine ⟨(sgmol_contDiff_sgmolS hρ hsupp hε.1 hu.locallyIntegrable).continuous.mul hdc, hdk.mul_left, fun x hx ↦
      hball ε hε.2.le x (hKr (tsupport_mul_subset_right.trans hdt hx))⟩
  · intro δ hδ
    exact sgdr_conv M hγ σ₀ hω (hU b) hρ hnn hint hsupp hχ hχc hχD l hδ

end IntermittentField
