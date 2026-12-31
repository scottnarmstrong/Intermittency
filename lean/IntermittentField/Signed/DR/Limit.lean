module

public import IntermittentField.Signed.DR.Pair
import IntermittentField.Signed.Flux.Mollifier
import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Signed.Rep.Linear
import IntermittentField.Inviscid.Balance.Viscous

/-!
# The ε-limit of (e.A.DR)

`sections/01-statements.tex:192-204`, `sections/07-inviscid.tex:219-225`. On `Ω₂`, with `j_a` any function agreeing
with the flux `ivbalFlux e_a` on admissible fields, `u_c = u⁰_0[e_c]`, `S_ε j_a(x)_l = ⟨j_a, ρ_ε(x - ·) e_l⟩` and
`comm ε a x = S_ε j_a(x) - 𝐤_0(x) ∇S_ε u_a(x)`, for `χ ∈ C_c^∞(D)`
`½ ∫_D χ (comm_a · ∇S_ε u_b + comm_b · ∇S_ε u_a) → -½(j_a(u_b∇χ) + j_b(u_a∇χ))`.
The `𝐤_0`-terms cancel because `𝐤_0` is skew (`ivbal_stream_skew`); the rest is `sgdr_ibp` and `sgdr_pair_tendsto`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- The `𝐤_0`-terms of the commutator cancel in the symmetric sum. -/
theorem sgdr_skew_cancel (ω : ℤ → ShellField d) (x : Vec d) (p q : Vec d) :
    ((coeffField 0 0 ω x) *ᵥ p) ⬝ᵥ q + ((coeffField 0 0 ω x) *ᵥ q) ⬝ᵥ p = 0 := by
  have h := ivbal_stream_skew ω x
  have h' : (coeffField 0 0 ω x).transpose = -coeffField 0 0 ω x := by simpa [matTranspose] using h
  have e : ((coeffField 0 0 ω x) *ᵥ p) ⬝ᵥ q = p ⬝ᵥ ((coeffField 0 0 ω x).transpose *ᵥ q) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e, h', Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm (coeffField 0 0 ω x *ᵥ q) p, neg_add_cancel]

/-- **The second limit of (e.A.DR)** (07:219-225): on `Ω₂`, for every mollifier `ρ`, `χ ∈ C_c^∞(D)` and `a, b`, with
`j` agreeing with the flux `ivbalFlux e_c` on admissible fields,
`½ ∫_D χ (comm_a · ∇S_ε u_b + comm_b · ∇S_ε u_a) → -½(j_a(u_b∇χ) + j_b(u_a∇χ))` as `ε ↓ 0`. -/
theorem sgdr_limit (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (hU : ∀ c : Fin d, ∃! u, IsInviscidLimit 0 (Pi.single c 1) ω u)
    (j : Fin d → (E → Vec d) → ℝ)
    (hj : ∀ c ψ, ivbalAdmissible M.gamma (sgfluxVec ψ) → j c ψ = ivbalFlux M.gamma σ₀ ω (Pi.single c 1) (sgfluxVec ψ))
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (heven : ∀ x, ρ (-x) = ρ x) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x, ρ x = 1) (hsupp : tsupport ρ ⊆ ball 0 1) {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) (a b : Fin d) :
    Tendsto (fun ε : ℝ ↦ (1 / 2) * ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0,
        χ x * ((fun l ↦ j a (fun y ↦ (ε⁻¹ ^ d * ρ (ε⁻¹ • (x - y))) • (Pi.single l 1 : Vec d)) -
            ((coeffField 0 0 ω : CoeffField d) (WithLp.ofLp x) *ᵥ fun l ↦
              fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)) x
                (EuclideanSpace.single l 1)) l) ⬝ᵥ
            (fun l ↦ fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x)) x
              (EuclideanSpace.single l 1)) +
          (fun l ↦ j b (fun y ↦ (ε⁻¹ ^ d * ρ (ε⁻¹ • (x - y))) • (Pi.single l 1 : Vec d)) -
            ((coeffField 0 0 ω : CoeffField d) (WithLp.ofLp x) *ᵥ fun l ↦
              fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x)) x
                (EuclideanSpace.single l 1)) l) ⬝ᵥ
            (fun l ↦ fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)) x
              (EuclideanSpace.single l 1))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(1 / 2) * (j a (fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x) •
          fun l ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) +
        j b (fun x ↦ inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x) •
          fun l ↦ fderiv ℝ χ x (EuclideanSpace.single l 1))))) := by
  have hDo : IsOpen (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set E) :=
    (cube_isDomain (0 : Vec d) 0).1.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨r, hr, hKr, hball⟩ := sgdr_nbhd hχc.isCompact hDo hχD
  have hum c : Continuous fun x : E ↦ inviscidSolution 0 (Pi.single c 1) ω (WithLp.ofLp x) :=
    (sgrep_inviscidSolution_spec 0 (Pi.single c 1 : Vec d) ω).1.comp (PiLp.continuous_ofLp 2 _)
  have hadm c := sgflux_admissible_cutoff M hγ σ₀ hω (hU c) hχ hχc hχD
  have hdc l : Continuous fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdk l : HasCompactSupport fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) := hχc.fderiv_apply ℝ _
  have hdt l : tsupport (fun x : E ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ _
  -- the right side as sums of `sgdrT`
  have hrhs c e : j c (fun x ↦ inviscidSolution 0 (Pi.single e 1) ω (WithLp.ofLp x) •
      fun l ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) =
      ∑ l, sgdrT M σ₀ ω c l fun x ↦ inviscidSolution 0 (Pi.single e 1) ω (WithLp.ofLp x) *
        fderiv ℝ χ x (EuclideanSpace.single l 1) := by
    have hl l : SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) fun x : E ↦
        inviscidSolution 0 (Pi.single e 1) ω (WithLp.ofLp x) * fderiv ℝ χ x (EuclideanSpace.single l 1) := by
      refine ⟨(hdk l).mul_left, tsupport_mul_subset_right.trans ((hdt l).trans hχD), ?_⟩
      obtain ⟨C, hC⟩ := (hadm e).1 l
      exact ⟨C, by simpa [sgfluxVec] using hC⟩
    have := sgdr_T_sum M hγ σ₀ hω c _ hl
    rw [this.2, hj c _ ?_]
    · rfl
    · exact this.1
  rw [hrhs a b, hrhs b a]
  have hA := sgdr_pair_tendsto M hγ σ₀ hω hU hρ hnn hint hsupp hχ hχc hχD a b
  have hB := sgdr_pair_tendsto M hγ σ₀ hω hU hρ hnn hint hsupp hχ hχc hχD b a
  refine ((hA.add hB).const_mul (-(1 / 2))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr, sgflux_admissible_mollifier hγ.1 hρ hsupp hχc.isCompact hχD] with ε hε hadmε
  have hε0 : 0 < ε := hε.1
  have hT c l : SgmolBounded (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) (sgdrT M σ₀ ω c l) :=
    sgdr_bounded (sgdr_T_lin M hγ σ₀ hω c l) (sgdr_T_bound M hγ σ₀ hω c l)
  obtain ⟨hIa, hEa⟩ := sgdr_ibp hρ heven hsupp (hT a) (fun f hf ↦ sgdr_T_div_free M hγ σ₀ hω a hf) hε0
    isOpen_thickening (hball ε hε.2.le) hχ hχc hKr (hum b)
  obtain ⟨hIb, hEb⟩ := sgdr_ibp hρ heven hsupp (hT b) (fun f hf ↦ sgdr_T_div_free M hγ σ₀ hω b hf) hε0
    isOpen_thickening (hball ε hε.2.le) hχ hχc hKr (hum a)
  have hsum := integral_add hIa hIb
  rw [hEa, hEb] at hsum
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [show ∀ p q : ℝ, -(1 / 2) * (p + q) = 1 / 2 * (-p + -q) from fun p q ↦ by ring, ← hsum]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport χ
    · have hjA c l : j c (fun y ↦ (ε⁻¹ ^ d * ρ (ε⁻¹ • (x - y))) • (Pi.single l 1 : Vec d)) =
          sgdrT M σ₀ ω c l (fun y ↦ sgmolRho ρ ε (x - y)) := hj c _ (hadmε x hx l)
      simp only [hjA]
      have hs := sgdr_skew_cancel ω (WithLp.ofLp x)
        (fun l ↦ fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)) x
          (EuclideanSpace.single l 1))
        (fun l ↦ fderiv ℝ (sgmolS ρ ε fun x ↦ inviscidSolution 0 (Pi.single b 1) ω (WithLp.ofLp x)) x
          (EuclideanSpace.single l 1))
      simp only [dotProduct, sub_mul, Finset.sum_sub_distrib] at hs ⊢
      linear_combination (χ x) * hs
    · have : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  · intro x hx
    have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχD h)
    simp [this]

end IntermittentField
