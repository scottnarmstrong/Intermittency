module

public import IntermittentField.Signed.DR.Abstract
public import IntermittentField.Signed.Flux.Carrier
public import IntermittentField.Signed.Flux.Linear
import IntermittentField.Inviscid.Balance.Flux.Path
import IntermittentField.Inviscid.Balance.Event.Duality
import IntermittentField.Inviscid.Balance.Flux.Mult

/-!
# The flux as a bounded functional of `f ↦ ⟨j_a, f e_l⟩`

`sections/07-inviscid.tex:195-198`, `219-225`. On `Ω₂`, `T_{a,l} f = ⟨j_a, f e_l⟩ = ivbalFlux e_a (f e_l)` is linear
and `H^{s₀}`-bounded on the fields `f ∈ H^{s₀}(ℝ^d)` with compact support in `D` (`sgdr_T_lin`, `sgdr_T_bound`): the
bound is `|⟨1_D ∂u^{ν_n}, 𝐤_0 f⟩| ≤ ‖1_D ∂u^{ν_n}‖_{H^{-s₀}} ‖η 𝐤_0 f‖_{H^{s₀}}` (`ivbal_dual_le`,
the multiplier bound `ivbal_mult` with `η = 1` on `D̄`), uniformly in `n`.
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The functional `f ↦ ⟨j_a, f e_l⟩`, the `l`-th component of `S_ε j_a (x)` at `f = ρ_ε(x - ·)`. -/
@[expose] noncomputable def sgdrT [NeZero d] (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (a l : Fin d) (f : E → ℝ) : ℝ :=
  ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (sgfluxVec fun y ↦ f y • (Pi.single l 1 : Vec d))

/-- The field `f e_l` is admissible when `f ∈ H^{s₀}(ℝ^d)` has compact support in `D`. -/
theorem sgdr_admissible {γ : ℝ} {f : E → ℝ}
    (hf : SgdrAdm (3 * γ / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) f) (l : Fin d) :
    ivbalAdmissible γ (sgfluxVec fun y ↦ f y • (Pi.single l 1 : Vec d)) := by
  obtain ⟨hc, hs, C, hC⟩ := hf
  refine ⟨fun i ↦ ⟨|(if i = l then (1 : ℝ) else 0)| * C, ?_⟩, ?_, ?_⟩
  · simpa [sgfluxVec, Pi.single_apply] using sgpair_hasSobolevNormLE_smul (if i = l then (1 : ℝ) else 0) hC
  · have := hc.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph
    exact this.smul_right
  · refine (tsupport_smul_subset_left _ _).trans ?_
    refine (closure_minimal (t := WithLp.toLp 2 ⁻¹' tsupport f) (fun y hy ↦ subset_tsupport f hy)
      ((isClosed_tsupport f).preimage (PiLp.continuous_toLp 2 _))).trans fun y hy ↦ hs hy

/-- Admissible fields are closed under scalar multiples. -/
theorem sgdr_admissible_smul {γ : ℝ} (c : ℝ) {ψ : Vec d → Vec d} (hψ : ivbalAdmissible γ ψ) :
    ivbalAdmissible γ (fun x ↦ c • ψ x) := by
  refine ⟨fun i ↦ ?_, hψ.2.1.smul_left (f := fun _ ↦ c), (tsupport_smul_subset_right (fun _ ↦ c) ψ).trans hψ.2.2⟩
  obtain ⟨C, hC⟩ := hψ.1 i
  exact ⟨_, by simpa using sgpair_hasSobolevNormLE_smul c hC⟩

/-- The flux is homogeneous on admissible fields. -/
theorem sgdr_flux_smul [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) (c : ℝ)
    {ψ : Vec d → Vec d} (hψ : ivbalAdmissible M.gamma ψ) :
    ivbalFlux M.gamma σ₀ ω ξ (fun x ↦ c • ψ x) = c * ivbalFlux M.gamma σ₀ ω ξ ψ := by
  refine tendsto_nhds_unique ((ivbalFlux_spec M hγ σ₀ hω ξ _).1 (sgdr_admissible_smul c hψ)) ?_
  refine (((ivbalFlux_spec M hγ σ₀ hω ξ ψ).1 hψ).const_mul c).congr fun n ↦ ?_
  simp only [ivbalPair, vecDot, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The flux is linear on admissible fields. -/
theorem sgdr_flux_comb [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) (a b : ℝ)
    {ψ ψ' : Vec d → Vec d} (hψ : ivbalAdmissible M.gamma ψ) (hψ' : ivbalAdmissible M.gamma ψ') :
    ivbalFlux M.gamma σ₀ ω ξ (fun x ↦ a • ψ x + b • ψ' x) =
      a * ivbalFlux M.gamma σ₀ ω ξ ψ + b * ivbalFlux M.gamma σ₀ ω ξ ψ' := by
  rw [sgflux_add_field M hγ σ₀ hω ξ (sgdr_admissible_smul a hψ) (sgdr_admissible_smul b hψ'),
    sgdr_flux_smul M hγ σ₀ hω ξ a hψ, sgdr_flux_smul M hγ σ₀ hω ξ b hψ']

/-- The flux of a finite sum of admissible fields is the sum of the fluxes. -/
theorem sgdr_flux_sum [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d)
    (ψ : Fin d → Vec d → Vec d) (hψ : ∀ l, ivbalAdmissible M.gamma (ψ l)) (S : Finset (Fin d)) :
    ivbalAdmissible M.gamma (fun x ↦ ∑ l ∈ S, ψ l x) ∧
      ivbalFlux M.gamma σ₀ ω ξ (fun x ↦ ∑ l ∈ S, ψ l x) = ∑ l ∈ S, ivbalFlux M.gamma σ₀ ω ξ (ψ l) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : (fun x : Vec d ↦ ∑ l ∈ (∅ : Finset (Fin d)), ψ l x) = fun x ↦ (0 : ℝ) • ψ ⟨0, Nat.pos_of_neZero d⟩ x := by
      funext x; simp
    rw [e]
    exact ⟨sgdr_admissible_smul 0 (hψ _), by
      rw [sgdr_flux_smul M hγ σ₀ hω ξ 0 (hψ ⟨0, Nat.pos_of_neZero d⟩), zero_mul, Finset.sum_empty]⟩
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨sgflux_admissible_add (hψ a) ih.1, by
      rw [sgflux_add_field M hγ σ₀ hω ξ (hψ a) ih.1, ih.2]⟩

/-- `T_{a,l}` is linear on `H^{s₀}` fields with compact support in `D`. -/
theorem sgdr_T_lin [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a l : Fin d)
    (f g : E → ℝ) (hf : SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) f)
    (hg : SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) g) (p q : ℝ) :
    sgdrT M σ₀ ω a l (p • f + q • g) = p * sgdrT M σ₀ ω a l f + q * sgdrT M σ₀ ω a l g := by
  unfold sgdrT
  have := sgdr_flux_comb M hγ σ₀ hω (Pi.single a 1) p q (sgdr_admissible hf l) (sgdr_admissible hg l)
  rw [← this]
  congr 1
  funext x
  simp [sgfluxVec, add_smul, mul_smul]

/-- `T_{a,l}` is bounded by a constant times the `H^{s₀}` norm on `H^{s₀}` fields with compact support in `D`. -/
theorem sgdr_T_bound [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a l : Fin d) :
    ∃ C, ∀ f, SgdrAdm (3 * M.gamma / 4) (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) f → ∀ B,
      HasSobolevNormLE (3 * M.gamma / 4) (fun y : Vec d ↦ f (WithLp.toLp 2 y)) B → |sgdrT M σ₀ ω a l f| ≤ C * B := by
  obtain ⟨A, t, -, hG⟩ := ivbal_G_bound M hγ σ₀ hω (Pi.single a 1)
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure
  obtain ⟨η, hη, hηc, hη1⟩ := ivbal_cutoff_exists hK
  obtain ⟨C1, -, hmul⟩ := ivbal_mult M hγ hω.1 hη hηc
  refine ⟨d * (A * C1), fun f hf B hB ↦ ?_⟩
  have hadm := sgdr_admissible (γ := M.gamma) hf l
  have hdual i : HasSobolevNormLE (3 * M.gamma / 4) (ivbalDual ω (sgfluxVec fun y ↦ f y • (Pi.single l 1 : Vec d)) i)
      (C1 * B) := by
    refine ivflux_hasSobolevNormLE_congr (hmul l i _ B hB) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : WithLp.toLp 2 x ∈ tsupport f
    · have h1 : η x = 1 := hη1 x (subset_closure (hf.2.1 hx))
      simp [ivbalDual, sgfluxVec, matVecMul, matTranspose, Pi.single_apply, h1]
    · have := image_eq_zero_of_notMem_tsupport hx
      simp [ivbalDual, sgfluxVec, matVecMul, matTranspose, this]
  have hn n : |ivbalPair σ₀ ω (Pi.single a 1) n (sgfluxVec fun y ↦ f y • (Pi.single l 1 : Vec d))| ≤
      d * (A * C1 * B) := by
    rw [ivbal_pair_eq σ₀ ω _ n _ (fun i ↦ ivflux_memLp (hG n i).1) fun i ↦ ivflux_memLp (hdual i)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin d, A * (C1 * B) :=
          Finset.sum_le_sum fun i _ ↦ ivbal_dual_le (hG n i).1 (hdual i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have := ((ivbalFlux_spec M hγ σ₀ hω (Pi.single a 1) _).1 hadm).abs
  exact (le_of_tendsto' this hn).trans_eq (by ring)

end IntermittentField
