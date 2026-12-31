module

public import IntermittentField.Inviscid.Balance.Flux.Cauchy
public import IntermittentField.Inviscid.Balance.Flux.Mult
import IntermittentField.Inviscid.Negative.Reg.Carrier
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence and uniqueness of the flux `j_ξ` (Lemma 7.3, (e.inv.flux))

`sections/07-inviscid.tex:190-194`. `ivbalG σ₀ ω ξ n i = 𝟙_D ∂_i u^{ν_n}_0[ξ]` is bounded in `H^{-s₀}` with summable
increments on `Ω₂` (`ivbal_G_bound`); the pairing `ivbalPair n ψ = Σ_i ∫ 𝟙_D ∂_i u^{ν_n} (𝐤_0ᵗψ)_i` (`ivbal_pair_eq`),
where `𝐤_0ᵗψ ∈ H^{s₀}` for admissible `ψ` (`ivbal_dual_admissible`, the multiplier bound), converges (`ivbal_flux`,
existence and uniqueness of the functional `j_ξ` of `IsBalanceFlux`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- `𝟙_D ∂_i u^{ν_n}_0[ξ]`. -/
@[expose] noncomputable def ivbalG (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (n : ℕ) (i : Fin d) :
    Vec d → ℝ :=
  Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω ξ x i

/-- `(𝐤_0ᵗ φ)_i`, the `i`-th component of the field paired with `∇u` in `ivbalPair`. -/
@[expose] noncomputable def ivbalDual (ω : ℤ → ShellField d) (φ : Vec d → Vec d) (i : Fin d) (x : Vec d) : ℝ :=
  matVecMul (matTranspose (coeffField 0 0 ω x)) (φ x) i

/-- `𝟙_D ∂_i u^{ν_n} = 𝟙_D ∂_i (u^{ν_n} - ℓ_ξ) + ξ_i 𝟙_D`. -/
theorem ivbalG_eq (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (n : ℕ) (i : Fin d) (x : Vec d) :
    ivbalG σ₀ ω ξ n i x = ivbalF σ₀ ω ξ n i x + Set.indicator D (fun _ ↦ ξ i) x := by
  by_cases hx : x ∈ D <;> simp [ivbalG, ivbalF, Set.indicator_of_mem, hx]

private def ivbalBdd (s : ℝ) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) : Prop :=
  ∃ A, ∀ n i, HasSobolevNormLE (-s) (ivbalF σ₀ ω ξ n i) A

private theorem ivbalBdd_comb {s : ℝ} {σ₀ : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {ξ η : Vec d}
    (hξ : ivbalBdd s σ₀ ω ξ) (hη : ivbalBdd s σ₀ ω η) (c c' : ℝ) : ivbalBdd s σ₀ ω (c • ξ + c' • η) := by
  obtain ⟨A, hA⟩ := hξ
  obtain ⟨A', hA'⟩ := hη
  exact ⟨|c| * A + |c'| * A', fun n i ↦ ivflux_hasSobolevNormLE_congr
    (ivreg_hasSobolevNormLE_lin c c' (hA n i) (hA' n i)) (ivbalF_comb σ₀ ω c c' ξ η n i).symm⟩

/-- **Uniform bound and summable increments of `𝟙_D ∂_i u^{ν_n}`** in `H^{-s₀}` (07:206-217). -/
theorem ivbal_G_bound (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) :
    ∃ (A : ℝ) (t : ℕ → ℝ), Summable t ∧ ∀ n i, HasSobolevNormLE (-(3 * M.gamma / 4)) (ivbalG σ₀ ω ξ n i) A ∧
      HasSobolevNormLE (-(3 * M.gamma / 4)) (fun x ↦ ivbalG σ₀ ω ξ n i x - ivbalG σ₀ ω ξ (n + 1) i x) (t n) := by
  have hγ1 : M.gamma ≤ 1 := by linarith [hγ.2]
  obtain ⟨A, hA⟩ := ivbal_basis_induction (P := ivbalBdd (3 * M.gamma / 4) σ₀ ω)
    (fun c c' _ _ h h' ↦ ivbalBdd_comb h h' c c') (fun a ↦ ivbal_negative_bound M hγ.1 hγ1 σ₀ hω a) ξ
  obtain ⟨t, -, ht, -, hd, -⟩ := ivbal_increments M hγ.1 hγ1 σ₀ hω ξ
  have hmem : MemLp (Set.indicator D fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 (cube_isDomain (0 : Vec d) 0).1.measurableSet 1
      (Or.inr (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne)
  obtain ⟨C1, hC1⟩ := ivflux_hasSobolevNormLE_of_memLp (s := -(3 * M.gamma / 4)) (by linarith [hγ.1]) hmem
  have hC10 := ivflux_bound_nonneg hC1
  refine ⟨|1| * A + (∑ j, |ξ j|) * C1, t, ht, fun n i ↦ ⟨?_, ivflux_hasSobolevNormLE_congr (hd n i)
    (Filter.Eventually.of_forall fun x ↦ by simp [ivbalG_eq])⟩⟩
  refine ivreg_hasSobolevNormLE_le (ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_lin 1 (ξ i)
    (hA n i) hC1) (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ D <;> simp [ivbalG_eq, hx])) ?_
  gcongr
  exact Finset.single_le_sum (f := fun j ↦ |ξ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- **The pairing as a sum of `H^{-s₀}`–`H^{s₀}` pairings** (07:190-194): if `𝐤_0ᵗφ` and the `𝟙_D ∂_i u^{ν_n}` are in `L²`,
then `∫_D (𝐤_0 ∇u^{ν_n}) · φ = Σ_i ∫ 𝟙_D ∂_i u^{ν_n} (𝐤_0ᵗφ)_i`. -/
theorem ivbal_pair_eq (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (n : ℕ) (φ : Vec d → Vec d)
    (hG : ∀ i, MemLp (ivbalG σ₀ ω ξ n i) 2 volume) (hg : ∀ i, MemLp (ivbalDual ω φ i) 2 volume) :
    ivbalPair σ₀ ω ξ n φ = ∑ i, ∫ x, ivbalG σ₀ ω ξ n i x * ivbalDual ω φ i x := by
  have hD := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hpt : ∀ x ∈ D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) (φ x) =
      ∑ i, ivbalG σ₀ ω ξ n i x * ivbalDual ω φ i x := by
    intro x hx
    rw [← vecDot_matVecMul_transpose]
    simp [vecDot, ivbalG, ivbalDual, Set.indicator_of_mem hx]
  have hint i : Integrable (fun x ↦ ivbalG σ₀ ω ξ n i x * ivbalDual ω φ i x) volume :=
    (hG i).integrable_mul (hg i)
  unfold ivbalPair
  rw [setIntegral_congr_fun hD hpt, ← integral_finsetSum _ fun i _ ↦ hint i]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [ivbalG, Set.indicator_of_notMem hx]

omit [NeZero d] in
/-- A smooth compactly supported cutoff equal to one on a compact set. -/
theorem ivbal_cutoff_exists {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ η : Vec d → ℝ, ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ ∀ x ∈ K, η x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
  obtain ⟨f, hf, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) (E := Vec d)
    Metric.isOpen_ball hK.isClosed hR
  refine ⟨f, hf, HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) R) fun x hx ↦ ?_,
    fun x hx ↦ (hone x).1 hx⟩
  by_contra h
  have : x ∈ Function.support f := h
  rw [hsupp] at this
  exact hx (Metric.ball_subset_closedBall this)

omit [NeZero d] in
/-- For an admissible `ψ` (`H^{s₀}` components with compact support), `𝐤_0ᵗψ ∈ H^{s₀}` (the multiplier bound). -/
theorem ivbal_dual_admissible (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) {ψ : Vec d → Vec d} (hψ : ivbalAdmissible M.gamma ψ) (i : Fin d) :
    ∃ C, HasSobolevNormLE (3 * M.gamma / 4) (ivbalDual ω ψ i) C := by
  obtain ⟨hs, hc, -⟩ := hψ
  obtain ⟨η, hη, hηc, hη1⟩ := ivbal_cutoff_exists hc
  obtain ⟨C, -, hmul⟩ := ivbal_mult M hγ hω hη hηc
  choose B hB using hs
  have hx (x : Vec d) : ivbalDual ω ψ i x = ∑ j, η x * coeffField 0 0 ω x j i * ψ x j := by
    unfold ivbalDual
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ tsupport ψ
    · simp [matTranspose, hη1 x hx]
    · simp [matTranspose, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨∑ j, C * B j, ?_⟩
  rw [show ivbalDual ω ψ i = fun x ↦ ∑ j, η x * coeffField 0 0 ω x j i * ψ x j from funext hx]
  exact ivflux_hasSobolevNormLE_sum Finset.univ fun j _ ↦ hmul j i _ _ (hB j)

/-- **The flux `j_ξ` exists and is unique** (07:190-194, (e.inv.flux)): on `Ω₂`, for every slope `ξ`, the pairings
`ivbalPair n ψ` converge for every admissible `ψ`, so `IsBalanceFlux` has exactly one solution. -/
theorem ivbal_flux (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) :
    ∃! j, IsBalanceFlux M.gamma σ₀ ω ξ j := by
  classical
  obtain ⟨A, t, ht, hGb⟩ := ivbal_G_bound M hγ σ₀ hω ξ
  have hconv (ψ : Vec d → Vec d) (hψ : ivbalAdmissible M.gamma ψ) :
      ∃ L, Tendsto (fun n ↦ ivbalPair σ₀ ω ξ n ψ) atTop (𝓝 L) := by
    have hi i : ∃ L, Tendsto (fun n ↦ ∫ x, ivbalG σ₀ ω ξ n i x * ivbalDual ω ψ i x) atTop (𝓝 L) := by
      obtain ⟨C, hC⟩ := ivbal_dual_admissible M hγ hω.1 hψ i
      exact ivflux_tendsto_pairing hC (fun n ↦ (hGb n i).1) (fun n ↦ (hGb n i).2) ht
    choose L hL using hi
    refine ⟨∑ i, L i, ?_⟩
    have hd i := (ivbal_dual_admissible M hγ hω.1 hψ i).choose_spec
    refine (tendsto_finsetSum _ fun i _ ↦ hL i).congr fun n ↦ ?_
    exact (ivbal_pair_eq σ₀ ω ξ n ψ (fun i ↦ ivflux_memLp (hGb n i).1) fun i ↦ ivflux_memLp (hd i)).symm
  refine ⟨fun ψ ↦ if h : ivbalAdmissible M.gamma ψ then (hconv ψ h).choose else 0, fun ψ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · simpa [h] using (hconv ψ h).choose_spec
  · simp [h]
  · intro j hj
    funext ψ
    by_cases h : ivbalAdmissible M.gamma ψ
    · simp only [h, dite_true]
      exact tendsto_nhds_unique ((hj ψ).1 h) (hconv ψ h).choose_spec
    · simp [h, (hj ψ).2 h]

end IntermittentField
