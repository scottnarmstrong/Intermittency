module

public import MatrixChaos.Composition.L2.Limit
import MatrixChaos.Composition.Jacobian.Cauchy
import MatrixChaos.Composition.Jacobian.Difference
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The limit of the Euler Jacobians

One subsequence of uniform grids works for almost sure convergence at every fixed starting
point. Its pointwise limit is jointly measurable, and Fatou's lemma transfers the uniform
Cauchy estimates to this limit along arbitrary partitions of vanishing mesh.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ s t : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

private theorem flowJacobian_exists_ae_limit (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) :
    ∃ (ρ : ℕ → List ℝ≥0)
      (L : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ n, IsFlowPartition s t (ρ n)) ∧ Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (𝓝 0) ∧
      Measurable (Function.uncurry L) ∧ ∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun n => fderiv ℝ (flowEuler V b (ρ n) ω) x) atTop (𝓝 (L ω x)) := by
  let β (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hβ (n : ℕ) : 0 < β n := ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) n
  have hβtop (n : ℕ) : β n ≠ ⊤ := by simp [β, ENNReal.pow_eq_top_iff]
  have hε (n : ℕ) : 0 < (β n).toReal / 2 :=
    div_pos (ENNReal.toReal_pos (hβ n).ne' (hβtop n)) two_pos
  choose δ hδ hC using fun n => flowDriver_jacobian_cauchy h hκ hb hs hst ht (q := 2) le_rfl (hε n)
  let ξ (n : ℕ) := gridOn s t (n + 1)
  have hξ (n : ℕ) : IsFlowPartition s t (ξ n) := isFlowPartition_gridOn hst n.succ_pos
  have hξmesh := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  choose M hM using fun n => eventually_atTop.1 (hξmesh.eventually_le_const (hδ n))
  let σ (n : ℕ) := n + (Finset.range (n + 1)).sup M
  have hσ (k n : ℕ) (hkn : k ≤ n) : M k ≤ σ n :=
    (Finset.le_sup (f := M) (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).trans (Nat.le_add_left _ _)
  let ρ := ξ ∘ σ
  have hρmesh : Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (𝓝 0) :=
    hξmesh.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id)
  let F (n : ℕ) (p : Ω × EuclideanSpace ℝ (Fin d)) := fderiv ℝ (flowEuler V b (ρ n) p.1) p.2
  have hF (n : ℕ) : Measurable (F n) := h.measurable_fderiv_flowEuler (ρ n)
  let L (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := limUnder atTop (fun n => F n (ω, x))
  refine ⟨ρ, L, fun n => hξ (σ n), hρmesh,
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hF n).stronglyMeasurable).measurable,
    fun x => ?_⟩
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := P) (p := 2) (B := β)
    (f := fun n ω => F n (ω, x))
    (fun n => ((hF n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    one_le_two (by simpa only [β, ENNReal.tsum_geometric_two] using ENNReal.ofNat_ne_top)
    (fun N n m hn hm => ?_)
  · filter_upwards [hae] with ω hω
    obtain ⟨z, hz⟩ := hω
    change Tendsto (fun n => F n (ω, x)) atTop (𝓝 (L ω x))
    dsimp only [L]
    rwa [hz.limUnder_eq]
  · have key := hC N (ρ n) (ρ m) (hξ (σ n)) (hξ (σ m))
      (hM N (σ n) (hσ N n hn)) (hM N (σ m) (hσ N m hm)) x
    have key₂ : eLpNorm (fun ω => F n (ω, x) - F m (ω, x)) 2 P ≤
        ENNReal.ofReal ((β N).toReal / 2) := by
      exact_mod_cast key
    exact key₂.trans_lt ((ENNReal.ofReal_lt_iff_lt_toReal (hε N).le (hβtop N)).2
      (half_lt_self (ENNReal.toReal_pos (hβ N).ne' (hβtop N))))

/-- A jointly measurable limit of the Euler Jacobians, common to every sequence
of partitions with mesh tending to zero. At each starting point the convergence holds in
every finite `L^p`. -/
theorem flowDriver_jacobian_limit (h : IsFlowDriver P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      Measurable (Function.uncurry L) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞), p ≠ ⊤ → MemLp (fun ω => L ω x) p P ∧
        ∀ {ι : Type*} (l : Filter ι) (π : ι → List ℝ≥0), (∀ᶠ n in l, IsFlowPartition s t (π n)) →
          Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => fderiv ℝ (flowEuler V b (π n) ω) x - L ω x) p P)
            l (𝓝 0) := by
  obtain ⟨ρ, L, hρ, hρmesh, hL, hae⟩ := flowJacobian_exists_ae_limit h hκ hb hs hst ht
  refine ⟨L, hL, fun x p hp => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hp
  let q := max n 2
  have hq : 2 ≤ q := le_max_right _ _
  have hpq : p ≤ (q : ℝ≥0∞) := hn.le.trans (by exact_mod_cast le_max_left n 2)
  let J (ν : List ℝ≥0) (ω : Ω) := fderiv ℝ (flowEuler V b ν ω) x
  have hJ (ν : List ℝ≥0) : AEStronglyMeasurable (J ν) P :=
    ((h.measurable_fderiv_flowEuler ν).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hLm : AEStronglyMeasurable (fun ω => L ω x) P :=
    (hL.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > (0 : ℝ), ∀ π : List ℝ≥0, IsFlowPartition s t π → (mesh π : ℝ) ≤ δ →
        eLpNorm (fun ω => J π ω - L ω x) q P ≤ ENNReal.ofReal ε := by
    obtain ⟨δ, hδ, hC⟩ := flowDriver_jacobian_cauchy h hκ hb hs hst ht hq hε
    refine ⟨δ, hδ, fun π hπ hm => ?_⟩
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun n => J π ω - J (ρ n) ω) atTop (𝓝 (J π ω - L ω x)) :=
      (hae x).mono fun ω hω => tendsto_const_nhds.sub hω
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hJ π).sub (hJ (ρ n))) _
      ((hJ π).sub hLm) hpt).trans (liminf_le_of_frequently_le' ?_)
    exact ((hρmesh.eventually_le_const hδ).mono fun n hn => hC π (ρ n) hπ (hρ n) hm hn x).frequently
  constructor
  · obtain ⟨δ, hδ, hδ'⟩ := hclose 1 one_pos
    obtain ⟨n, hn⟩ := (hρmesh.eventually_le_const hδ).exists
    have hd : MemLp (fun ω => J (ρ n) ω - L ω x) q P :=
      (hδ' (ρ n) (hρ n) hn).trans_lt ENNReal.ofReal_lt_top
    exact (((h.memLp_fderiv_flowEuler hκ hb hs ht (hρ n) hq x).sub hd).ae_eq
      (ae_of_all _ fun ω => sub_sub_cancel _ _)).mono_exponent hpq
  · intro ι l π hπ hmesh
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have he' : (0 : ℝ) < e := NNReal.coe_pos.2 (ENNReal.coe_pos.1 he)
    obtain ⟨δ, hδ, hC⟩ := hclose e he'
    filter_upwards [hπ, hmesh.eventually_le_const hδ] with n hn hnδ
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans
      ((hC (π n) hn hnδ).trans (by simpa only [ENNReal.ofReal_coe_nnreal] using heε.le))

end MatrixChaos
