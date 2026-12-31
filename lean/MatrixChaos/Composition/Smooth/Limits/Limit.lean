module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The limit of an `L^q`-Cauchy family of random fields

Generalizing `Composition/Jacobian/Limit.lean`: for jointly measurable random fields `J i`
(`i` an admissible index of small size), uniformly `L^q`-Cauchy for every `q ≥ 2` and uniformly in the
point, one subsequence converges almost surely at every point; its jointly measurable limit `L` is
the `L^p` limit, for every finite `p`, along every family of admissible indices of vanishing size
(Fatou).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
  {ι : Type*} {Q : ι → Prop} {μ : ι → ℝ} {J : ι → Ω → EuclideanSpace ℝ (Fin d) → H}

omit [IsProbabilityMeasure P] in
private theorem exists_ae_limit_of_cauchy
    (hJ : ∀ i, StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => J i p.1 p.2)
    (hseq : ∃ ξ : ℕ → ι, (∀ n, Q (ξ n)) ∧ Tendsto (fun n => μ (ξ n)) atTop (𝓝 0))
    (hcau : ∀ q : ℕ, 2 ≤ q → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i j, Q i → Q j → μ i ≤ δ → μ j ≤ δ →
      ∀ x, eLpNorm (fun ω => J i ω x - J j ω x) q P ≤ ENNReal.ofReal ε) :
    ∃ (ρ : ℕ → ι) (L : Ω → EuclideanSpace ℝ (Fin d) → H),
      (∀ n, Q (ρ n)) ∧ Tendsto (fun n => μ (ρ n)) atTop (𝓝 0) ∧
      StronglyMeasurable (Function.uncurry L) ∧ ∀ x, ∀ᵐ ω ∂P,
        Tendsto (fun n => J (ρ n) ω x) atTop (𝓝 (L ω x)) := by
  obtain ⟨ξ, hξ, hξmesh⟩ := hseq
  let β (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hβ (n : ℕ) : 0 < β n := ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) n
  have hβtop (n : ℕ) : β n ≠ ⊤ := by simp [β, ENNReal.pow_eq_top_iff]
  have hε (n : ℕ) : 0 < (β n).toReal / 2 :=
    div_pos (ENNReal.toReal_pos (hβ n).ne' (hβtop n)) two_pos
  choose δ hδ hC using fun n => hcau 2 le_rfl _ (hε n)
  choose M hM using fun n => eventually_atTop.1 (hξmesh.eventually_le_const (hδ n))
  let σ (n : ℕ) := n + (Finset.range (n + 1)).sup M
  have hσ (k n : ℕ) (hkn : k ≤ n) : M k ≤ σ n :=
    (Finset.le_sup (f := M) (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).trans (Nat.le_add_left _ _)
  let ρ := ξ ∘ σ
  have hρmesh : Tendsto (fun n => μ (ρ n)) atTop (𝓝 0) :=
    hξmesh.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id)
  let L (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := limUnder atTop (fun n => J (ρ n) ω x)
  refine ⟨ρ, L, fun n => hξ (σ n), hρmesh,
    StronglyMeasurable.limUnder (l := atTop) fun n => hJ (ρ n), fun x => ?_⟩
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := P) (p := 2) (B := β)
    (f := fun n ω => J (ρ n) ω x)
    (fun n => ((hJ (ρ n)).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    one_le_two (by simpa only [β, ENNReal.tsum_geometric_two] using ENNReal.ofNat_ne_top)
    (fun N n m hn hm => ?_)
  · filter_upwards [hae] with ω hω
    obtain ⟨z, hz⟩ := hω
    dsimp only [L]
    rwa [hz.limUnder_eq]
  · have key₂ : eLpNorm (fun ω => J (ρ n) ω x - J (ρ m) ω x) 2 P ≤
        ENNReal.ofReal ((β N).toReal / 2) := by
      exact_mod_cast hC N (ρ n) (ρ m) (hξ (σ n)) (hξ (σ m))
        (hM N (σ n) (hσ N n hn)) (hM N (σ m) (hσ N m hm)) x
    exact key₂.trans_lt ((ENNReal.ofReal_lt_iff_lt_toReal (hε N).le (hβtop N)).2
      (half_lt_self (ENNReal.toReal_pos (hβ N).ne' (hβtop N))))

/-- **The limit of an `L^q`-Cauchy family of random fields**: a jointly measurable field `L`, which at
each point is in every finite `L^p` and is the `L^p` limit of `J (π n)` along every family of admissible
indices of vanishing size. -/
theorem exists_limit_of_cauchy
    (hJ : ∀ i, StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => J i p.1 p.2)
    (hmem : ∀ i, Q i → ∀ (x : EuclideanSpace ℝ (Fin d)) (q : ℕ), 2 ≤ q →
      MemLp (fun ω => J i ω x) q P)
    (hseq : ∃ ξ : ℕ → ι, (∀ n, Q (ξ n)) ∧ Tendsto (fun n => μ (ξ n)) atTop (𝓝 0))
    (hcau : ∀ q : ℕ, 2 ≤ q → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i j, Q i → Q j → μ i ≤ δ → μ j ≤ δ →
      ∀ x, eLpNorm (fun ω => J i ω x - J j ω x) q P ≤ ENNReal.ofReal ε) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin d) → H, StronglyMeasurable (Function.uncurry L) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞), p ≠ ⊤ → MemLp (fun ω => L ω x) p P ∧
        ∀ {κ : Type*} (l : Filter κ) (π : κ → ι), (∀ᶠ n in l, Q (π n)) →
          Tendsto (fun n => μ (π n)) l (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => J (π n) ω x - L ω x) p P) l (𝓝 0) := by
  obtain ⟨ρ, L, hρ, hρmesh, hL, hae⟩ := exists_ae_limit_of_cauchy hJ hseq hcau
  refine ⟨L, hL, fun x p hp => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hp
  let q := max n 2
  have hq : 2 ≤ q := le_max_right _ _
  have hpq : p ≤ (q : ℝ≥0∞) := hn.le.trans (by exact_mod_cast le_max_left n 2)
  have hJm (ν : ι) : AEStronglyMeasurable (fun ω => J ν ω x) P :=
    ((hJ ν).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hLm : AEStronglyMeasurable (fun ω => L ω x) P :=
    (hL.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > (0 : ℝ), ∀ π : ι, Q π → μ π ≤ δ →
        eLpNorm (fun ω => J π ω x - L ω x) q P ≤ ENNReal.ofReal ε := by
    obtain ⟨δ, hδ, hC⟩ := hcau q hq ε hε
    refine ⟨δ, hδ, fun π hπ hm => ?_⟩
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun n => J π ω x - J (ρ n) ω x) atTop (𝓝 (J π ω x - L ω x)) :=
      (hae x).mono fun ω hω => tendsto_const_nhds.sub hω
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hJm π).sub (hJm (ρ n))) _
      ((hJm π).sub hLm) hpt).trans (liminf_le_of_frequently_le' ?_)
    exact ((hρmesh.eventually_le_const hδ).mono fun n hn => hC π (ρ n) hπ (hρ n) hm hn x).frequently
  constructor
  · obtain ⟨δ, hδ, hδ'⟩ := hclose 1 one_pos
    obtain ⟨n, hn⟩ := (hρmesh.eventually_le_const hδ).exists
    have hd : MemLp (fun ω => J (ρ n) ω x - L ω x) q P :=
      (hδ' (ρ n) (hρ n) hn).trans_lt ENNReal.ofReal_lt_top
    exact (((hmem (ρ n) (hρ n) x q hq).sub hd).ae_eq
      (ae_of_all _ fun ω => sub_sub_cancel _ _)).mono_exponent hpq
  · intro κ l π hπ hmesh
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have he' : (0 : ℝ) < e := NNReal.coe_pos.2 (ENNReal.coe_pos.1 he)
    obtain ⟨δ, hδ, hC⟩ := hclose e he'
    filter_upwards [hπ, hmesh.eventually_le_const hδ] with n hn hnδ
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans
      ((hC (π n) hn hnδ).trans (by simpa only [ENNReal.ofReal_coe_nnreal] using heε.le))

end MatrixChaos
