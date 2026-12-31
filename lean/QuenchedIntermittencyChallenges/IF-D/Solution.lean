module
public import QuenchedIntermittencyChallenges.«IF-D».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
import IntermittentField.Frozen.tendsto_moments_translated
import IntermittentField.Frozen.tendsto_moments_translated_inviscid
import IntermittentField.Frozen.tendsto_moments_hierarchical
import IntermittentField.Frozen.tendsto_moments_hierarchical_inviscid
import IntermittentField.Frozen.tendsto_moments_fusion
import IntermittentField.Frozen.tendsto_moments_fusion_inviscid
import IntermittentField.Frozen.tendsto_dissipation_equipartition
import IntermittentField.Frozen.tendsto_dissipation_equipartition_inviscid
import IntermittentField.Frozen.tendsto_dissipation_pair
import IntermittentField.Frozen.tendsto_dissipation_pair_inviscid
import IntermittentField.Frozen.tendsto_isotropy
import IntermittentField.Frozen.tendsto_isotropy_inviscid
import IntermittentField.Frozen.tendsto_isotropy_sectors
import IntermittentField.Frozen.tendsto_isotropy_sectors_inviscid
import IntermittentField.Frozen.tendsto_separations
import IntermittentField.Frozen.tendsto_separations_inviscid
import IntermittentField.Frozen.tendsto_cellAvg_L2
import IntermittentField.Frozen.tendsto_cellAvg_L2_inviscid
import IntermittentField.Frozen.variance_cellAvg_le
import IntermittentField.Frozen.variance_cellAvg_le_inviscid
import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Frozen.tendsto_cells_translated_inviscid
import IntermittentField.Frozen.tendsto_cells_hierarchical
import IntermittentField.Frozen.tendsto_cells_hierarchical_inviscid
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.SamplingTree_exists_isSamplingLaw
import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Corollaries.Separated.Count
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Hierarchical.Ref
public import QuenchedIntermittencyChallenges.«IF-D».Lemmas

/-! # Solution for *The intermittent field*, Corollaries 3.4(a) and 3.5–3.8

Transport the compact observables to the viscous and inviscid results. Cofinal refinements recover the mixed-viscosity
limits of the paper. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace IFD

open Bridge
open Algsuperdiff.Section3 (ABKModel)
open Algsuperdiff.Frozen.Assumptions (ShellField)

attribute [-instance] Homogenization.instMeasurableSpaceVec

/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ]. -/
theorem exists_isShellModel : type_of% @exists_isShellModel_proof := @exists_isShellModel_proof

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells : type_of% @ae_summable_shells_proof := @ae_summable_shells_proof

/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed : type_of% @solution_wellPosed_proof := @solution_wellPosed_proof

/-- The mean Dirichlet energy defines the effective diffusivity uniquely. -/
theorem existsUnique_effectiveDiffusivity : type_of% @existsUnique_effectiveDiffusivity_proof := @existsUnique_effectiveDiffusivity_proof

/-- The inviscid solution exists uniquely, almost surely, for sufficiently small `γ`. -/
theorem existsUnique_isInviscidLimit : type_of% @existsUnique_isInviscidLimit_proof := @existsUnique_isInviscidLimit_proof

/-- The path used for the height and the ordered product is unique. -/
theorem treePath_wellPosed : type_of% @treePath_wellPosed_proof := @treePath_wellPosed_proof

/-- The dyadic Euler products defining the Brownian flow have a unique limit. -/
theorem brownianSL_wellPosed : type_of% @brownianSL_wellPosed_proof := @brownianSL_wellPosed_proof

/-- Non-vacuity of the limiting Brownian process. -/
theorem exists_isSlBrownian : type_of% @exists_isSlBrownian_proof := @exists_isSlBrownian_proof

/-- Realization of the limiting heights as a marked metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData : type_of% @exists_rootedMetricTree_of_isTreeData_proof := @exists_rootedMetricTree_of_isTreeData_proof

/-- Existence of independent edge matrices with the stated time laws. -/
theorem exists_isEdgeFamily : type_of% @exists_isEdgeFamily_proof := @exists_isEdgeFamily_proof

/-- The law of the cells sampled from any sampling tree exists. -/
theorem exists_isSamplingLaw : type_of% @exists_isSamplingLaw_proof := @exists_isSamplingLaw_proof

/-- A compact energy measure exists almost surely in the small-`γ` regime. -/
theorem exists_isEnergyMeasure : type_of% @exists_isEnergyMeasure_proof := @exists_isEnergyMeasure_proof

/-- Corollary 3.4(a), translated sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_translated : type_of% @tendsto_moments_translated_proof := @tendsto_moments_translated_proof

/-- Corollary 3.4(a), hierarchical sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_hierarchical : type_of% @tendsto_moments_hierarchical_proof := @tendsto_moments_hierarchical_proof

/-- Corollary 3.4(a), separated cells, normalized mixed moments in `e.moments.fusion`. -/
theorem tendsto_moments_fusion : type_of% @tendsto_moments_fusion_proof := @tendsto_moments_fusion_proof

open Classical in
/-- Corollary 3.5(a), the two limits in `e.dissipation.equi` and the positive-viscosity limit in `e.dissipation.rs`. -/
theorem tendsto_dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : vnorm e = 1) :
    Tendsto (fun N ↦ ∫ ω, e ⬝ᵥ
      (cellPair (P N) (μE N) (ν N) (m N) 0 (m N - 2) ω).2 *ᵥ e ∂P N) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        let X := cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω
        |e ⬝ᵥ X.2 *ᵥ e - Real.exp (-lam) * vnorm (X.1 *ᵥ e) ^ 2|) ∂P N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        |vnorm (cellMatrix (ν N) (m N) (cube (latticePt (n N) y) (n N)) ω *ᵥ e) ^ 2 -
          (3 : ℝ) ^ (-2 * n N) * ((3 : ℝ) ^ (2 * n N) / effectiveDiffusivity (P N) (ν N) (n N)) *
            dissipation (ν N) (m N) (cube (latticePt (n N) y) (n N)) e ω|) ∂P N)
      (atTop ⊓ 𝓟 {N | 0 < ν N}) (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let A (N : ℕ) := ∫ ω, e ⬝ᵥ
    (cellPair (P N) (μE N) (ν N) (m N) 0 (m N - 2) ω).2 *ᵥ e ∂P N
  let B (N : ℕ) := ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
    let X := cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω
    |e ⬝ᵥ X.2 *ᵥ e - Real.exp (-lam) * vnorm (X.1 *ᵥ e) ^ 2|) ∂P N
  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ N, ok (idx N))
      (hv : (∀ N, 0 < ν (idx N)) ∨ ∀ N, ν (idx N) = 0) :
    Tendsto (A ∘ idx) atTop (𝓝 1) ∧ Tendsto (B ∘ idx) atTop (𝓝 0) := by
    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
        (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
      (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_dissipation_equipartition d hd cstar hcstar R
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim' e he
      have hPair (i : ℕ) := ae_positive_pair hd hcstar.1 (hγ' i) (hv i) (hP (idx i)) (μE (idx i))
      constructor
      · refine Hlib.1.congr fun i ↦ (integral_transport ?_).symm
        filter_upwards [hPair i] with ω hω
        rw [hω _ _ _ (by rw [cube_eq, cube_eq]; exact AnomalousScaling.cube_sub_two_subset _ _)]
        rfl
      · refine Hlib.2.1.congr fun i ↦ (lintegral_transport ?_).symm
        filter_upwards [hPair i] with ω hω
        congr 1
        apply avg_eq_of
        intro y
        have hy : y.1 ∈ cells d (n (idx i)) (m (idx i) - 2) := by
          rw [cells_eq]; exact y.property
        dsimp only
        rw [hω _ _ _ (cell_subset (hn (idx i)) hy)]
        rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      let E (i : ℕ) (ω : LibEnv d) := μE (idx i) (envEquiv.symm ω)
      have hE : ∀ᶠ i in atTop, IntermittentField.IsEnergyMeasure (M i) (m (idx i)) (E i) := by
        filter_upwards [hi.eventually hμE] with i hi'
        exact (isEnergyMeasure_iff hd (hγ' i) hcstar.1 one_pos (hP (idx i)) _ _).1 (hi' (hv i))
      have Hlib := IntermittentField.tendsto_dissipation_equipartition_inviscid d hd cstar hcstar
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) E hE lam hlam (by simpa only [Function.comp_apply, hv] using hlim') e he
      have hB (i : ℕ) := ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))
      have hPair (i : ℕ) := ae_zero_pair (hv i) (μE (idx i)) (hB i)
      constructor
      · refine Hlib.1.congr fun i ↦ (integral_transport ?_).symm
        filter_upwards [hPair i] with ω hω
        rw [hω]
        simp only [E, MeasurableEquiv.symm_apply_apply]
        rfl
      · refine Hlib.2.congr fun i ↦ (lintegral_transport ?_).symm
        filter_upwards [hPair i] with ω hω
        congr 1
        apply avg_eq_of
        intro y
        dsimp only
        rw [hω]
        simp only [E, MeasurableEquiv.symm_apply_apply]
        rfl
  refine ⟨mixed_tendsto hν hok (fun i hi hg hv ↦ (pure i hi hg hv).1),
    mixed_tendsto hν hok (fun i hi hg hv ↦ (pure i hi hg hv).2), positive_tendsto hok ?_⟩
  intro idx hi hg hv
  have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
    ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
  have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
      (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
    (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
  let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
  have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
    isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
  have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
    isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
  have Hlib := IntermittentField.tendsto_dissipation_equipartition d hd cstar hcstar R
    (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
    (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim' e he
  refine Hlib.2.2.congr fun i ↦ (lintegral_transport ?_).symm
  filter_upwards [ae_cellMatrix hd (hγ' i) hcstar.1 (hv i) (hP (idx i)),
    ae_dissipation hd (hγ' i) hcstar.1 (hv i) (hP (idx i))]
    with ω hB hD
  congr 1
  apply avg_eq_of
  intro y
  have hy : y.1 ∈ cells d (n (idx i)) (m (idx i) - 2) := by
    rw [cells_eq]; exact y.property
  have hQ := cell_subset (hn (idx i)) hy
  rw [hB _ _ hQ, hD _ _ _ hQ, effectiveDiffusivity_eq hd (hγ' i) hcstar.1 (hv i) (hP (idx i)), cube_eq]
  rfl

open Classical in
/-- Corollary 3.5(b), pair dissipation at intermediate separation in `e.dissipation.pair`. -/
theorem tendsto_dissipation_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : vnorm e = 1) :
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        pairEnergy (P N) (μE N) (ν N) (m N) e ω (A N y) / (volume (A N y)).toReal) ∂(P N))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * bK d 1 * lam)))) := by
  let : NeZero d := ⟨by omega⟩
  let ok : ℕ → Prop := fun N ↦ γ N ≤ 1 / 4
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (by norm_num)
  let A (N : ℕ) (y : Fin d → ℤ) : Set (Vec d × Vec d) :=
    {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
  let F (N : ℕ) := ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
    pairEnergy (P N) (μE N) (ν N) (m N) e ω (A N y) / (volume (A N y)).toReal) ∂P N
  change Tendsto F atTop _
  apply mixed_tendsto hν hok
  intro idx hi hg hv
  have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 := ⟨hγ _, hg i⟩
  have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
      (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
    (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
  have heq (i : ℕ) (y : Fin d → ℤ) : A (idx i) y =
      {z : Vec d × Vec d | z.1 ∈ AnomalousScaling.cube (latticePt (n (idx i)) y) (n (idx i)) ∧
        z.2 ∈ AnomalousScaling.cube (latticePt (n (idx i)) y) (n (idx i)) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n (idx i) ≤ ‖z.1 - z.2‖ ∧
        ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n (idx i)} := by
    unfold A
    rw [cube_eq]
  rcases hv with hv | hv
  · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
    have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
      isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
    have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
      isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
    have Hlib := IntermittentField.tendsto_dissipation_pair d hd cstar hcstar R
      (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
      (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim' e he
    refine Hlib.congr fun i ↦ (lintegral_transport ?_).symm
    filter_upwards [ae_positive_density hd hcstar.1 (hγ' i) (hv i) (hP (idx i))
      (m (idx i)) e] with ω hf
    dsimp only [F, Function.comp_apply]
    congr 1
    apply avg_eq_of
    intro y
    have hy : y.1 ∈ cells d (n (idx i)) (m (idx i) - 2) := by
      rw [cells_eq]; exact y.property
    have hQ := cell_subset (hn (idx i)) hy
    have hSub : A (idx i) y ⊆ cube (0 : Vec d) (m (idx i)) ×ˢ cube (0 : Vec d) (m (idx i)) :=
      fun z hz ↦ ⟨hQ hz.1, hQ hz.2.1⟩
    rw [pairEnergy, ite_eq_left (hv i), product_density_congr hSub hf, heq]
    rfl
  · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
    have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
      isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
    have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
      isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
    let E (i : ℕ) (ω : LibEnv d) := μE (idx i) (envEquiv.symm ω)
    have hE : ∀ᶠ i in atTop, IntermittentField.IsEnergyMeasure (M i) (m (idx i)) (E i) := by
      filter_upwards [hi.eventually hμE] with i hi'
      exact (isEnergyMeasure_iff hd (hγ' i) hcstar.1 one_pos (hP (idx i)) _ _).1 (hi' (hv i))
    have Hlib := IntermittentField.tendsto_dissipation_pair_inviscid d hd cstar hcstar
      (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
      (fun i ↦ hn (idx i)) E hE lam hlam (by simpa only [Function.comp_apply, hv] using hlim') e he
    refine Hlib.congr fun i ↦ (lintegral_transport ?_).symm
    exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [F, Function.comp_apply]
      congr 1
      apply avg_eq_of
      intro y
      rw [pairEnergy, hv i, ite_eq_right (lt_irrefl _), heq]
      simp only [E, MeasurableEquiv.symm_apply_apply]
      rfl

open Classical in
/-- Corollary 3.6, spherical-harmonic observables in `e.isotropy.general`. -/
theorem tendsto_isotropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : vnorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : IsSphericalHarmonic j h) :
    let B : ℕ → (Fin d → ℤ) → Env d → Mat d := fun N y ω ↦
      genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ Matrix.mulVec A η) ∨ (Z = fun A ↦ Matrix.mulVec (Matrix.transpose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), Integrable (fun ω ↦ radialHarmonic p h (Z (B N y ω)))
        (P N)) ∧
      Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
          (fun y ↦ radialHarmonic p h (Z (B N y ω))) ∂(P N)) atTop
        (𝓝 (Real.exp (angularEigenvalue d p j * lam) *
          radialHarmonic p h η)) := by

  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro Z hZ
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let B (N : ℕ) (y : Fin d → ℤ) (ω : Env d) :=
    genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
  let A (N : ℕ) (f : Vec d → ℝ) := ∫ ω, avg (cells d (n N) (m N - 2))
    (fun y ↦ f (Z (B N y ω))) ∂P N

  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ N, ok (idx N))
      (hv : (∀ N, 0 < ν (idx N)) ∨ ∀ N, ν (idx N) = 0) :

    (∀ᶠ N in atTop, ∀ y ∈ cells d (n (idx N)) (m (idx N) - 2),
      Integrable (fun ω ↦ radialHarmonic p h (Z (B (idx N) y ω))) (P (idx N))) ∧
    Tendsto (fun N ↦ A (idx N) (radialHarmonic p h)) atTop
      (𝓝 (Real.exp (angularEigenvalue d p j * lam) * radialHarmonic p h η)) := by

    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
        (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
      (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_isotropy d hd cstar hcstar R
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim' η hη p hp j h hh Z hZ
      let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
        IntermittentField.cubeMatrix (hv i) (m (idx i)) 0
          (AnomalousScaling.cube (latticePt (n (idx i)) y) (n (idx i))) ω
      have hY (i : ℕ) : ∀ᵐ ω ∂P (idx i), ∀ y ∈ cells d (n (idx i)) (m (idx i) - 2),
          B (idx i) y ω = Y i y (envEquiv ω) := by
        filter_upwards [ae_positive_matrix hd hcstar.1 (hγ' i) (hv i) (hP (idx i))]
          with ω hω y hy
        exact hω _ _ _ (cell_subset (hn _) hy)
      have hA (i : ℕ) (f : Vec d → ℝ) : A (idx i) f =
          ∫ ω, AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n (idx i)) (m (idx i) - 2))
            (fun y ↦ f (Z (Y i y ω))) ∂(M i).P.toMeasure :=
        avg_transport (hY i) (f ∘ Z)
      constructor
      · filter_upwards [Hlib.1] with i hi' y hy
        apply integrable_transport (g := fun ω ↦ MatrixChaos.radialHarmonic p h (Z (Y i y ω)))
        · filter_upwards [hY i] with ω hω
          rw [hω y hy, radialHarmonic_eq]
        · exact hi' y (cells_eq _ _ ▸ hy)
      · rw [radialHarmonic_eq p h η]
        exact Hlib.2.congr fun i ↦ by
          rw [hA]
          simp only [radialHarmonic_eq]
          rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_isotropy_inviscid d hd cstar hcstar
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) lam hlam (by simpa only [Function.comp_apply, hv] using hlim') η hη p hp j h hh Z hZ
      let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
        IntermittentField.inviscidCellMatrix (m (idx i)) (latticePt (n (idx i)) y) (n (idx i)) ω
      have hY (i : ℕ) : ∀ᵐ ω ∂P (idx i), ∀ y ∈ cells d (n (idx i)) (m (idx i) - 2),
          B (idx i) y ω = Y i y (envEquiv ω) := by
        filter_upwards [ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
          ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))] with ω hω y _
        simpa only [B, genealogyMatrix, hv, lt_irrefl, ite_false, Y] using hω _ _ _
      have hA (i : ℕ) (f : Vec d → ℝ) : A (idx i) f =
          ∫ ω, AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n (idx i)) (m (idx i) - 2))
            (fun y ↦ f (Z (Y i y ω))) ∂(M i).P.toMeasure :=
        avg_transport (hY i) (f ∘ Z)
      constructor
      · filter_upwards [Hlib.1] with i hi' y hy
        apply integrable_transport (g := fun ω ↦ MatrixChaos.radialHarmonic p h (Z (Y i y ω)))
        · filter_upwards [hY i] with ω hω
          rw [hω y hy, radialHarmonic_eq]
        · exact hi' y (cells_eq _ _ ▸ hy)
      · rw [radialHarmonic_eq p h η]
        exact Hlib.2.congr fun i ↦ by
          rw [hA]
          simp only [radialHarmonic_eq]
          rfl
  exact ⟨mixed_eventually hν hok (fun idx hi hg hv ↦ (pure idx hi hg hv).1),
    mixed_tendsto hν hok (fun idx hi hg hv ↦ (pure idx hi hg hv).2)⟩

open Classical in
/-- Corollary 3.6, the quadratic and cubic ratios in `e.isotropy.sectors`. -/
theorem tendsto_isotropy_sectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : vnorm η = 1) (H : Mat d) (hH : H.transpose = H)
    (hH0 : Matrix.trace H = 0) (w : Vec d) (hw : vnorm w = 1) :
    let B : ℕ → (Fin d → ℤ) → Env d → Mat d := fun N y ω ↦
      genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ Matrix.mulVec A η) ∨ (Z = fun A ↦ Matrix.mulVec (Matrix.transpose A) η) →
      let avg : ℕ → (Vec d → ℝ) → ℝ := fun N f ↦
        ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ f (Z (B N y ω))) ∂(P N)
      Tendsto (fun N ↦ avg N (fun z ↦ dotProduct z (Matrix.mulVec H z)) / avg N (fun z ↦ dotProduct z z))
        atTop (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) *
          dotProduct η (Matrix.mulVec H η))) ∧
      Tendsto (fun N ↦ avg N (fun z ↦ dotProduct z z * dotProduct w z) /
          avg N (fun z ↦ dotProduct z z) ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * dotProduct w η)) := by

  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro Z hZ
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let B (N : ℕ) (y : Fin d → ℤ) (ω : Env d) :=
    genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
  let A (N : ℕ) (f : Vec d → ℝ) := ∫ ω, avg (cells d (n N) (m N - 2))
    (fun y ↦ f (Z (B N y ω))) ∂P N

  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ N, ok (idx N))
      (hv : (∀ N, 0 < ν (idx N)) ∨ ∀ N, ν (idx N) = 0) :

    Tendsto (fun N ↦ A (idx N) (fun z ↦ dotProduct z (H *ᵥ z)) /
      A (idx N) (fun z ↦ dotProduct z z)) atTop
      (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) * dotProduct η (H *ᵥ η))) ∧
    Tendsto (fun N ↦ A (idx N) (fun z ↦ dotProduct z z * dotProduct w z) /
      A (idx N) (fun z ↦ dotProduct z z) ^ (3 / 2 : ℝ)) atTop
      (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * dotProduct w η)) := by

    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
        (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
      (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_isotropy_sectors d hd cstar hcstar R
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim' η hη H hH hH0 w hw Z hZ
      let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
        IntermittentField.cubeMatrix (hv i) (m (idx i)) 0
          (AnomalousScaling.cube (latticePt (n (idx i)) y) (n (idx i))) ω
      have hY (i : ℕ) : ∀ᵐ ω ∂P (idx i), ∀ y ∈ cells d (n (idx i)) (m (idx i) - 2),
          B (idx i) y ω = Y i y (envEquiv ω) := by
        filter_upwards [ae_positive_matrix hd hcstar.1 (hγ' i) (hv i) (hP (idx i))]
          with ω hω y hy
        exact hω _ _ _ (cell_subset (hn _) hy)
      have hA (i : ℕ) (f : Vec d → ℝ) : A (idx i) f =
          ∫ ω, AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n (idx i)) (m (idx i) - 2))
            (fun y ↦ f (Z (Y i y ω))) ∂(M i).P.toMeasure :=
        avg_transport (hY i) (f ∘ Z)
      constructor
      · exact Hlib.1.congr fun i ↦ by
          simp only [hA]
          rfl
      · exact Hlib.2.congr fun i ↦ by
          simp only [hA]
          rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_isotropy_sectors_inviscid d hd cstar hcstar
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) lam hlam (by simpa only [Function.comp_apply, hv] using hlim') η hη H hH hH0 w hw Z hZ
      let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
        IntermittentField.inviscidCellMatrix (m (idx i)) (latticePt (n (idx i)) y) (n (idx i)) ω
      have hY (i : ℕ) : ∀ᵐ ω ∂P (idx i), ∀ y ∈ cells d (n (idx i)) (m (idx i) - 2),
          B (idx i) y ω = Y i y (envEquiv ω) := by
        filter_upwards [ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
          ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))] with ω hω y _
        simpa only [B, genealogyMatrix, hv, lt_irrefl, ite_false, Y] using hω _ _ _
      have hA (i : ℕ) (f : Vec d → ℝ) : A (idx i) f =
          ∫ ω, AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n (idx i)) (m (idx i) - 2))
            (fun y ↦ f (Z (Y i y ω))) ∂(M i).P.toMeasure :=
        avg_transport (hY i) (f ∘ Z)
      constructor
      · exact Hlib.1.congr fun i ↦ by
          simp only [hA]
          rfl
      · exact Hlib.2.congr fun i ↦ by
          simp only [hA]
          rfl
  exact ⟨mixed_tendsto hν hok (fun idx hi hg hv ↦ (pure idx hi hg hv).1),
    mixed_tendsto hν hok (fun idx hi hg hv ↦ (pure idx hi hg hv).2)⟩

open Classical in
/-- Corollary 3.7, tree data and the Gaussian tests in `e.st.limit`. -/
theorem tendsto_separations (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 2 ≤ r) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (lamb : ℝ) (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, 0 < θ l ∧ θ l < lamb)
    (hlimb : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lamb))
    (hlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l')
    (ξ : Vec d) (hξ : vnorm ξ = 1) (Φ : Fin r → ℝ → ℝ) (CΦ : ℝ) (LΦ : ℝ≥0)
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦl : ∀ i, LipschitzWith LΦ (Φ i)) :
    let lam₂ : Fin r → Fin r → ℝ := fun i j ↦ if i = j then lamb else
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l
    let x : ℕ → Vec d → (Fin (r - 1) → Vec d) → Fin r → Vec d := fun N x₁ G j ↦
      x₁ + Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s N l • G l else 0
    let gauss : Measure (Vec d) := Measure.pi fun _ ↦ gaussianReal 0 1
    let unif : ℕ → Measure (Vec d) := fun N ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) • volume.restrict (cube 0 (m N - 2))
    IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL P₀ G₀) →
      Tendsto (fun N ↦ ∫ ω, ∫ x₁, ∫ G, ∫ Z,
          (if ∀ j, x N x₁ G j ∈ cube 0 (m N - 2) then
            ∏ i, Φ i (Real.sqrt 2 * vnorm (Matrix.mulVec (genealogyMatrix (ν N) (m N)
              (latticePt (n N) (cellOf (n N) (x N x₁ G i))) (n N) ω) ξ) * Z i)
          else 0)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss)
          ∂unif N ∂(P N)) atTop
        (𝓝 (∫ ω, ∫ Z, ∏ i, Φ i (Real.sqrt 2 * vnorm
            (Matrix.mulVec (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ξ) * Z i)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let lam₂ : Fin r → Fin r → ℝ := fun i j ↦ if i = j then lamb else
    ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l
  let x (N : ℕ) (x₁ : Vec d) (G : Fin (r - 1) → Vec d) (j : Fin r) : Vec d :=
    x₁ + Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s N l • G l else 0
  let gauss : Measure (Vec d) := Measure.pi fun _ ↦ gaussianReal 0 1
  let unif (N : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
    volume.restrict (cube (0 : Vec d) (m N - 2))
  let F (N : ℕ) := ∫ ω, ∫ x₁, ∫ G, ∫ Z,
    (if ∀ j, x N x₁ G j ∈ cube 0 (m N - 2) then
      ∏ i, Φ i (Real.sqrt 2 * vnorm (genealogyMatrix (ν N) (m N)
        (latticePt (n N) (cellOf (n N) (x N x₁ G i))) (n N) ω *ᵥ ξ) * Z i)
    else 0) ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)
      ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss) ∂unif N ∂P N
  let lim {Ω : Type} [MeasurableSpace Ω] (T : RootedMetricTree r)
      (P₁ : Measure Ω) (Ξ : Sym2 T.V → Ω → Mat d) := ∫ ω, ∫ Z, ∏ i,
    Φ i (Real.sqrt 2 * vnorm (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i) *ᵥ ξ) * Z i)
      ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁
  change IsTreeData (fun _ ↦ lamb) lam₂ ∧ _
  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ N, ok (idx N))
      (hv : (∀ N, 0 < ν (idx N)) ∨ ∀ N, ν (idx N) = 0) :
    IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d), IsSlBrownian P₀ G₀ (1 / 2) (1 / 2) →
    ∀ (T : RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d), IsEdgeFamily T P₁ Ξ P₀ (brownianSL P₀ G₀) →
    Tendsto (F ∘ idx) atTop (𝓝 (lim T P₁ Ξ)) := by
    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hn (i : ℕ) : n i ≤ m i - 2 := by
      have h := hs i ⟨0, by omega⟩
      omega
    have hlimb' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
        (m (idx i)) (n (idx i))) atTop (𝓝 lamb) :=
      (hlimb.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
    have hlim' (l : Fin (r - 1)) : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i))
        cstar (m (idx i)) (s (idx i) l)) atTop (𝓝 (θ l)) :=
      ((hlim l).comp hi).congr fun i ↦ height_eq _ _ _ (hs _ l).2.le
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_separations d hd cstar hcstar r hr R
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx) (s ∘ idx)
        (fun i l ↦ hs (idx i) l) (fun i ↦ hϱ (idx i)) lamb θ hθ hlimb' hlim'
        (fun i l l' h ↦ hsθ (idx i) l l' h) ξ hξ Φ CΦ LΦ hΦb hΦl
      refine ⟨Hlib.1, ?_⟩
      intro Ω₀ _ P₀ _ G₀ hG₀ T hT hT' Ω₁ _ P₁ _ Ξ hΞ
      have hΞ' : MatrixChaos.IsEdgeFamily T.toLib P₁ Ξ P₀ (MatrixChaos.brownianSL (toLibBrownian hG₀)) := by
        have hflow := funext (brownianSL_eq P₀ G₀ hG₀)
        exact ⟨hΞ.indep, fun E hE ↦ by
          have h := hΞ.law E hE
          rw [hflow] at h
          exact h⟩
      refine (Hlib.2 Ω₀ P₀ G₀ (toLibBrownian hG₀) T.toLib hT hT' Ω₁ P₁ Ξ hΞ').congr
        fun i ↦ (integral_transport ?_).symm
      filter_upwards [ae_positive_matrix hd hcstar.1 (hγ' i) (hv i) (hP (idx i))]
        with ω hω
      dsimp only [F, Function.comp_apply, unif]
      rw [cube_eq]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x₁
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro G
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro Z
      simp only [← cube_eq]
      split_ifs with h
      · apply Finset.prod_congr rfl
        intro j _
        rw [hω _ _ _ (point_cell_subset (hn _) (h j)), ← cube_eq]
        rfl
      · rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_separations_inviscid d hd cstar hcstar r hr
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx) (s ∘ idx)
        (fun i l ↦ hs (idx i) l) lamb θ hθ (by simpa only [Function.comp_apply, hv] using hlimb')
        (fun l ↦ by simpa only [Function.comp_apply, hv] using hlim' l)
        (fun i l l' h ↦ hsθ (idx i) l l' h) ξ hξ Φ CΦ LΦ hΦb hΦl
      refine ⟨Hlib.1, ?_⟩
      intro Ω₀ _ P₀ _ G₀ hG₀ T hT hT' Ω₁ _ P₁ _ Ξ hΞ
      have hΞ' : MatrixChaos.IsEdgeFamily T.toLib P₁ Ξ P₀ (MatrixChaos.brownianSL (toLibBrownian hG₀)) := by
        have hflow := funext (brownianSL_eq P₀ G₀ hG₀)
        exact ⟨hΞ.indep, fun E hE ↦ by
          have h := hΞ.law E hE
          rw [hflow] at h
          exact h⟩
      refine (Hlib.2 Ω₀ P₀ G₀ (toLibBrownian hG₀) T.toLib hT hT' Ω₁ P₁ Ξ hΞ').congr
        fun i ↦ (integral_transport ?_).symm
      filter_upwards [ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))] with ω hω
      dsimp only [F, Function.comp_apply, unif]
      rw [cube_eq]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x₁
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro G
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro Z
      simp only [← cube_eq]
      split_ifs with h
      · apply Finset.prod_congr rfl
        intro j _
        simp only [genealogyMatrix, hv, lt_irrefl, ite_false, hω]
        rfl
      · rfl
  obtain ⟨idx, hi, hg, hv⟩ := pure_refinement hν hok id tendsto_id
  refine ⟨(pure idx hi hg hv).1, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T hT hT' Ω₁ _ P₁ _ Ξ hΞ
  exact mixed_tendsto hν hok fun i hi hg hv ↦
    (pure i hi hg hv).2 Ω₀ P₀ G₀ hG₀ T hT hT' Ω₁ P₁ Ξ hΞ

open Classical in
/-- Corollary 3.8(a), the one-environment limit in `e.lln.limit`. -/
theorem tendsto_cellAvg_L2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d), IsSlBrownian P₀ G₀ (1 / 2) (1 / 2) →
    ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      let X := brownianSL P₀ G₀ lam.toNNReal
      let Y := fun ω ↦ (X ω, Real.exp (-lam) • ((X ω).transpose * X ω))
      Integrable (fun ω ↦ g (Y ω)) P₀ ∧
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ avg (cells d (n N) (m N - 2)) (fun y ↦
          g (cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω)) -
          ∫ ω₀, g (Y ω₀) ∂P₀) 2 (P N)) atTop (𝓝 0) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  intro Ω₀ _ P₀ _ G₀ hG₀ g hcont hpoly
  dsimp only
  rw [brownianSL_eq P₀ G₀ hG₀]
  let X := MatrixChaos.brownianSL (toLibBrownian hG₀) lam.toNNReal
  let Y : Ω₀ → Mat d × Mat d := fun ω ↦ (X ω, Real.exp (-lam) • ((X ω).transpose * X ω))
  let V (N : ℕ) := eLpNorm (fun ω ↦ avg (cells d (n N) (m N - 2)) (fun y ↦
    g (cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω)) -
    ∫ ω₀, g (Y ω₀) ∂P₀) 2 (P N)
  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ N, ok (idx N))
      (hv : (∀ N, 0 < ν (idx N)) ∨ ∀ N, ν (idx N) = 0) :
    Integrable (fun ω ↦ g (Y ω)) P₀ ∧ Tendsto (V ∘ idx) atTop (𝓝 0) := by
    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hlim' : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
        (m (idx i)) (n (idx i))) atTop (𝓝 lam) :=
      (hlim.comp hi).congr fun i ↦ height_eq _ _ _ (hn _)
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have Hlib := IntermittentField.tendsto_cellAvg_L2 d hd cstar hcstar R
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam hlam hlim'
        Ω₀ P₀ G₀ (toLibBrownian hG₀) g hcont hpoly
      have hPair (i : ℕ) := ae_positive_pair hd hcstar.1 (hγ' i) (hv i) (hP (idx i)) (μE (idx i))
      refine ⟨Hlib.1, Hlib.2.congr fun i ↦ (eLpNorm_transport ?_).symm⟩
      filter_upwards [hPair i] with ω hω
      dsimp only [V, Function.comp_apply]
      congr 1
      apply avg_eq_of
      intro y
      have hy : y.1 ∈ cells d (n (idx i)) (m (idx i) - 2) := by
        rw [cells_eq]; exact y.property
      rw [hω _ _ _ (cell_subset (hn (idx i)) hy)]
      rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      let E (i : ℕ) (ω : LibEnv d) := μE (idx i) (envEquiv.symm ω)
      have hE : ∀ᶠ i in atTop, IntermittentField.IsEnergyMeasure (M i) (m (idx i)) (E i) := by
        filter_upwards [hi.eventually hμE] with i hi'
        exact (isEnergyMeasure_iff hd (hγ' i) hcstar.1 one_pos (hP (idx i)) _ _).1 (hi' (hv i))
      have Hlib := IntermittentField.tendsto_cellAvg_L2_inviscid d hd cstar hcstar
        (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n ∘ idx)
        (fun i ↦ hn (idx i)) E hE lam hlam (by simpa only [Function.comp_apply, hv] using hlim')
        Ω₀ P₀ G₀ (toLibBrownian hG₀) g hcont hpoly
      have hB (i : ℕ) := ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))
      have hPair (i : ℕ) := ae_zero_pair (hv i) (μE (idx i)) (hB i)
      refine ⟨Hlib.1, Hlib.2.congr fun i ↦ (eLpNorm_transport ?_).symm⟩
      filter_upwards [hPair i] with ω hω
      dsimp only [V, Function.comp_apply]
      congr 1
      apply avg_eq_of
      intro y
      have hy : y.1 ∈ cells d (n (idx i)) (m (idx i) - 2) := by
        rw [cells_eq]; exact y.property
      simp only [hω, E, MeasurableEquiv.symm_apply_apply]
      rfl
  obtain ⟨idx, hi, hg', hv⟩ := pure_refinement hν hok id tendsto_id
  exact ⟨(pure idx hi hg' hv).1, mixed_tendsto hν hok (fun i hi hg hv ↦ (pure i hi hg hv).2)⟩

open Classical in
/-- Corollary 3.8(b), the uniform variance bound in `e.lln.variance`. -/
theorem variance_cellAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ R T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ν : ℝ, 0 ≤ ν →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      height ν γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * opNorm (A - B)) →
      variance (fun ω ↦ avg (cells d n (m - 2)) fun y ↦
          w y * ψ (genealogyMatrix ν m (latticePt n y) n ω)) P ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  let : NeZero d := ⟨by omega⟩
  intro R T
  obtain ⟨Cv, av, hav, Hv⟩ := IntermittentField.variance_cellAvg_le d hd cstar hcstar R T
  obtain ⟨Ci, ai, hai, Hi⟩ := IntermittentField.variance_cellAvg_le_inviscid d hd cstar hcstar T
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨max Cv Ci, min (min av ai) (min a (1 / 4)),
    lt_min (lt_min hav hai) (lt_min ha (by norm_num)), ?_⟩
  intro γ hγ hle P hP hRot ν hν n m hn hϱ hH w hw ψ Sψ Lψ hψ hLip
  have ha' := hle.trans (min_le_right _ _)
  have hc' := hle.trans (min_le_left _ _)
  have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, ha'.trans (min_le_right _ _)⟩
  have hs : n ≤ m - 2 := by omega
  have hH' : IntermittentField.height ν γ cstar m n ≤ T := height_eq ν γ cstar hs ▸ hH
  rcases eq_or_lt_of_le hν with hzero | hv
  · subst ν
    let M := toModel hd hγ' hcstar.1 one_pos hP
    have H := Hi γ hγ (hc'.trans (min_le_right _ _)) M
      (isShellModel_toModel hd hγ' hcstar.1 one_pos hP)
      (isRotationInvariant_toModel hd hγ' hcstar.1 one_pos hP hRot)
      n m hn hH' w hw ψ Sψ Lψ hψ hLip
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Cv Ci) (by positivity)) hγ.le)
    refine (variance_transport (g := fun ω ↦ AnomalousScaling.cellAvg
      (AnomalousScaling.cellIndex d n (m - 2)) fun y ↦
        w y * ψ (IntermittentField.inviscidCellMatrix m (latticePt n y) n ω)) ?_).trans_le H
    filter_upwards [ae_inviscid_from_anchor hd hcstar.1 hγ' (ha'.trans (min_le_left _ _)) HA hP hRot]
      with ω hω
    simp only [genealogyMatrix, lt_irrefl, ite_false, hω, avg_eq]
  · let M := toModel hd hγ' hcstar.1 hv hP
    have H := Hv γ hγ (hc'.trans (min_le_left _ _)) M
      (isShellModel_toModel hd hγ' hcstar.1 hv hP)
      (isRotationInvariant_toModel hd hγ' hcstar.1 hv hP hRot)
      n m hn hϱ hH' w hw ψ Sψ Lψ hψ hLip
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cv Ci) (by positivity)) hγ.le)
    refine (variance_transport (g := fun ω ↦ AnomalousScaling.cellAvg
      (AnomalousScaling.cellIndex d n (m - 2)) fun y ↦
        w y * ψ (IntermittentField.cubeMatrix hv m 0 (AnomalousScaling.cube (latticePt n y) n) ω))
      ?_).trans_le H
    filter_upwards [ae_cellMatrix hd hγ' hcstar.1 hv hP] with ω hω
    simp only [genealogyMatrix, hv, ite_true]
    calc
      _ = avg (cells d n (m - 2)) (fun y ↦ w y * ψ
          (IntermittentField.cubeMatrix hv m 0 (AnomalousScaling.cube (latticePt n y) n) (envEquiv ω))) := by
        apply avg_congr
        intro y hy
        rw [hω m _ (cell_subset hs hy), cube_eq]
      _ = _ := avg_eq _ _ _

attribute [instance] Homogenization.instMeasurableSpaceVec

end IFD
end
end IntermittencyChallenge
end
