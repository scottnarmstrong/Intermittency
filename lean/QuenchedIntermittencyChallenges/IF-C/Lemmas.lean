module
public import QuenchedIntermittencyChallenges.«IF-C».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.pairScale
public import AnomalousScaling.SecondOrder.Crude.Chain
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Frozen.exists_iIndepFun_brownianSL
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.SamplingTree_exists_isSamplingLaw
import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Frozen.tendsto_cells_hierarchical
import IntermittentField.Frozen.tendsto_cell_uniform
import IntermittentField.Frozen.tendsto_cells_nested
import IntermittentField.Frozen.tendsto_cells_separated
import IntermittentField.Frozen.tendsto_wedge
import IntermittentField.Frozen.tendsto_log_sin_angle
import IntermittentField.Frozen.tendsto_cells_translated_inviscid
import IntermittentField.Frozen.tendsto_cells_hierarchical_inviscid
import IntermittentField.Frozen.tendsto_cell_uniform_inviscid
import IntermittentField.Frozen.tendsto_cells_nested_inviscid
import IntermittentField.Frozen.tendsto_cells_separated_inviscid
import IntermittentField.Frozen.tendsto_wedge_inviscid
import IntermittentField.Frozen.tendsto_log_sin_angle_inviscid
import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
import MatrixChaos.Frozen.exists_isEdgeFamily
import IntermittentField.Genealogy.Hierarchical.Ref
import IntermittentField.Corollaries.Nested.Cells
import IntermittentField.Corollaries.Separated.Count
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Frozen.soCentre_iff
/-! Proofs and transport lemmas for the standalone Challenge. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace IFC

open Bridge
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

-- Match the Mathlib product σ-algebras of the standalone target statements.
attribute [-instance] Homogenization.instMeasurableSpaceVec Homogenization.instMeasurableSpaceMat
  Homogenization.instMatMeasurableSpace

theorem slBrownianToLibrary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℝ≥0 → Ω → Mat d} {s a : ℝ} (h : IsSlBrownian P G s a) :
    MatrixChaos.IsSlBrownian P G s a :=
  ⟨h.measurable, h.continuous, h.zero, h.traceless, h.gaussian, h.indepIncrements, h.cov⟩

def treeToLibrary {k : ℕ} (T : RootedMetricTree k) : MatrixChaos.RootedMetricTree k :=
  ⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩

def samplingToLibrary {V : ℕ} (S : SamplingTree d V) : IntermittentField.SamplingTree d V where
  outer := S.outer
  root := S.root
  parent := S.parent
  parent_root := S.parent_root
  reach_root := S.reach_root
  scale := S.scale
  scale_le := S.scale_le
  scale_lt := S.scale_lt
  addr := S.addr
  addr_root := S.addr_root
  addr_mem w a h := cells_eq .. ▸ S.addr_mem w a h
  addr_sibling := S.addr_sibling
  addr_parent := S.addr_parent

theorem samplingLaw_iff {V : ℕ} (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ)) :
    S.IsSamplingLaw π ↔ (samplingToLibrary S).IsSamplingLaw π := by
  classical
  have hk (q : Fin V → Fin d → ℤ) (w : Fin V) :
      S.kernel q w = (samplingToLibrary S).kernel q w := by
    simp only [SamplingTree.kernel, IntermittentField.SamplingTree.kernel, samplingToLibrary, cells_eq]
    by_cases hw : w = S.root
    · simp only [hw, ite_true]
    · simp only [hw, ite_false]
      cases S.addr w <;> rfl
  simp only [SamplingTree.IsSamplingLaw, IntermittentField.SamplingTree.IsSamplingLaw, hk]

/-- The positive effective diffusivity exists uniquely. -/
theorem existsUnique_effectiveDiffusivity_proof (hd : 2 ≤ d) {P : Measure (Env d)}
    {γ cstar ν : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  refine ⟨_, isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m, fun s hs ↦ ?_⟩
  let ξ : Vec d := Pi.single ⟨0, by omega⟩ 1
  have hξ : vnorm ξ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change vnorm ξ ^ 2 = 1 ^ 2
    rw [vnorm, EuclideanSpace.norm_sq_eq]
    simp [ξ, Pi.single_apply, sq]
  have hlib := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  have heq := congrArg ENNReal.toReal (tendsto_nhds_unique (hs.2 ξ hξ) (hlib.2 ξ hξ))
  simpa only [ENNReal.toReal_ofReal hs.1.le, ENNReal.toReal_ofReal hlib.1.le] using heq

/-- The inviscid solution exists uniquely below a positive shell parameter threshold. -/
theorem existsUnique_isInviscidLimit_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hA, hlib⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨γA, hA, fun γ hγ hle hquarter P hP hR ↦ ?_⟩
  have ha := hlib γ hγ hle (toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP)
    (isShellModel_toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP hR)
  filter_upwards [ae_of_lib hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP ha,
    ae_isInviscidLimit_iff hd ⟨hγ, hquarter⟩ hcstar.1 hP] with ω hω hiff m ξ
  exact existsUnique_congr (fun u ↦ hiff m ξ u) |>.mpr (hω m ξ)

/-- Existence of the energy law used to observe the zero-viscosity tensor. -/
theorem exists_isEnergyMeasure_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hA, hlib⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨γA, hA, fun γ hγ hle hquarter P hP hR m ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := (hlib γ hγ hle (toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP)
    (isShellModel_toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP hR)).1 m
  refine ⟨μ ∘ envEquiv, (isEnergyMeasure_iff hd ⟨hγ, hquarter⟩ hcstar.1 one_pos hP m _).2 ?_⟩
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hμ

/-- The dyadic Euler limit exists uniquely. -/
theorem existsUnique_tendstoInL2_eulerProductRight_proof {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L := by
  exact MatrixChaos.existsUnique_tendstoInL2_eulerProductRight (slBrownianToLibrary hG) T

theorem brownianSL_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d} (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (T : ℝ≥0) : brownianSL hG T = MatrixChaos.brownianSL (slBrownianToLibrary hG) T := by
  have h := existsUnique_tendstoInL2_eulerProductRight_proof hG T
  have hc : TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop
      (brownianSL hG T) := Classical.epsilon_spec h.exists
  have hl := (MatrixChaos.existsUnique_tendstoInL2_eulerProductRight (slBrownianToLibrary hG) T).exists.choose_spec
  exact h.unique hc hl

/-- Existence of the traceless Brownian driver with covariance `Ĉ`. -/
theorem exists_isSlBrownian_proof (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : ℝ≥0 → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsSlBrownian P G (1 / 2) (1 / 2) := by
  obtain ⟨Ω, mΩ, P, G, hP, hG⟩ := MatrixChaos.exists_isSlBrownian hd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨Ω, mΩ, P, G, hP, ⟨hG.measurable, hG.continuous, hG.zero, hG.traceless, hG.gaussian,
    hG.indepIncrements, hG.cov⟩⟩

/-- The unique simple path used in the tree product. -/
theorem existsUnique_rootPath_proof {k : ℕ} (T : RootedMetricTree k) (v : T.V) :
    ∃! p : T.G.Walk T.root v, p.IsPath := by
  exact T.isTree.existsUnique_path T.root v

/-- Realization of the limiting heights as a marked metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData_proof {k : ℕ} {lam : Fin k → ℝ}
    {lam₂ : Fin k → Fin k → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree k, T.height = lam ∧ T.branchHeight = lam₂ := by
  obtain ⟨T, hh, hb⟩ := MatrixChaos.exists_rootedMetricTree_of_isTreeData h
  exact ⟨⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩, hh, hb⟩

/-- Existence of independent edge matrices with the stated time laws. -/
theorem exists_isEdgeFamily_proof {k : ℕ} (T : RootedMetricTree k) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Mat d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Ξ : Sym2 T.V → Ω → Mat d), IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y := by
  obtain ⟨Ω, mΩ, P, Ξ, hP, hΞ⟩ := MatrixChaos.exists_isEdgeFamily (treeToLibrary T) Y
  exact ⟨Ω, mΩ, P, Ξ, hP, ⟨hΞ.indep, hΞ.law⟩⟩

/-- Existence of the joint law of hierarchical samples (Definition 3.1). -/
theorem exists_isSamplingLaw_proof {V : ℕ} (S : SamplingTree d V) :
    ∃ π : PMF (Fin V → Fin d → ℤ), S.IsSamplingLaw π := by
  obtain ⟨π, hπ⟩ := IntermittentField.SamplingTree.exists_isSamplingLaw (samplingToLibrary S)
  exact ⟨π, (samplingLaw_iff S π).2 hπ⟩

/-- Identification of the open cell containing a point. -/
theorem cellOf_eq_of_mem_proof {n : ℤ} {x : Vec d} {z : Fin d → ℤ} (hx : x ∈ cube (latticePt n z) n) :
    cellOf n x = z := by
  rw [cube_eq] at hx
  exact IntermittentField.cellOf_eq_of_mem hx

/-- Independent factors for Corollary 3.3(b,c). -/
theorem exists_iIndepFun_brownianSL_proof {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {r : ℕ} (t : Fin r → ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (Xl : Fin r → Ω₁ → Mat d),
      IsProbabilityMeasure P₁ ∧ iIndepFun Xl P₁ ∧
        ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (t j)) P₁ P₀ := by
  simpa only [brownianSL_eq] using!
    (IntermittentField.exists_iIndepFun_brownianSL (slBrownianToLibrary hG₀) t)

/-- A property holds eventually if it holds eventually along every pure viscosity subsequence. -/
theorem eventually_of_pure {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N) {p : ℕ → Prop}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ((∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) →
      ∀ᶠ N in atTop, p (s N)) : ∀ᶠ N in atTop, p N := by
  by_contra hn
  obtain ⟨s, hs, hnot⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨t, ht, hsplit⟩ := exists_strictMono_viscosity_subseq (ν ∘ s) (fun N ↦ hν (s N))
  obtain ⟨N, hN⟩ := (h (s ∘ t) (hs.comp ht.tendsto_atTop) hsplit).exists
  exact hnot (t N) hN

theorem tendsto_of_pure {A : Type*} {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N)
    {f : ℕ → A} {l : Filter A}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ((∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) →
      Tendsto (f ∘ s) atTop l) : Tendsto f atTop l := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨t, ht, hsplit⟩ := exists_strictMono_viscosity_subseq (ν ∘ s) (fun N ↦ hν (s N))
  exact ⟨t, h (s ∘ t) (hs.comp ht.tendsto_atTop) hsplit⟩

def libViscosity (ν : ℝ) : ℝ := if 0 < ν then ν else 1

theorem libViscosity_pos (ν : ℝ) : 0 < libViscosity ν := by
  unfold libViscosity
  split
  · assumption
  · exact one_pos

def libraryModel {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ABKModel d :=
  toModel hd hγ hc (libViscosity_pos ν) hP

theorem model_measure {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar) :
    (libraryModel (ν := ν) hd hγ hc hP).P.toMeasure = P.map envEquiv := rfl

theorem latticePt_eq (n : ℤ) (y : Fin d → ℤ) :
    latticePt n y = AnomalousScaling.latticePt n y := rfl

private theorem matVecMul_eq (B : Mat d) (v : Vec d) :
    Homogenization.matVecMul B v = B *ᵥ v := rfl

theorem avg_eq_library (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k)
      (fun z ↦ f z) := by
  rw [cells_eq, avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

theorem avg_congr_on {s : Set (Fin d → ℤ)} {f g : (Fin d → ℤ) → ℝ}
    (h : ∀ y ∈ s, f y = g y) : avg s f = avg s g := by
  unfold avg
  congr 1
  apply finsum_congr
  intro x
  apply finsum_congr
  exact h x

theorem cell_subset {n m : ℤ} {y : Fin d → ℤ} (hn : n ≤ m - 2)
    (hy : y ∈ cells d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m := by
  rw [cells_eq] at hy
  rw [cube_eq, cube_eq]
  have h := AnomalousScaling.cell_subset_cube (z := (0 : Fin d → ℤ)) (by omega : n + 2 ≤ m)
    (by simpa only [sub_zero] using hy)
  have hz : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  rw [hz] at h
  exact h

theorem cellOf_subset {n m : ℤ} {u : Vec d} (hn : n ≤ m - 2)
    (hu : u ∈ cube 0 (m - 2)) : cube (latticePt n (cellOf n u)) n ⊆ cube (0 : Vec d) m := by
  apply cell_subset hn
  rw [cells_eq]
  exact IntermittentField.gnsplit_cellOf_mem hn
    ((pi_norm_lt_iff (by positivity)).2 fun i ↦ by
      simpa only [Real.norm_eq_abs, sub_zero, Pi.zero_apply] using hu i)

theorem ancestorCentre_eq (n l : ℤ) (y : Fin d → ℤ) :
    ancestorCentre n l y = AnomalousScaling.SecondOrder.soCentre n (l + 2) y := by
  unfold ancestorCentre AnomalousScaling.SecondOrder.soCentre
  rw [add_sub_cancel_right]

theorem nested_subset {n l m : ℤ} {y : Fin d → ℤ} (hn : n ≤ l) (hl : l ≤ m - 2)
    (hy : y ∈ cells d n (m - 2)) :
    cube (latticePt n (ancestorCentre n l y)) l ⊆ cube (0 : Vec d) m := by
  have hu : latticePt n y ∈ cube (0 : Vec d) (m - 2) := hy
  have hindex : cellOf n (latticePt n y) = y := IntermittentField.gnsplit_cellOf_latticePt n y
  have hcentre := IntermittentField.Corollaries.Nested.latticePt_soCentre_cellOf hn hindex
  change latticePt n _ = latticePt l _ at hcentre
  rw [ancestorCentre_eq, hcentre]
  exact cellOf_subset hl hu

theorem pairScale_eq (m : ℤ) (x y : Vec d) (n k : ℤ) :
    pairScale m x y n k = IntermittentField.pairScale m x y n k := rfl

theorem pairScale_le (m : ℤ) (x y : Vec d) (n k : ℤ) :
    pairScale m x y n k ≤ m - 2 := min_le_left _ _

theorem ae_pair_viscous (hd : 2 ≤ d) [NeZero d] {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) (μE : Env d → VectorMeasure (Vec d) (Mat d)) :
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d), cube c n ⊆ cube 0 m →
      cellPair P μE ν m c n ω =
        (IntermittentField.cubeMatrix (libraryModel (ν := ν) hd hγ hc hP).nu_pos m 0
            (AnomalousScaling.cube c n) (envEquiv ω),
          IntermittentField.energyTensor (libraryModel (ν := ν) hd hγ hc hP) m
            (AnomalousScaling.cube c n) (envEquiv ω)) := by
  have hm : libraryModel (ν := ν) hd hγ hc hP = toModel hd hγ hc hν hP := by
    unfold libraryModel
    congr 1
    simp only [libViscosity, ite_eq_left hν]
  filter_upwards [ae_cellMatrix hd hγ hc hν hP, ae_energyTensor hd hγ hc hν hP]
    with ω hB hE m n c hQ
  rw [hm, cellPair, ite_eq_left hν, hB m _ hQ, hE m _ hQ, cube_eq]
  rfl

private theorem ae_pair_inviscid (hd : 2 ≤ d) [NeZero d] {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : ν = 0) (μE : Env d → VectorMeasure (Vec d) (Mat d))
    (hA : ∀ᵐ ω ∂(libraryModel (ν := ν) hd hγ hc hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      cellPair P μE ν m c n ω =
        (IntermittentField.inviscidCellMatrix m c n (envEquiv ω),
          (volume (AnomalousScaling.cube c n)).toReal⁻¹ • μE ω (AnomalousScaling.cube c n)) := by
  filter_upwards [ae_inviscidCellMatrix hd hγ hc (libViscosity_pos ν) hP hA] with ω hB m n c
  rw [cellPair, ite_eq_right (by simp only [hν, lt_self_iff_false, not_false_eq_true]), hB, cube_eq]

private theorem first_cellPair {P : Measure (Env d)} {μ : Env d → VectorMeasure (Vec d) (Mat d)}
    {ν : ℝ} {m n : ℤ} {c : Vec d} {ω : Env d} :
    (cellPair P μ ν m c n ω).1 = cellValue ν m c n ω := by
  unfold cellPair cellValue
  split <;> rfl

private theorem model_height_eq {cstar γ ν : ℝ} {P : Measure (Env d)}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) {m n : ℤ} (hn : n ≤ m - 2) :
    IntermittentField.height (libraryModel (ν := ν) hd hγ hc hP).nu γ cstar m n =
      height ν γ cstar m n := by
  change IntermittentField.height (libViscosity ν) γ cstar m n = _
  rw [libViscosity, ite_eq_left hν, height_eq ν γ cstar hn]

theorem model_energy {cstar γ ν : ℝ} {P : Measure (Env d)}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (m : ℤ) (μE : Env d → VectorMeasure (Vec d) (Mat d))
    (h : IsEnergyMeasure P m μE) :
    IntermittentField.IsEnergyMeasure (libraryModel (ν := ν) hd hγ hc hP) m
      (μE ∘ envEquiv.symm) :=
  (isEnergyMeasure_iff hd hγ hc (libViscosity_pos ν) hP m μE).1 h

theorem model_inviscid_eventually {cstar : ℝ}
    (hd : 2 ≤ d) [NeZero d] (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ ν : ℕ → ℝ} (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    {P : ℕ → Measure (Env d)} (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hR : ∀ N, IsRotationInvariant (P N)) :
    ∀ᶠ N in atTop, ∀ᵐ ω ∂(libraryModel (ν := ν N) hd (hγ N) hc.1 (hP N)).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u := by
  obtain ⟨γA, hA, hlib⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hc
  filter_upwards [hγ0.eventually (gt_mem_nhds hA)] with N hle
  exact hlib (γ N) (hγ N).1 (le_of_lt hle) _
    (isShellModel_toModel hd (hγ N) hc.1 (libViscosity_pos (ν N)) (hP N))
    (isRotationInvariant_toModel hd (hγ N) hc.1 (libViscosity_pos (ν N)) (hP N) (hR N))

private theorem avg_integral_eq {A : Type*} {P : Measure (Env d)}
    {s : Set (Fin d → ℤ)} {X : (Fin d → ℤ) → Env d → A}
    {Z : (Fin d → ℤ) → (ℤ → ShellField d) → A}
    (h : ∀ᵐ ω ∂P, ∀ y ∈ s, X y ω = Z y (envEquiv ω)) (g : A → ℝ) :
    (∫ ω, avg s (fun y ↦ g (X y ω)) ∂P) =
      ∫ ω, avg s (fun y ↦ g (Z y ω)) ∂P.map envEquiv := by
  rw [integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  exact avg_congr_on fun y hy ↦ congrArg g (hω y hy)

theorem avg_lintegral_eq {A : Type*} {P : Measure (Env d)}
    {s : Set (Fin d → ℤ)} {X : (Fin d → ℤ) → Env d → A}
    {Z : (Fin d → ℤ) → (ℤ → ShellField d) → A}
    (h : ∀ᵐ ω ∂P, ∀ y ∈ s, X y ω = Z y (envEquiv ω)) (g : A → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (avg s (fun y ↦ g (X y ω))) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (avg s (fun y ↦ g (Z y ω))) ∂P.map envEquiv := by
  rw [lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  exact congrArg ENNReal.ofReal (avg_congr_on fun y hy ↦ congrArg g (hω y hy))

def libraryCellPair [NeZero d] (M : ABKModel d) (m : ℤ)
    (c : Vec d) (n : ℤ) : (ℤ → ShellField d) → Mat d × Mat d := fun ω ↦
  (IntermittentField.cubeMatrix M.nu_pos m 0 (AnomalousScaling.cube c n) ω,
    IntermittentField.energyTensor M m (AnomalousScaling.cube c n) ω)

def libraryInviscidPair [NeZero d] (μE : Env d → VectorMeasure (Vec d) (Mat d)) (m : ℤ)
    (c : Vec d) (n : ℤ) : (ℤ → ShellField d) → Mat d × Mat d := fun ω ↦
  (IntermittentField.inviscidCellMatrix m c n ω,
    (volume (AnomalousScaling.cube c n)).toReal⁻¹ • μE (envEquiv.symm ω) (AnomalousScaling.cube c n))

theorem ae_pair_zero [NeZero d] (hd : 2 ≤ d) {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : ν = 0) (μE : Env d → VectorMeasure (Vec d) (Mat d))
    (hA : ∀ᵐ ω ∂(libraryModel (ν := ν) hd hγ hc hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      cellPair P μE ν m c n ω = libraryInviscidPair μE m c n (envEquiv ω) := by
  simpa only [libraryInviscidPair, MeasurableEquiv.symm_apply_apply] using
    (ae_pair_inviscid hd hγ hc hP hν μE hA)

private theorem ae_uniform_viscous [NeZero d] (hd : 2 ≤ d) {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) (μE : Env d → VectorMeasure (Vec d) (Mat d)) {m n : ℤ} (hn : n ≤ m - 2) :
    ∀ᵐ ω ∂P, ∀ y ∈ cells d n (m - 2), cellPair P μE ν m (latticePt n y) n ω =
      libraryCellPair (libraryModel (ν := ν) hd hγ hc hP) m (latticePt n y) n (envEquiv ω) := by
  filter_upwards [ae_pair_viscous hd hγ hc hP hν μE] with ω hω y hy
  exact hω m n (latticePt n y) (cell_subset hn hy)

private theorem ae_uniform_zero [NeZero d] (hd : 2 ≤ d) {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : ν = 0) (μE : Env d → VectorMeasure (Vec d) (Mat d))
    (hA : ∀ᵐ ω ∂(libraryModel (ν := ν) hd hγ hc hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) (m n : ℤ) :
    ∀ᵐ ω ∂P, ∀ y ∈ cells d n (m - 2), cellPair P μE ν m (latticePt n y) n ω =
      libraryInviscidPair μE m (latticePt n y) n (envEquiv ω) :=
  (ae_pair_zero hd hγ hc hP hν μE hA).mono fun _ h y _ ↦ h m n (latticePt n y)

theorem library_height_pos {cstar : ℝ} {γ ν : ℕ → ℝ} {P : ℕ → Measure (Env d)}
    (hd : 2 ≤ d) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hc : 0 < cstar)
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hv : ∀ N, 0 < ν (s N))
    {m n : ℕ → ℤ} (hn : ∀ N, n N ≤ m N - 2) {lam : ℝ}
    (hl : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ IntermittentField.height
      (libraryModel (ν := ν (s N)) hd (hγ (s N)) hc (hP (s N))).nu
      (γ (s N)) cstar (m (s N)) (n (s N))) atTop (𝓝 lam) :=
  (hl.comp hs).congr fun N ↦ (model_height_eq hd (hγ (s N)) hc (hP (s N)) (hv N) (hn (s N))).symm

theorem library_height_zero {cstar : ℝ} {γ ν : ℕ → ℝ}
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hv : ∀ N, ν (s N) = 0)
    {m n : ℕ → ℤ} (hn : ∀ N, n N ≤ m N - 2) {lam : ℝ}
    (hl : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ IntermittentField.height 0 (γ (s N)) cstar (m (s N)) (n (s N))) atTop (𝓝 lam) :=
  (hl.comp hs).congr fun N ↦ by
    change height (ν (s N)) (γ (s N)) cstar (m (s N)) (n (s N)) = _
    rw [hv N, height_eq 0 (γ (s N)) cstar (hn (s N))]

theorem model_molecular {γ ν cstar : ℝ} {P : Measure (Env d)}
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) (l : ℤ) :
    AnomalousScaling.molecularRatio (libraryModel (ν := ν) hd hγ hc hP).nu γ cstar l =
      molecularRatio ν γ cstar l := by
  change molecularRatio (libViscosity ν) γ cstar l = _
  rw [libViscosity, ite_eq_left hν]

/-- Shared proof interface for the three ways of averaging finitely many cells. -/
structure AverageConvergence {A I Ω Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (P : ℕ → Measure Ω) (D : ℕ → Set I) (X : ℕ → I → Ω → A)
    (E : ℕ → (A → ℝ) → Ω → ℝ) (P₀ : Measure Ω₀) (Y : Ω₀ → A) : Prop where
  measurable : ∀ᶠ N in atTop, ∀ y ∈ D N, AEMeasurable (X N y) (P N)
  bounded : ∀ g : A →ᵇ ℝ,
    Tendsto (fun N ↦ ∫ ω, E N g ω ∂P N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))
  polynomial : ∀ g : A → ℝ, Continuous g →
    (∃ C q : ℝ, ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) →
    (∀ᶠ N in atTop, ∀ y ∈ D N, Integrable (fun ω ↦ g (X N y ω)) (P N)) ∧
    Integrable (fun ω ↦ g (Y ω)) P₀ ∧
    Tendsto (fun N ↦ ∫ ω, E N g ω ∂P N) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))

theorem averageConvergence_of_pure {A I Ω Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N)
    {P : ℕ → Measure Ω} {D : ℕ → Set I} {X : ℕ → I → Ω → A}
    {E : ℕ → (A → ℝ) → Ω → ℝ} {P₀ : Measure Ω₀} {Y : Ω₀ → A}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ((∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) →
      AverageConvergence (P ∘ s) (D ∘ s) (X ∘ s) (E ∘ s) P₀ Y) :
    AverageConvergence P D X E P₀ Y := by
  refine ⟨eventually_of_pure hν (fun s hs hv ↦ (h s hs hv).measurable),
    fun g ↦ tendsto_of_pure hν (fun s hs hv ↦ (h s hs hv).bounded g), ?_⟩
  intro g hg hpoly
  obtain ⟨s, hs, hv⟩ := exists_strictMono_viscosity_subseq ν hν
  exact ⟨eventually_of_pure hν (fun t ht hv' ↦ ((h t ht hv').polynomial g hg hpoly).1),
    ((h s hs.tendsto_atTop hv).polynomial g hg hpoly).2.1,
    tendsto_of_pure hν (fun t ht hv' ↦ ((h t ht hv').polynomial g hg hpoly).2.2)⟩

theorem averageConvergence_transfer {A I Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace Ω₀]
    {P : ℕ → Measure (Env d)} {D : ℕ → Set I} {X : ℕ → I → Env d → A}
    {Z : ℕ → I → (ℤ → ShellField d) → A} {E : ℕ → (A → ℝ) → Env d → ℝ}
    {F : ℕ → (A → ℝ) → (ℤ → ShellField d) → ℝ} {P₀ : Measure Ω₀} {Y : Ω₀ → A}
    (hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ y ∈ D N, X N y ω = Z N y (envEquiv ω))
    (havg : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ g, E N g ω = F N g (envEquiv ω))
    (hl : AverageConvergence (fun N ↦ (P N).map envEquiv) D Z F P₀ Y) :
    AverageConvergence P D X E P₀ Y := by
  have he (g : A → ℝ) : (fun N ↦ ∫ ω, F N g ω ∂(P N).map envEquiv) =ᶠ[atTop]
      fun N ↦ ∫ ω, E N g ω ∂P N := by
    filter_upwards [havg] with N hN
    rw [integral_map_equiv]
    exact integral_congr_ae (hN.mono fun _ hω ↦ (hω g).symm)
  refine ⟨?_, fun g ↦ (hl.bounded g).congr' (he g), ?_⟩
  · filter_upwards [hl.measurable, hobs] with N hN heq y hy
    exact ((aemeasurable_map_equiv_iff envEquiv).1 (hN y hy)).congr (heq.mono fun _ h ↦ (h y hy).symm)
  · intro g hg hpoly
    obtain ⟨hi, hY, ht⟩ := hl.polynomial g hg hpoly
    refine ⟨?_, hY, ht.congr' (he g)⟩
    filter_upwards [hi, hobs] with N hN heq y hy
    exact ((integrable_map_equiv envEquiv _).1 (hN y hy)).congr (heq.mono fun _ h ↦ congrArg g (h y hy).symm)

theorem averageConvergence_on_cells {A Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace Ω₀]
    {P : ℕ → Measure (Env d)} {m n : ℕ → ℤ} {X : ℕ → (Fin d → ℤ) → Env d → A}
    {Z : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → A} {P₀ : Measure Ω₀} {Y : Ω₀ → A}
    (hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ y ∈ cells d (n N) (m N - 2),
      X N y ω = Z N y (envEquiv ω))
    (hl : AverageConvergence (fun N ↦ (P N).map envEquiv) (fun N ↦ cells d (n N) (m N - 2))
      Z (fun N g ω ↦ avg (cells d (n N) (m N - 2)) fun y ↦ g (Z N y ω)) P₀ Y) :
    AverageConvergence P (fun N ↦ cells d (n N) (m N - 2)) X
      (fun N g ω ↦ avg (cells d (n N) (m N - 2)) fun y ↦ g (X N y ω)) P₀ Y :=
  averageConvergence_transfer hobs
    (hobs.mono fun _ h ↦ h.mono fun _ hω g ↦ avg_congr_on fun y hy ↦ congrArg g (hω y hy)) hl

/-! ### Uniform cell convergence -/

/-- Corollary 3.3(a), a uniform cell. -/
theorem tendsto_cell_uniform_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    let X : ℕ → (Fin d → ℤ) → Env d → Mat d × Mat d := fun N y ω ↦
      cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Y : Ω₀ → Mat d × Mat d := fun ω ↦
        (brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((brownianSL hG₀ lam.toNNReal ω).transpose *
            brownianSL hG₀ lam.toNNReal ω))
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), AEMeasurable (X N y) (P N)) ∧
      (∀ g : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) ∧
      (∀ g : Mat d × Mat d → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) := by
  intro X Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ Y
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot
  let D N := cells d (n N) (m N - 2)
  let E N (g : Mat d × Mat d → ℝ) ω := avg (D N) fun y ↦ g (X N y ω)
  have hC : AverageConvergence P D X E P₀ Y := by
    apply averageConvergence_of_pure hν
    intro s hs hpure
    rcases hpure with hv | hv
    ·
      have hh := library_height_pos hd hγ hcstar.1 hP hs hv hn hlim
      have hm N : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (n (s N) + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N)
      let Z N y := libraryCellPair (M (s N)) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) :=
        Eventually.of_forall fun N ↦ ae_uniform_viscous hd (hγ (s N)) hcstar.1 (hP (s N))
          (hv N) (μE (s N)) (hn (s N))
      have hL := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N)) hm lam hlam hh
        Ω₀ P₀ G₀ (slBrownianToLibrary hG₀)
      apply averageConvergence_on_cells hobs
      refine ⟨?_, ?_, ?_⟩
      · refine Eventually.of_forall fun N y hy ↦ ?_
        change AEMeasurable (fun ω ↦ Z N y ω) _
        rw [cells_eq] at hy
        exact hL.1 N y hy
      · simpa only [avg_eq_library, Z, libraryCellPair, Y, brownianSL_eq, M, model_measure, latticePt_eq, Function.comp_apply] using hL.2.1
      · simp only [avg_eq_library]
        simpa only [cells_eq, Z, libraryCellPair, Y, brownianSL_eq, M, model_measure, latticePt_eq, Function.comp_apply] using hL.2.2
    ·
      have hh := library_height_zero hs hv hn hlim
      have hE : ∀ᶠ N in atTop, IntermittentField.IsEnergyMeasure (M (s N)) (m (s N))
          (μE (s N) ∘ envEquiv.symm) := by
        filter_upwards [hs.eventually hμE] with N hN
        exact model_energy (ν := ν (s N)) hd (hγ (s N)) hcstar.1 (hP (s N)) _ _ (hN (hv N))
      let Z N y := libraryInviscidPair (μE (s N)) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) := by
        filter_upwards [hs.eventually hA] with N hN
        exact ae_uniform_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) hN _ _
      have hL := IntermittentField.tendsto_cell_uniform_inviscid d hd cstar hcstar
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N)) (fun N ↦ μE (s N) ∘ envEquiv.symm)
        hE lam hlam hh Ω₀ P₀ G₀ (slBrownianToLibrary hG₀)
      apply averageConvergence_on_cells hobs
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hL.1] with N hN y hy
        change AEMeasurable (fun ω ↦ Z N y ω) _
        rw [cells_eq] at hy
        exact hN y hy
      · simpa only [avg_eq_library, Z, libraryInviscidPair, Y, brownianSL_eq, M, model_measure, latticePt_eq, Function.comp_apply] using hL.2.1
      · simp only [avg_eq_library]
        simpa only [cells_eq, Z, libraryInviscidPair, Y, brownianSL_eq, M, model_measure, latticePt_eq, Function.comp_apply] using hL.2.2
  exact ⟨hC.measurable, hC.bounded, hC.polynomial⟩

/-! ### Wedge and angle limits -/

/-- Corollary 3.4(b), logarithmic wedge law and all nonnegative moments. -/
theorem tendsto_wedge_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ d) (e : Fin k → Vec d)
    (he : ∀ a b, (e a ⬝ᵥ e b) = if a = b then 1 else 0) :
    let w : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      wedgeNorm fun a ↦ cellValue (ν N) (m N) (latticePt (n N) y) (n N) ω *ᵥ e a
    (∀ g : EReal →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (w N y ω)))) ∂(P N)) atTop
        (𝓝 (∫ x, g (x : EReal)
          ∂gaussianReal (aK d k * lam) (bK d k * lam).toNNReal))) ∧
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2))
          fun y ↦ w N y ω ^ p) ∂(P N)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam)))) := by
  intro w
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot

  let X N y := cellPair (P N) (fun _ ↦ 0) (ν N) (m N) (latticePt (n N) y) (n N)
  let observable (B : Mat d) := wedgeNorm (fun a ↦ B *ᵥ e a)
  have hX N y ω : w N y ω = observable (X N y ω).1 := by
    rw [first_cellPair]
  have hPure (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hpure : (∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) :
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n (s N)) (m (s N) - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (w (s N) y ω)))) ∂P (s N)) atTop
          (𝓝 (∫ x, g (x : EReal) ∂gaussianReal (aK d k * lam) (bK d k * lam).toNNReal))) ∧
      ∀ p : ℝ, 0 ≤ p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n (s N)) (m (s N) - 2))
          fun y ↦ w (s N) y ω ^ p) ∂P (s N)) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam)))) := by
    rcases hpure with hv | hv
    ·
      have hh := library_height_pos hd hγ hcstar.1 hP hs hv hn hlim
      have hm N : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (n (s N) + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N)
      let Z N y := libraryCellPair (M (s N)) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) :=
        Eventually.of_forall fun N ↦ ae_uniform_viscous hd (hγ (s N)) hcstar.1 (hP (s N))
          (hv N) (fun _ ↦ 0) (hn (s N))
      have hL := IntermittentField.tendsto_wedge d hd cstar hcstar R
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N)) hm
        lam hlam hh k hk e he
      refine ⟨?_, ?_⟩
      · intro g
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_integral_eq h (fun B ↦ g (ENNReal.log (ENNReal.ofReal (observable B.1))))).symm) ?_
        simpa only [Z, libraryCellPair, observable, avg_eq_library, wedgeNorm, aK, bK, growthExponent, MatrixChaos.wedgeNorm, MatrixChaos.aK, MatrixChaos.bK, AnomalousScaling.growthExponent, M, model_measure, latticePt_eq, Function.comp_apply, matVecMul_eq] using hL.1 g
      · intro p hp
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_lintegral_eq h (fun B ↦ observable B.1 ^ p)).symm) ?_
        simpa only [Z, libraryCellPair, observable, avg_eq_library, wedgeNorm, aK, bK, growthExponent, MatrixChaos.wedgeNorm, MatrixChaos.aK, MatrixChaos.bK, AnomalousScaling.growthExponent, M, model_measure, latticePt_eq, Function.comp_apply, matVecMul_eq] using hL.2 p hp
    ·
      have hh := library_height_zero hs hv hn hlim
      let Z N y := libraryInviscidPair (d := d) (fun _ ↦ 0) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) := by
        filter_upwards [hs.eventually hA] with N hN
        exact ae_uniform_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (fun _ ↦ 0) hN _ _
      have hL := IntermittentField.tendsto_wedge_inviscid d hd cstar hcstar
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N))
        lam hlam hh k hk e he
      refine ⟨?_, ?_⟩
      · intro g
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_integral_eq h (fun B ↦ g (ENNReal.log (ENNReal.ofReal (observable B.1))))).symm) ?_
        simpa only [Z, libraryInviscidPair, observable, avg_eq_library, wedgeNorm, aK, bK, growthExponent, MatrixChaos.wedgeNorm, MatrixChaos.aK, MatrixChaos.bK, AnomalousScaling.growthExponent, M, model_measure, latticePt_eq, Function.comp_apply, matVecMul_eq] using hL.1 g
      · intro p hp
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_lintegral_eq h (fun B ↦ observable B.1 ^ p)).symm) ?_
        simpa only [Z, libraryInviscidPair, observable, avg_eq_library, wedgeNorm, aK, bK, growthExponent, MatrixChaos.wedgeNorm, MatrixChaos.aK, MatrixChaos.bK, AnomalousScaling.growthExponent, M, model_measure, latticePt_eq, Function.comp_apply, matVecMul_eq] using hL.2 p hp
  exact ⟨fun g ↦ tendsto_of_pure hν (fun s hs hv ↦ (hPure s hs hv).1 g),
    fun p hp ↦ tendsto_of_pure hν (fun s hs hv ↦ (hPure s hs hv).2 p hp)⟩

/-- Corollary 3.4(c), law and limiting mean of the log-sine of the angle. -/
theorem tendsto_log_sin_angle_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e₁ e₂ : Vec d) (he : (e₁ ⬝ᵥ e₁) = 1 ∧ (e₂ ⬝ᵥ e₂) = 1 ∧ (e₁ ⬝ᵥ e₂) = 0)
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀ ∧ θ₀ ≤ Real.pi) :
    let θQ : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      let B := cellValue (ν N) (m N) (latticePt (n N) y) (n N) ω
      cellAngle θ₀ (B *ᵥ e₁) (B *ᵥ e₂)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let θ : Ω₀ → ℝ := fun ω ↦
        cellAngle θ₀ (brownianSL hG₀ lam.toNNReal ω *ᵥ e₁)
          (brownianSL hG₀ lam.toNNReal ω *ᵥ e₂)
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
            (fun y ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (θQ N y ω))))) ∂(P N))
          atTop (𝓝 (∫ ω, g (ENNReal.log (ENNReal.ofReal (Real.sin (θ ω)))) ∂P₀))) ∧
      Integrable (fun ω ↦ Real.log (Real.sin (θ ω))) P₀ ∧
      ∫ ω, Real.log (Real.sin (θ ω)) ∂P₀ = -(d * lam) / ((d - 1) * (d + 2)) := by
  intro θQ Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ θ
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot

  let X N y := cellPair (P N) (fun _ ↦ 0) (ν N) (m N) (latticePt (n N) y) (n N)
  let observable (B : Mat d) := cellAngle θ₀ (B *ᵥ e₁) (B *ᵥ e₂)
  have hX N y ω : θQ N y ω = observable (X N y ω).1 := by
    rw [first_cellPair]
  have hPure (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hpure : (∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) :
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n (s N)) (m (s N) - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (θQ (s N) y ω))))) ∂P (s N))
          atTop (𝓝 (∫ ω, g (ENNReal.log (ENNReal.ofReal (Real.sin (θ ω)))) ∂P₀))) ∧
      Integrable (fun ω ↦ Real.log (Real.sin (θ ω))) P₀ ∧
      ∫ ω, Real.log (Real.sin (θ ω)) ∂P₀ = -(d * lam) / ((d - 1) * (d + 2)) := by
    rcases hpure with hv | hv
    ·
      have hh := library_height_pos hd hγ hcstar.1 hP hs hv hn hlim
      have hm N : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (n (s N) + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N)
      let Z N y := libraryCellPair (M (s N)) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) :=
        Eventually.of_forall fun N ↦ ae_uniform_viscous hd (hγ (s N)) hcstar.1 (hP (s N))
          (hv N) (fun _ ↦ 0) (hn (s N))
      have hL := IntermittentField.tendsto_log_sin_angle d hd cstar hcstar R
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N)) hm
        lam hlam hh e₁ e₂ he θ₀ hθ₀ Ω₀ P₀ G₀ (slBrownianToLibrary hG₀)
      refine ⟨?_, ?_⟩
      · intro g
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_integral_eq h (fun B ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (observable B.1)))))).symm) ?_
        simp only [Z, libraryCellPair, observable, avg_eq_library, θ, brownianSL_eq, latticePt_eq]
        convert hL.1 g using 1 <;> rfl
      · simp only [θ, brownianSL_eq]
        convert hL.2 using 1 <;> rfl
    ·
      have hh := library_height_zero hs hv hn hlim
      let Z N y := libraryInviscidPair (d := d) (fun _ ↦ 0) (m (s N)) (latticePt (n (s N)) y) (n (s N))
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ cells d (n (s N)) (m (s N) - 2),
          X (s N) y ω = Z N y (envEquiv ω) := by
        filter_upwards [hs.eventually hA] with N hN
        exact ae_uniform_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (fun _ ↦ 0) hN _ _
      have hL := IntermittentField.tendsto_log_sin_angle_inviscid d hd cstar hcstar
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hn (s N))
        lam hlam hh e₁ e₂ he θ₀ hθ₀ Ω₀ P₀ G₀ (slBrownianToLibrary hG₀)
      refine ⟨?_, ?_⟩
      · intro g
        simp only [hX]
        refine Tendsto.congr' (hobs.mono fun N h ↦ (avg_integral_eq h (fun B ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (observable B.1)))))).symm) ?_
        simp only [Z, libraryInviscidPair, observable, avg_eq_library, θ, brownianSL_eq, latticePt_eq]
        convert hL.1 g using 1 <;> rfl
      · simp only [θ, brownianSL_eq]
        convert hL.2 using 1 <;> rfl
  obtain ⟨s, hs, hv⟩ := exists_strictMono_viscosity_subseq ν hν
  exact ⟨fun g ↦ tendsto_of_pure hν (fun t ht hv' ↦ (hPure t ht hv').1 g),
    (hPure s hs.tendsto_atTop hv).2⟩

/-! ### Nested and separated cells -/

end IFC
end
end IntermittencyChallenge
end
