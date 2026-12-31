module
public import QuenchedIntermittencyChallenges.«IF-D».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import MatrixChaos.Frozen.Defs.radialHarmonic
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
/-! Proofs and transport lemmas for the standalone Challenge. -/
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

abbrev LibEnv (d : ℕ) := ℤ → ShellField d

theorem toLibBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℝ≥0 → Ω → Mat d} {a b : ℝ} (h : IsSlBrownian P G a b) :
    MatrixChaos.IsSlBrownian P G a b :=
  ⟨h.measurable, h.continuous, h.zero, h.traceless, h.gaussian, h.indepIncrements, h.cov⟩

def RootedMetricTree.toLib {k : ℕ} (T : RootedMetricTree k) :
    MatrixChaos.RootedMetricTree k :=
  ⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩

def SamplingTree.toLib {V : ℕ} (S : SamplingTree d V) :
    IntermittentField.SamplingTree d V where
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
  addr_mem w a h := cells_eq _ _ ▸ S.addr_mem w a h
  addr_sibling := S.addr_sibling
  addr_parent := S.addr_parent

private theorem samplingLaw_iff {V : ℕ} (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ)) :
    S.IsSamplingLaw π ↔ S.toLib.IsSamplingLaw π := by
  classical
  simp only [SamplingTree.IsSamplingLaw, IntermittentField.SamplingTree.IsSamplingLaw]
  have hk (q : Fin V → Fin d → ℤ) (w : Fin V) : S.kernel q w = S.toLib.kernel q w := by
    simp only [SamplingTree.kernel, IntermittentField.SamplingTree.kernel, SamplingTree.toLib, cells_eq]
    by_cases hw : w = S.root
    · simp only [hw, ite_true]
    · simp only [hw, ite_false]
      cases S.addr w <;> rfl
  simp only [hk]

theorem brownianSL_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℝ≥0 → Ω → Mat d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) : brownianSL P G t = MatrixChaos.brownianSL (toLibBrownian hG) t := by
  have hex := MatrixChaos.existsUnique_tendstoInL2_eulerProductRight (toLibBrownian hG) t
  exact hex.unique (Classical.epsilon_spec hex.exists) (Classical.choose_spec hex.exists)

theorem ae_inviscid_from_anchor {γ cstar γA : ℝ} (hd : 2 ≤ d) (hc : 0 < cstar)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hγA : γ ≤ γA)
    (hA : letI : NeZero d := ⟨by omega⟩
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d,
      AnomalousScaling.IsShellModel M γ cstar → AnomalousScaling.IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u)
    {P : Measure (Env d)} (hP : IsShellModel P γ cstar) (hRot : IsRotationInvariant P) :
    let : NeZero d := ⟨by omega⟩
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω) := by
  let : NeZero d := ⟨by omega⟩
  exact ae_inviscidCellMatrix hd hγ hc one_pos hP
    (hA γ hγ.1 hγA _ (isShellModel_toModel hd hγ hc one_pos hP)
      (isRotationInvariant_toModel hd hγ hc one_pos hP hRot))

theorem avg_eq (n k : ℤ) (f : (Fin d → ℤ) → ℝ) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k)
      (fun z ↦ f z) := by
  rw [cells_eq, avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

theorem avg_congr (s : Set (Fin d → ℤ)) {f g : (Fin d → ℤ) → ℝ}
    (h : ∀ y ∈ s, f y = g y) : avg s f = avg s g := by
  unfold avg
  congr 1
  simp only [← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun y ↦ h y y.property

theorem cell_subset {n m : ℤ} (h : n ≤ m - 2)
    {y : Fin d → ℤ} (hy : y ∈ cells d n (m - 2)) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m := by
  rw [cells_eq] at hy
  rw [cube_eq, cube_eq]
  have hz : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  rw [← hz]
  exact AnomalousScaling.cell_subset_cube (by omega) (by simpa only [sub_zero] using hy)

theorem point_cell_subset {n m : ℤ} (hn : n ≤ m - 2) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) (m - 2)) : cube (latticePt n (cellOf n x)) n ⊆ cube (0 : Vec d) m := by
  apply cell_subset hn
  rw [cells_eq, cube_eq] at *
  exact IntermittentField.gndesc_cellOf_mem hn hx

theorem lintegral_transport {P : Measure (Env d)} {f : Env d → ℝ≥0∞}
    {g : LibEnv d → ℝ≥0∞} (h : f =ᵐ[P] fun ω ↦ g (envEquiv ω)) :
    (∫⁻ ω, f ω ∂P) = ∫⁻ ω, g ω ∂P.map envEquiv := by
  rw [lintegral_map_equiv]
  exact lintegral_congr_ae h

theorem integral_transport {P : Measure (Env d)} {f : Env d → ℝ} {g : LibEnv d → ℝ}
    (h : f =ᵐ[P] fun ω ↦ g (envEquiv ω)) :
    (∫ ω, f ω ∂P) = ∫ ω, g ω ∂P.map envEquiv := by
  rw [integral_map_equiv]
  exact integral_congr_ae h

theorem integrable_transport {P : Measure (Env d)} {f : Env d → ℝ} {g : LibEnv d → ℝ}
    (h : f =ᵐ[P] fun ω ↦ g (envEquiv ω)) (hg : Integrable g (P.map envEquiv)) :
    Integrable f P :=
  (envEquiv.measurableEmbedding.integrable_map_iff.1 hg).congr h.symm

theorem variance_transport {P : Measure (Env d)} {f : Env d → ℝ} {g : LibEnv d → ℝ}
    (h : f =ᵐ[P] fun ω ↦ g (envEquiv ω)) :
    variance f P = variance g (P.map envEquiv) := by
  rw [variance_congr h, variance_map_equiv]
  rfl

theorem eLpNorm_transport {P : Measure (Env d)} {f : Env d → ℝ} {g : LibEnv d → ℝ}
    (h : f =ᵐ[P] fun ω ↦ g (envEquiv ω)) :
    eLpNorm f 2 P = eLpNorm g 2 (P.map envEquiv) := by
  rw [eLpNorm_congr_ae h, envEquiv.measurableEmbedding.eLpNorm_map_measure]
  rfl

/-- Every cofinal sequence has a cofinal refinement staying in an eventual set and
with viscosity entirely positive or entirely zero. -/
theorem pure_refinement {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N)
    {ok : ℕ → Prop} (hok : ∀ᶠ N in atTop, ok N)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ N, ok (j (k N))) ∧
      ((∀ N, 0 < ν (j (k N))) ∨ ∀ N, ν (j (k N)) = 0) := by
  obtain ⟨l, hl, hok'⟩ := exists_seq_forall_of_frequently (hj.eventually hok).frequently
  obtain ⟨k, hk, hs⟩ := exists_strictMono_viscosity_subseq (fun N ↦ ν (j (l N)))
    (fun N ↦ hν (j (l N)))
  exact ⟨l ∘ k, hl.comp hk.tendsto_atTop, fun N ↦ hok' (k N), hs⟩

theorem mixed_eventually {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N)
    {ok p : ℕ → Prop} (hok : ∀ᶠ N in atTop, ok N)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ N, ok (k N)) →
      ((∀ N, 0 < ν (k N)) ∨ ∀ N, ν (k N) = 0) → ∀ᶠ N in atTop, p (k N)) :
    ∀ᶠ N in atTop, p N := by
  by_contra hn
  obtain ⟨j, hj, hjp⟩ := exists_seq_forall_of_frequently (show ∃ᶠ N in atTop, ¬p N from by simpa [Filter.Frequently] using hn)
  obtain ⟨k, hk, hkok, hks⟩ := pure_refinement hν hok j hj
  obtain ⟨N, hN⟩ := (h (j ∘ k) (hj.comp hk) hkok hks).exists
  exact hjp (k N) hN

theorem mixed_tendsto {α : Type*} {f : ℕ → α} {l : Filter α} {ν : ℕ → ℝ}
    (hν : ∀ N, 0 ≤ ν N) {ok : ℕ → Prop} (hok : ∀ᶠ N in atTop, ok N)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ N, ok (k N)) →
      ((∀ N, 0 < ν (k N)) ∨ ∀ N, ν (k N) = 0) → Tendsto (f ∘ k) atTop l) :
    Tendsto f atTop l := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨k, hk, hkok, hks⟩ := pure_refinement hν hok j hj
  exact ⟨k, h (j ∘ k) (hj.comp hk) hkok hks⟩

theorem positive_tendsto {α : Type*} {f : ℕ → α} {l : Filter α} {ν : ℕ → ℝ}
    {ok : ℕ → Prop} (hok : ∀ᶠ N in atTop, ok N)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ N, ok (k N)) →
      (∀ N, 0 < ν (k N)) → Tendsto (f ∘ k) atTop l) :
    Tendsto f (atTop ⊓ 𝓟 {N | 0 < ν N}) l := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  have hj' := tendsto_inf.1 hj
  have hv : ∀ᶠ N in atTop, 0 < ν (j N) := hj'.2.eventually (mem_principal_self _)
  obtain ⟨k, hk, hk'⟩ := exists_seq_forall_of_frequently ((hj'.1.eventually hok).and hv).frequently
  exact ⟨k, h (j ∘ k) (hj'.1.comp hk) (fun N ↦ (hk' N).1) (fun N ↦ (hk' N).2)⟩

theorem eventually_small {γ : ℕ → ℝ} (hγ0 : Tendsto γ atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N in atTop, γ N ≤ a :=
  (hγ0.eventually (gt_mem_nhds ha)).mono fun _ h ↦ le_of_lt h


theorem avg_transport {P : Measure (Env d)} {n m : ℤ}
    {X : (Fin d → ℤ) → Env d → Mat d} {Y : (Fin d → ℤ) → LibEnv d → Mat d}
    (h : ∀ᵐ ω ∂P, ∀ y ∈ cells d n (m - 2), X y ω = Y y (envEquiv ω))
    (g : Mat d → ℝ) :
    (∫ ω, avg (cells d n (m - 2)) (fun y ↦ g (X y ω)) ∂P) =
    ∫ ω, AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n (m - 2))
      (fun y ↦ g (Y y ω)) ∂P.map envEquiv := by
  apply integral_transport
  filter_upwards [h] with ω hω
  exact (avg_congr _ fun y hy ↦ congrArg g (hω y hy)).trans (avg_eq _ _ _)

theorem ae_positive_matrix {γ cstar ν : ℝ} (hd : 2 ≤ d) (hc : 0 < cstar)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hv : 0 < ν)
    {P : Measure (Env d)} (hP : IsShellModel P γ cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d), cube c n ⊆ cube (0 : Vec d) m →
      genealogyMatrix ν m c n ω =
        IntermittentField.cubeMatrix hv m 0 (AnomalousScaling.cube c n) (envEquiv ω) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [ae_cellMatrix hd hγ hc hv hP] with ω hω m n c hQ
  rw [genealogyMatrix, ite_eq_left hv, hω m _ hQ, cube_eq]

theorem radialHarmonic_eq (p : ℝ) (h : Vec d → ℝ) (x : Vec d) :
    radialHarmonic p h x = MatrixChaos.radialHarmonic p h x := by
  have hx : vnorm x = MatrixChaos.euclidNorm x := by
    change Homogenization.Book.Ch02.vecNorm x = Real.sqrt (Homogenization.vecNormSq x)
    rw [← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  simp only [radialHarmonic, MatrixChaos.radialHarmonic, hx]


theorem ae_positive_pair {γ cstar ν : ℝ} (hd : 2 ≤ d) (hc : 0 < cstar)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hv : 0 < ν)
    {P : Measure (Env d)} (hP : IsShellModel P γ cstar)
    (μ : Env d → VectorMeasure (Vec d) (Mat d)) :
    letI : NeZero d := ⟨by omega⟩
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d), cube c n ⊆ cube (0 : Vec d) m →
      cellPair P μ ν m c n ω =
        (IntermittentField.cubeMatrix hv m 0 (AnomalousScaling.cube c n) (envEquiv ω),
          IntermittentField.energyTensor (toModel hd hγ hc hv hP) m (AnomalousScaling.cube c n)
            (envEquiv ω)) := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [ae_cellMatrix hd hγ hc hv hP, ae_energyTensor hd hγ hc hv hP] with ω hB hE m n c hQ
  rw [cellPair, ite_eq_left hv, hB m _ hQ, hE m _ hQ, cube_eq]

theorem ae_zero_pair {P : Measure (Env d)} {ν : ℝ} (hv : ν = 0)
    (μ : Env d → VectorMeasure (Vec d) (Mat d)) [NeZero d]
    (hB :
      ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
        inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω)) :
    ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d), cellPair P μ ν m c n ω =
      (IntermittentField.inviscidCellMatrix m c n (envEquiv ω),
        (volume (AnomalousScaling.cube c n)).toReal⁻¹ • μ ω (AnomalousScaling.cube c n)) := by
  subst ν
  filter_upwards [hB] with ω hω m n c
  simp only [cellPair, lt_irrefl, ite_false, cube_eq, hω]

private theorem joint_lintegral_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure (Env d)} {f : Ω → Env d → ℝ≥0∞} {g : Ω → LibEnv d → ℝ≥0∞}
    (h : ∀ᵐ u ∂μ, ∀ᵐ ω ∂P, f u ω = g u (envEquiv ω)) :
    (∫⁻ u, ∫⁻ ω, f u ω ∂P ∂μ) = ∫⁻ u, ∫⁻ ω, g u ω ∂P.map envEquiv ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [h] with u hu
  exact lintegral_transport hu

private theorem sampling_cell_subset {V : ℕ} (S : IntermittentField.SamplingTree d V)
    (π : PMF (Fin V → Fin d → ℤ)) (hπ : S.IsSamplingLaw π) :
    ∀ᵐ q ∂π.toMeasure, ∀ v, S.cell q v ⊆ AnomalousScaling.cube 0 S.outer := by
  classical
  have hfull : ∀ᵐ q ∂π.toMeasure, q ∈ π.support := by
    rw [ae_iff]
    exact (π.toMeasure_apply_eq_zero_iff π.support_countable.measurableSet.compl).2 disjoint_compl_right
  filter_upwards [hfull] with q hq v
  have hkn (w : Fin V) : S.kernel q w ≠ 0 := by
    intro hz
    exact (PMF.mem_support_iff _ _).1 hq
      ((hπ q).trans (Finset.prod_eq_zero (Finset.mem_univ w) hz))
  have hstep (w : Fin V) : S.cell q w ⊆ S.cell q (S.parent w) := by
    by_cases hw : w = S.root
    · simp [hw, S.parent_root]
    · obtain ⟨z, hz, heq, _⟩ := IntermittentField.SamplingTree.gnhier_kernel_nonroot S q hw (hkn w)
      exact IntermittentField.SamplingTree.gnhier_cell_sub S hz q heq (S.scale_lt w hw).le
  have hopen : S.cell q S.root ⊆ AnomalousScaling.cube 0 S.outer := by
    rw [← cube_eq]
    change AnomalousScaling.cube (AnomalousScaling.latticePt (S.scale S.root) (q S.root))
      (S.scale S.root) ⊆ cube (0 : Vec d) S.outer
    rw [← cube_eq]
    exact cell_subset (S.scale_le _) (cells_eq _ _ ▸ (IntermittentField.SamplingTree.gnhier_kernel_root S q (hkn _)).1)
  obtain ⟨k, hk⟩ := S.reach_root v
  have hiter (j : ℕ) : S.cell q v ⊆ S.cell q (S.parent^[j] v) := by
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep _)
  exact (hiter k).trans (hk.symm ▸ hopen)

private theorem nested_cell_subset {n k : ℤ} (hn : n ≤ k) {u y : Fin d → ℤ}
    (hy : y - (3 : ℤ) ^ (k - n).toNat • u ∈ AnomalousScaling.cellIndex d n k) :
    cube (latticePt n y) n ⊆ cube (latticePt k u) k := by
  rw [cube_eq, cube_eq]
  have h := IntermittentField.gndesc_cube_subset_cell hn hy
  have he : AnomalousScaling.latticePt n ((3 : ℤ) ^ (k - n).toNat • u) = latticePt k u := by
    ext i
    change (3 : ℝ) ^ n * (((3 : ℤ) ^ (k - n).toNat * u i : ℤ) : ℝ) =
      (3 : ℝ) ^ k * (u i : ℝ)
    push_cast
    rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hn),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
  exact he ▸ h

theorem ae_positive_density {γ cstar ν : ℝ} (hd : 2 ≤ d) (hc : 0 < cstar)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hv : 0 < ν)
    {P : Measure (Env d)} (hP : IsShellModel P γ cstar) (m : ℤ) (e : Vec d) :
    letI : NeZero d := ⟨by omega⟩
    let U := AnomalousScaling.cube (0 : Vec d) m
    let hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
    ∀ᵐ ω ∂P, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      (effectiveDiffusivity P ν m)⁻¹ * (ν * vnorm ((solution (cube 0 m) (coeffField ν m ω) e).2 x) ^ 2) =
      (AnomalousScaling.sigmaBar (toModel hd hγ hc hv hP) m)⁻¹ * (ν *
        Homogenization.vecNormSq (AnomalousScaling.solutionGrad U hU
          (AnomalousScaling.coeffField ν m (envEquiv ω))
          (AnomalousScaling.coeffField_isUniformlyElliptic hv m (envEquiv ω) hU.2.1) e 0 x)) := by
  let : NeZero d := ⟨by omega⟩
  dsimp only
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω
  have hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
  have hA := AnomalousScaling.coeffField_isUniformlyElliptic hv m (envEquiv ω) hU.2.1
  have hcoeff := funext (hω ν m)
  rw [cube_eq, ← hcoeff, effectiveDiffusivity_eq hd hγ hc hv hP]
  have hS := isSolution_solution hU hA e
  filter_upwards [(Bridge.IsSolution.ae_eq hU hA hS).2] with x hx
  rw [hx]
  congr 1
  exact congrArg (ν * ·) (Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq _)

theorem product_density_congr [NeZero d] {m : ℤ} {A : Set (Vec d × Vec d)}
    {f g : Vec d → ℝ} (hA : A ⊆ cube (0 : Vec d) m ×ˢ cube (0 : Vec d) m)
    (hfg : f =ᵐ[volume.restrict (cube (0 : Vec d) m)] g) :
    (∫ z in A, f z.1 * f z.2) = ∫ z in A, g z.1 * g z.2 := by
  have hU : MeasurableSet (cube (0 : Vec d) m) := by
    rw [cube_eq]
    exact (AnomalousScaling.cube_isDomain 0 m).1.measurableSet
  have hfg' := (ae_restrict_iff' hU).1 hfg
  have h1 := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Vec d)))).ae hfg'
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))).ae hfg'
  have hp : ∀ᵐ z ∂(volume : Measure (Vec d × Vec d)), z ∈
      cube (0 : Vec d) m ×ˢ cube (0 : Vec d) m → f z.1 * f z.2 = g z.1 * g z.2 := by
    filter_upwards [h1, h2] with z h1z h2z hz
    rw [h1z hz.1, h2z hz.2]
  apply integral_congr_ae
  exact (ae_restrict_iff' (hU.prod hU)).2 hp |>.filter_mono
    (ae_mono (Measure.restrict_mono hA le_rfl))

theorem avg_eq_of (n k : ℤ) {f : (Fin d → ℤ) → ℝ}
    {g : AnomalousScaling.cellIndex d n k → ℝ} (h : ∀ y : AnomalousScaling.cellIndex d n k, f y = g y) :
    avg (cells d n k) f = AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d n k) g := by
  rw [avg_eq]
  unfold AnomalousScaling.cellAvg
  congr 1
  exact finsum_congr h
/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ]. -/
theorem exists_isShellModel_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells_proof (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed_proof (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP

/-- The mean Dirichlet energy defines the effective diffusivity uniquely. -/
theorem existsUnique_effectiveDiffusivity_proof (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  let : NeZero d := ⟨by omega⟩
  let s := AnomalousScaling.sigmaBar (toModel hd hγ hcstar hν hP) m
  have hs := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  let e : Vec d := Pi.single ⟨0, by omega⟩ 1
  have he : vnorm e = 1 := by simp [e, vnorm]
  exact (ENNReal.ofReal_eq_ofReal_iff ht.1.le hs.1.le).mp
    (tendsto_nhds_unique (ht.2 e he) (hs.2 e he))

/-- The inviscid solution exists uniquely, almost surely, for sufficiently small `γ`. -/
theorem existsUnique_isInviscidLimit_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, H⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), fun γ hγ hle P hP hR ↦ ?_⟩
  have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hle.trans (min_le_right _ _)⟩
  have h := H γ hγ (hle.trans (min_le_left _ _)) _ (isShellModel_toModel hd hγ' hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hγ' hcstar.1 one_pos hP hR)
  filter_upwards [ae_of_lib hd hγ' hcstar.1 one_pos hP h, ae_isInviscidLimit_iff hd hγ' hcstar.1 hP]
    with ω hω hiff m ξ
  obtain ⟨u, hu, hun⟩ := hω m ξ
  exact ⟨u, (hiff m ξ u).2 hu, fun v hv ↦ hun v ((hiff m ξ v).1 hv)⟩

/-- The path used for the height and the ordered product is unique. -/
theorem treePath_wellPosed_proof {k : ℕ} (T : RootedMetricTree k) (v : T.V) :
    ∃! p : T.G.Walk T.root v, p.IsPath := by
  exact T.isTree.existsUnique_path T.root v

/-- The dyadic Euler products defining the Brownian flow have a unique limit. -/
theorem brownianSL_wellPosed_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℝ≥0 → Ω → Mat d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G t (2 ^ n)) atTop L := by
  exact MatrixChaos.existsUnique_tendstoInL2_eulerProductRight (toLibBrownian hG) t

/-- Non-vacuity of the limiting Brownian process. -/
theorem exists_isSlBrownian_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (G : ℝ≥0 → Ω → Mat d), IsProbabilityMeasure P ∧ IsSlBrownian P G (1 / 2) (1 / 2) := by
  obtain ⟨Ω, mΩ, P, G, hP, hG⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨Ω, mΩ, P, G, hP,
    ⟨hG.measurable, hG.continuous, hG.zero, hG.traceless, hG.gaussian, hG.indepIncrements, hG.cov⟩⟩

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
  obtain ⟨Ω, mΩ, P, Ξ, hP, hΞ⟩ := MatrixChaos.exists_isEdgeFamily (T.toLib) Y
  exact ⟨Ω, mΩ, P, Ξ, hP, ⟨hΞ.indep, hΞ.law⟩⟩

/-- The law of the cells sampled from any sampling tree exists. -/
theorem exists_isSamplingLaw_proof {V : ℕ} (S : SamplingTree d V) : ∃ π, S.IsSamplingLaw π := by
  obtain ⟨π, hπ⟩ := S.toLib.exists_isSamplingLaw
  exact ⟨π, (samplingLaw_iff S π).2 hπ⟩

/-- A compact energy measure exists almost surely in the small-`γ` regime. -/
theorem exists_isEnergyMeasure_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  obtain ⟨a, ha, H⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min a (1 / 4), lt_min ha (by norm_num), fun γ hγ hle P hP hR m ↦ ?_⟩
  have hγ' : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hle.trans (min_le_right _ _)⟩
  obtain ⟨μ, hμ⟩ := (H γ hγ (hle.trans (min_le_left _ _)) _
    (isShellModel_toModel hd hγ' hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hγ' hcstar.1 one_pos hP hR)).1 m
  exact ⟨μ ∘ envEquiv, (isEnergyMeasure_iff hd hγ' hcstar.1 one_pos hP m _).2
    (by simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hμ)⟩

-- Use Mathlib's product measurable space in the exported statements.
attribute [-instance] Homogenization.instMeasurableSpaceVec

open Classical in
/-- Corollary 3.4(a), translated sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_translated_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (ν N) (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)))
    (e : Vec d) (he : vnorm e = 1) :
    IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ T : RootedMetricTree k, T.height = (fun i ↦ lam i i) → T.branchHeight = lam →
    ∀ p q : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, vnorm (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) (m N)
            (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i) ω).1) e) ^ p i)
          ∂(P N) ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, dotProduct e (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) (m N)
            (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i) ω).2) e) ^ q i)
          ∂(P N) ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) *
            ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1)))))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ j, ok (idx j))
      (hv : (∀ j, 0 < ν (idx j)) ∨ ∀ j, ν (idx j) = 0) :
      IsTreeData (fun i ↦ lam i i) lam ∧
      ∀ T : RootedMetricTree k, T.height = (fun i ↦ lam i i) →
        T.branchHeight = lam →
      ∀ p q : Fin k → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun i ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ v, vnorm (Matrix.mulVec
          ((cellPair (P (idx i)) (μE (idx i)) (ν (idx i)) (m (idx i))
            (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v))) (n (idx i) v) ω).1) e) ^ p v)
          ∂(P (idx i)) ∂μ (idx i)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun i ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ v, dotProduct e (Matrix.mulVec
          ((cellPair (P (idx i)) (μE (idx i)) (ν (idx i)) (m (idx i))
            (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v))) (n (idx i) v) ω).2) e) ^ q v)
          ∂(P (idx i)) ∂μ (idx i)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    have hlim' (v w : Fin k) : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i))
        cstar (m (idx i)) (pairScale (m (idx i)) (r (idx i) v) (r (idx i) w) (n (idx i) v) (n (idx i) w)))
        atTop (𝓝 (lam v w)) :=
      ((hlim v w).comp hi).congr fun i ↦ height_eq _ _ _ (min_le_left _ _)
    have hdens' (i : ℕ) : μ (idx i) ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m (idx i) - 2)))) •
        volume.restrict (AnomalousScaling.cube 0 (m (idx i) - 2)) := by
      simpa only [cube_eq] using hdens (idx i)
    have hr' (i : ℕ) (v : Fin k) : ∀ᵐ u ∂μ (idx i), u + r (idx i) v ∈
        AnomalousScaling.cube 0 (m (idx i) - 2) := by
      simpa only [← cube_eq] using hr (idx i) v
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have hdata := (IntermittentField.tendsto_cells_translated d hd cstar hcstar k hk K R (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        (m ∘ idx) (n ∘ idx) (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i))
        (μ ∘ idx) (fun i ↦ hμ (idx i)) hdens' (r ∘ idx) (fun i ↦ hr0 (idx i)) hr' lam hlim').1
      refine ⟨hdata, ?_⟩
      intro T hT hT' p q hp hq
      have Hlib := IntermittentField.tendsto_moments_translated d hd cstar hcstar k hk K R (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        (m ∘ idx) (n ∘ idx) (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i))
        (μ ∘ idx) (fun i ↦ hμ (idx i)) hdens' (r ∘ idx) (fun i ↦ hr0 (idx i)) hr' lam hlim'
        e he T.toLib hT hT' p q hp hq
      have hPair (i : ℕ) := ae_positive_pair hd hcstar.1 (hγ' i) (hv i) (hP (idx i)) (μE (idx i))
      have hS (i : ℕ) := ae_all_iff.2 (hr (idx i))
      constructor
      · refine Hlib.1.congr fun i ↦ (joint_lintegral_transport ?_).symm
        filter_upwards [hS i] with u hu
        filter_upwards [hPair i] with ω hω
        congr 1
        apply Finset.prod_congr rfl
        intro v _
        rw [congrArg Prod.fst (hω (m (idx i)) (n (idx i) v) (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v))) (point_cell_subset (hn _ _) (hu v)))]
        rfl
      · refine Hlib.2.congr fun i ↦ (joint_lintegral_transport ?_).symm
        filter_upwards [hS i] with u hu
        filter_upwards [hPair i] with ω hω
        congr 1
        apply Finset.prod_congr rfl
        intro v _
        rw [congrArg Prod.snd (hω (m (idx i)) (n (idx i) v) (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v))) (point_cell_subset (hn _ _) (hu v)))]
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
      have hdata := (IntermittentField.tendsto_cells_translated_inviscid d hd cstar hcstar k hk K  (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        (m ∘ idx) (n ∘ idx) (fun i ↦ hn (idx i))
        (μ ∘ idx) (fun i ↦ hμ (idx i)) hdens' (r ∘ idx) (fun i ↦ hr0 (idx i)) hr' E hE lam (fun v w ↦ by simpa only [Function.comp_apply, hv, pairScale, IntermittentField.pairScale] using hlim' v w)).1
      refine ⟨hdata, ?_⟩
      intro T hT hT' p q hp hq
      have Hlib := IntermittentField.tendsto_moments_translated_inviscid d hd cstar hcstar k hk K  (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        (m ∘ idx) (n ∘ idx) (fun i ↦ hn (idx i))
        (μ ∘ idx) (fun i ↦ hμ (idx i)) hdens' (r ∘ idx) (fun i ↦ hr0 (idx i)) hr' E hE lam (fun v w ↦ by simpa only [Function.comp_apply, hv, pairScale, IntermittentField.pairScale] using hlim' v w)
        e he T.toLib hT hT' p q hp hq
      have hB (i : ℕ) := ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))
      have hPair (i : ℕ) := ae_zero_pair (hv i) (μE (idx i)) (hB i)
      constructor
      · refine Hlib.1.congr fun i ↦ (joint_lintegral_transport ?_).symm
        exact Filter.Eventually.of_forall fun u ↦ by
          filter_upwards [hPair i] with ω hω
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          simp only [congrArg Prod.fst (hω (m (idx i)) (n (idx i) v) (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v))))]
          rfl
      · refine Hlib.2.congr fun i ↦ (joint_lintegral_transport ?_).symm
        exact Filter.Eventually.of_forall fun u ↦ by
          filter_upwards [hPair i] with ω hω
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          simp only [congrArg Prod.snd (hω (m (idx i)) (n (idx i) v) (latticePt (n (idx i) v) (cellOf (n (idx i) v) (u + r (idx i) v)))), E, MeasurableEquiv.symm_apply_apply]
          rfl
  obtain ⟨idx, hi, hg, hv⟩ := pure_refinement hν hok id tendsto_id
  refine ⟨(pure idx hi hg hv).1, ?_⟩
  intro T hT hT' p q hp hq
  exact ⟨mixed_tendsto hν hok (fun j hj hgj hvj ↦ ((pure j hj hgj hvj).2 T hT hT' p q hp hq).1),
    mixed_tendsto hν hok (fun j hj hgj hvj ↦ ((pure j hj hgj hvj).2 T hT hT' p q hp hq).2)⟩

open Classical in
/-- Corollary 3.4(a), hierarchical sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_hierarchical_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (ν N) (γ N) cstar ((S N).scale v + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) ((S N).outer) (μE N))
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N))
    (e : Vec d) (he : vnorm e = 1) :
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    IsTreeData lam lam₂ ∧
    ∀ T : RootedMetricTree V, T.height = lam → T.branchHeight = lam₂ →
    ∀ p q : Fin V → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, vnorm (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) ((S N).outer)
            (latticePt ((S N).scale v) (c v)) ((S N).scale v) ω).1) e) ^ p v)
          ∂(P N) ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, dotProduct e (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) ((S N).outer)
            (latticePt ((S N).scale v) (c v)) ((S N).scale v) ω).2) e) ^ q v)
          ∂(P N) ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
    ⨆ u : {u : Fin V // (∃ j : ℕ, (S 0).parent^[j] v = u) ∧ ∃ j : ℕ, (S 0).parent^[j] w = u}, lam u
  change IsTreeData lam lam₂ ∧ _
  have pure (idx : ℕ → ℕ) (hi : Tendsto idx atTop atTop) (hg : ∀ j, ok (idx j))
      (hv : (∀ j, 0 < ν (idx j)) ∨ ∀ j, ν (idx j) = 0) :
      IsTreeData lam lam₂ ∧
      ∀ T : RootedMetricTree V, T.height = lam →
        T.branchHeight = lam₂ →
      ∀ p q : Fin V → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun i ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, vnorm (Matrix.mulVec
          ((cellPair (P (idx i)) (μE (idx i)) (ν (idx i)) ((S (idx i)).outer)
            (latticePt ((S (idx i)).scale v) (c v)) ((S (idx i)).scale v) ω).1) e) ^ p v)
          ∂(P (idx i)) ∂(π (idx i)).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun i ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, dotProduct e (Matrix.mulVec
          ((cellPair (P (idx i)) (μE (idx i)) (ν (idx i)) ((S (idx i)).outer)
            (latticePt ((S (idx i)).scale v) (c v)) ((S (idx i)).scale v) ω).2) e) ^ q v)
          ∂(P (idx i)) ∂(π (idx i)).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
    have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
      ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
    let S' (i : ℕ) := (S (idx i)).toLib
    have hsroot (i : ℕ) : (S' i).root = (S' 0).root := (hroot _).trans (hroot _).symm
    have hspar (i : ℕ) : (S' i).parent = (S' 0).parent := (hpar _).trans (hpar _).symm
    have hsrule (i : ℕ) (v : Fin V) : ((S' i).addr v).isSome = ((S' 0).addr v).isSome :=
      (hrule _ v).trans (hrule _ v).symm
    have hsp (i : ℕ) : (S' i).IsSamplingLaw (π (idx i)) := (samplingLaw_iff _ _).1 (hπ _)
    have hlim' (v : Fin V) : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i))
        cstar (S' i).outer ((S' i).scale v)) atTop (𝓝 (lam v)) :=
      ((hlim v).comp hi).congr fun i ↦ height_eq _ _ _ ((S (idx i)).scale_le v)
    let ancestry (parent : Fin V → Fin V) (v w : Fin V) : ℝ :=
      ⨆ u : {u : Fin V // (∃ j : ℕ, parent^[j] v = u) ∧ ∃ j : ℕ, parent^[j] w = u}, lam u
    have hpar₀ : ancestry (S' 0).parent = lam₂ := congrArg ancestry (hpar _)
    rcases hv with hv | hv
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
      have hdata := (IntermittentField.tendsto_cells_hierarchical d hd cstar hcstar V R Kb (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        S' hsroot hspar hsrule (fun i ↦ hbuf (idx i)) (fun i ↦ hϱ (idx i)) lam hlim' (π ∘ idx) hsp).1
      refine ⟨by change MatrixChaos.IsTreeData lam (ancestry (S' 0).parent) at hdata; rw [hpar₀] at hdata; exact hdata, ?_⟩
      intro T hT hT' p q hp hq
      have Hlib := IntermittentField.tendsto_moments_hierarchical d hd cstar hcstar V R Kb (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        S' hsroot hspar hsrule (fun i ↦ hbuf (idx i)) (fun i ↦ hϱ (idx i)) lam hlim' (π ∘ idx) hsp
        e he T.toLib hT (by change T.branchHeight = ancestry (S' 0).parent; rw [hpar₀]; exact hT') p q hp hq
      have hPair (i : ℕ) := ae_positive_pair hd hcstar.1 (hγ' i) (hv i) (hP (idx i)) (μE (idx i))
      have hS (i : ℕ) := sampling_cell_subset (S' i) (π (idx i)) (hsp i)
      constructor
      · refine Hlib.1.congr fun i ↦ (joint_lintegral_transport ?_).symm
        filter_upwards [hS i] with u hu
        filter_upwards [hPair i] with ω hω
        congr 1
        apply Finset.prod_congr rfl
        intro v _
        rw [congrArg Prod.fst (hω (S (idx i)).outer ((S (idx i)).scale v) (latticePt ((S (idx i)).scale v) (u v)) (by rw [cube_eq, cube_eq]; exact hu v))]
        rfl
      · refine Hlib.2.congr fun i ↦ (joint_lintegral_transport ?_).symm
        filter_upwards [hS i] with u hu
        filter_upwards [hPair i] with ω hω
        congr 1
        apply Finset.prod_congr rfl
        intro v _
        rw [congrArg Prod.snd (hω (S (idx i)).outer ((S (idx i)).scale v) (latticePt ((S (idx i)).scale v) (u v)) (by rw [cube_eq, cube_eq]; exact hu v))]
        rfl
    · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
        isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
      have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
        isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
      let E (i : ℕ) (ω : LibEnv d) := μE (idx i) (envEquiv.symm ω)
      have hE : ∀ᶠ i in atTop, IntermittentField.IsEnergyMeasure (M i) (S (idx i)).outer (E i) := by
        filter_upwards [hi.eventually hμE] with i hi'
        exact (isEnergyMeasure_iff hd (hγ' i) hcstar.1 one_pos (hP (idx i)) _ _).1 (hi' (hv i))
      have hdata := (IntermittentField.tendsto_cells_hierarchical_inviscid d hd cstar hcstar V Kb (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        S' hsroot hspar hsrule (fun i ↦ hbuf (idx i)) E hE lam (fun v ↦ by simpa only [Function.comp_apply, hv, pairScale, IntermittentField.pairScale] using hlim' v) (π ∘ idx) hsp).1
      refine ⟨by change MatrixChaos.IsTreeData lam (ancestry (S' 0).parent) at hdata; rw [hpar₀] at hdata; exact hdata, ?_⟩
      intro T hT hT' p q hp hq
      have Hlib := IntermittentField.tendsto_moments_hierarchical_inviscid d hd cstar hcstar V Kb (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl
        S' hsroot hspar hsrule (fun i ↦ hbuf (idx i)) E hE lam (fun v ↦ by simpa only [Function.comp_apply, hv, pairScale, IntermittentField.pairScale] using hlim' v) (π ∘ idx) hsp
        e he T.toLib hT (by change T.branchHeight = ancestry (S' 0).parent; rw [hpar₀]; exact hT') p q hp hq
      have hB (i : ℕ) := ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))
      have hPair (i : ℕ) := ae_zero_pair (hv i) (μE (idx i)) (hB i)
      constructor
      · refine Hlib.1.congr fun i ↦ (joint_lintegral_transport ?_).symm
        exact Filter.Eventually.of_forall fun u ↦ by
          filter_upwards [hPair i] with ω hω
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          simp only [congrArg Prod.fst (hω (S (idx i)).outer ((S (idx i)).scale v) (latticePt ((S (idx i)).scale v) (u v)))]
          rfl
      · refine Hlib.2.congr fun i ↦ (joint_lintegral_transport ?_).symm
        exact Filter.Eventually.of_forall fun u ↦ by
          filter_upwards [hPair i] with ω hω
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          simp only [congrArg Prod.snd (hω (S (idx i)).outer ((S (idx i)).scale v) (latticePt ((S (idx i)).scale v) (u v))), E, MeasurableEquiv.symm_apply_apply]
          rfl
  obtain ⟨idx, hi, hg, hv⟩ := pure_refinement hν hok id tendsto_id
  refine ⟨(pure idx hi hg hv).1, ?_⟩
  intro T hT hT' p q hp hq
  exact ⟨mixed_tendsto hν hok (fun j hj hgj hvj ↦ ((pure j hj hgj hvj).2 T hT hT' p q hp hq).1),
    mixed_tendsto hν hok (fun j hj hgj hvj ↦ ((pure j hj hgj hvj).2 T hT hT' p q hp hq).2)⟩

open Classical in
/-- Corollary 3.4(a), separated cells, normalized mixed moments in `e.moments.fusion`. -/
theorem tendsto_moments_fusion_proof (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂))
    (e : Vec d) (he : vnorm e = 1) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cells d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cells d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let b : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      vnorm (Matrix.mulVec (genealogyMatrix (ν N) (m N) (latticePt (n₂ N) y) (n₂ N) ω) e)
    let E : ℕ → ((Fin d → ℤ) × (Fin d → ℤ) → Env d → ℝ) → ℝ≥0∞ := fun N f ↦
      ∫⁻ ω, ENNReal.ofReal (avg (cells d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, f c ω) / Nat.card (Pairs N p)) ∂(P N)
    Tendsto (fun N ↦ E N (fun c ω ↦ b N c.1 ω ^ p * b N c.2 ω ^ q) /
        (E N (fun c ω ↦ b N c.1 ω ^ p) * E N (fun c ω ↦ b N c.2 ω ^ q))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (bK d 1 * p * q * lam₁)))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  let ok : ℕ → Prop := fun N ↦ γ N ≤ min a (1 / 4)
  have hok : ∀ᶠ N in atTop, ok N := eventually_small hγ0 (lt_min ha (by norm_num))
  let pairs (N : ℕ) (u : Fin d → ℤ) :=
    IntermittentField.Corollaries.Separated.sepPairs d (n₁ N) (n₂ N) α u
  let pairsC (N : ℕ) (u : Fin d → ℤ) :=
      {c : (Fin d → ℤ) × (Fin d → ℤ) |
        c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • u ∈ cells d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • u ∈ cells d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
  have hpairs : pairs = pairsC := by
    funext N u
    unfold pairs pairsC IntermittentField.Corollaries.Separated.sepPairs
    rw [cells_eq]
    rfl
  let F (ps : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ))) (N : ℕ)
      (f : ℝ → ℝ → ℝ) :=
    ∫⁻ ω, ENNReal.ofReal (avg (cells d (n₁ N) (m N - 2)) fun u ↦
      (∑ᶠ c : ps N u, f (vnorm (genealogyMatrix (ν N) (m N) (latticePt (n₂ N) c.1.1) (n₂ N) ω *ᵥ e))
        (vnorm (genealogyMatrix (ν N) (m N) (latticePt (n₂ N) c.1.2) (n₂ N) ω *ᵥ e))) /
      Nat.card (ps N u)) ∂P N
  let f (N : ℕ) := F pairs N (fun x y ↦ x ^ p * y ^ q) /
    (F pairs N (fun x _ ↦ x ^ p) * F pairs N (fun _ y ↦ y ^ q))
  suffices H : Tendsto f atTop (𝓝 (ENNReal.ofReal (Real.exp (bK d 1 * p * q * lam₁)))) by
    dsimp only [f] at H
    rw [hpairs] at H
    exact H
  apply mixed_tendsto hν hok
  intro idx hi hg hv
  have hγ' (i : ℕ) : 0 < γ (idx i) ∧ γ (idx i) ≤ 1 / 4 :=
    ⟨hγ _, (hg i).trans (min_le_right _ _)⟩
  have hl₁ : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
      (m (idx i)) (n₁ (idx i))) atTop (𝓝 lam₁) :=
    (hlim₁.comp hi).congr fun i ↦ height_eq _ _ _ (hn _).2
  have hl₂ : Tendsto (fun i ↦ IntermittentField.height (ν (idx i)) (γ (idx i)) cstar
      (m (idx i)) (n₂ (idx i))) atTop (𝓝 lam₂) :=
    (hlim₂.comp hi).congr fun i ↦ height_eq _ _ _ (le_trans (hn _).1.le (hn _).2)
  rcases hv with hv | hv
  · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
    have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
      isShellModel_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i))
    have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
      isRotationInvariant_toModel hd (hγ' i) hcstar.1 (hv i) (hP (idx i)) (hRot (idx i))
    have Hlib := IntermittentField.tendsto_moments_fusion d hd cstar hcstar R α hα
      (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n₁ ∘ idx) (n₂ ∘ idx)
      (fun i ↦ hn (idx i)) (fun i ↦ hϱ (idx i)) lam₁ lam₂ hlam hl₁ hl₂ e he p q hp hq
    let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
      IntermittentField.cubeMatrix (hv i) (m (idx i)) 0
        (AnomalousScaling.cube (latticePt (n₂ (idx i)) y) (n₂ (idx i))) ω
    have hF (i : ℕ) (g : ℝ → ℝ → ℝ) : F pairs (idx i) g =
        ∫⁻ ω, ENNReal.ofReal (AnomalousScaling.cellAvg
          (AnomalousScaling.cellIndex d (n₁ (idx i)) (m (idx i) - 2)) fun u ↦
            (∑ᶠ c : pairs (idx i) u, g (vnorm (Y i c.1.1 ω *ᵥ e)) (vnorm (Y i c.1.2 ω *ᵥ e))) /
              Nat.card (pairs (idx i) u)) ∂(M i).P.toMeasure := by
      apply lintegral_transport
      filter_upwards [ae_positive_matrix hd hcstar.1 (hγ' i) (hv i) (hP (idx i))]
        with ω hω
      congr 1
      apply avg_eq_of
      intro u
      have hu : u.1 ∈ cells d (n₁ (idx i)) (m (idx i) - 2) := by
        rw [cells_eq]; exact u.property
      congr 1
      apply finsum_congr
      intro c
      have hcell (y : Fin d → ℤ)
          (hy : y - (3 : ℤ) ^ (n₁ (idx i) - n₂ (idx i)).toNat • u ∈
            AnomalousScaling.cellIndex d (n₂ (idx i)) (n₁ (idx i))) :
          cube (latticePt (n₂ (idx i)) y) (n₂ (idx i)) ⊆ cube (0 : Vec d) (m (idx i)) :=
        (nested_cell_subset (hn (idx i)).1.le hy).trans (cell_subset (hn (idx i)).2 hu)
      rw [hω _ _ _ (hcell _ c.2.1), hω _ _ _ (hcell _ c.2.2.1)]
    exact Hlib.congr fun i ↦ by
      dsimp only [f, Function.comp_apply]
      simp only [hF]
      rfl
  · let M (i : ℕ) := toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
    have hMl (i : ℕ) : AnomalousScaling.IsShellModel (M i) (γ (idx i)) cstar :=
      isShellModel_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i))
    have hRl (i : ℕ) : AnomalousScaling.IsRotationInvariant (M i) :=
      isRotationInvariant_toModel hd (hγ' i) hcstar.1 one_pos (hP (idx i)) (hRot (idx i))
    have Hlib := IntermittentField.tendsto_moments_fusion_inviscid d hd cstar hcstar α hα
      (γ ∘ idx) (fun i ↦ hγ (idx i)) (hγ0.comp hi) M hMl hRl (m ∘ idx) (n₁ ∘ idx) (n₂ ∘ idx)
      (fun i ↦ hn (idx i)) lam₁ lam₂ hlam (by simpa only [Function.comp_apply, hv] using hl₁)
      (by simpa only [Function.comp_apply, hv] using hl₂) e he p q hp hq
    let Y (i : ℕ) (y : Fin d → ℤ) (ω : LibEnv d) :=
      IntermittentField.inviscidCellMatrix (m (idx i)) (latticePt (n₂ (idx i)) y) (n₂ (idx i)) ω
    have hF (i : ℕ) (g : ℝ → ℝ → ℝ) : F pairs (idx i) g =
        ∫⁻ ω, ENNReal.ofReal (AnomalousScaling.cellAvg
          (AnomalousScaling.cellIndex d (n₁ (idx i)) (m (idx i) - 2)) fun u ↦
            (∑ᶠ c : pairs (idx i) u, g (vnorm (Y i c.1.1 ω *ᵥ e)) (vnorm (Y i c.1.2 ω *ᵥ e))) /
              Nat.card (pairs (idx i) u)) ∂(M i).P.toMeasure := by
      apply lintegral_transport
      filter_upwards [ae_inviscid_from_anchor hd hcstar.1 (hγ' i)
        ((hg i).trans (min_le_left _ _)) HA (hP (idx i)) (hRot (idx i))] with ω hω
      simp only [genealogyMatrix, hv, lt_irrefl, ite_false, hω, avg_eq, Y]
    exact Hlib.congr fun i ↦ by
      dsimp only [f, Function.comp_apply]
      simp only [hF]
      rfl

end IFD
end
end IntermittencyChallenge
end
