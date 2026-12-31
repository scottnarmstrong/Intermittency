module
public import QuenchedIntermittencyChallenges.«LAG-L».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import QuenchedIntermittencyChallenges.Bridge.Lag
public import QuenchedIntermittencyChallenges.Bridge.AS
import LagrangianIntermittency.Frozen.tendsto_law_path
import LagrangianIntermittency.Frozen.tendsto_law_mixture
import LagrangianIntermittency.Frozen.tendsto_lagMoments
import LagrangianIntermittency.Frozen.tendsto_lagStructureFn_normalized
import LagrangianIntermittency.Frozen.tendsto_refined_similarity_law
import LagrangianIntermittency.Frozen.tendsto_increments_tree
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.continuousSolution_eq
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.Laws.Joint.Window
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Paths.Measurable.Solution
import IntermittentField.Variance.Main.Large
import IntermittentField.Genealogy.Descent.Point
import AnomalousScaling.Prelim.HomogDet.Transport
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.exists_isEdgeFamily
import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import QuenchedIntermittencyChallenges.«LAG-L».Lemmas

/-! # Solutions for the Lagrangian path limits -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction Classical

namespace IntermittencyChallenge
noncomputable section
open Bridge
variable {d : ℕ}

/-- Shell models satisfying Assumptions 2.1 and 2.2 of [AZ] exist for sufficiently small c*. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP


/-- The effective diffusivity exists and is unique (IF, LAG, QI). -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar)
    (ν : ℝ) (hν : 0 < ν) (m : ℤ) : ∃! s, IsEffectiveDiffusivity P ν m s := by
  let ξ : Vec d := Pi.single ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hd)⟩ 1
  have hξ : vnorm ξ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change Homogenization.Book.Ch02.vecNorm ξ ^ 2 = 1 ^ 2
    rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    simp [ξ, Homogenization.vecNormSq, Homogenization.vecDot, Pi.single_apply]
  have hs := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  refine ⟨_, hs, fun t ht ↦ ?_⟩
  have h := congrArg ENNReal.toReal (tendsto_nhds_unique (ht.2 ξ hξ) (hs.2 ξ hξ))
  rwa [ENNReal.toReal_ofReal ht.1.le, ENNReal.toReal_ofReal hs.1.le] at h

/-- The cutoff diffusion exists and is unique, almost surely (LAG). -/
theorem existsUnique_diffusion (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∀ᵐ ω ∂P, ∃! L, IsDiffusion (coeffField ν m ω) L := by
  have hγ₀ : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  filter_upwards [ae_isDiffusion_iff hd hγ₀ hcstar hν hP hγ m] with ω hω
  exact ⟨_, (hω _).mpr rfl, fun L hL ↦ (hω _).mp hL⟩

/-- The continuous solution exists and is unique, almost surely (LAG). -/
theorem existsUnique_continuousSolution_of_le_one_div_32 (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ)
    (hν : 0 < ν) (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ, ∃! u, IsContinuousSolution ν m ξ ω u := by
  have hγ₀ : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  let M := toModel hd hγ₀ hc hν hP
  let := AnomalousScaling.neZero_of_model M
  filter_upwards [ae_coeffField hd hγ₀ hc hP] with ω hω ξ
  let U := AnomalousScaling.cube (0 : Vec d) m
  let a := AnomalousScaling.coeffField M.nu m (envEquiv ω)
  let hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
  let ha := AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos m (envEquiv ω) hU.2.1
  have hcoeff : (fun x ↦ a x) = coeffField ν m ω := funext (hω ν m)
  have hcube : U = cube (0 : Vec d) m := (cube_eq 0 m).symm
  obtain ⟨u, hu, _⟩ := LagrangianIntermittency.existsUnique_isContinuousRep_cube M m 0 m ξ
    (envEquiv ω)
  let D := AnomalousScaling.solutionGrad U hU a ha ξ 0
  have hs := isSolution_lib hU ha ξ
  have hsol : IsSolution U (fun x ↦ a x) ξ (u, D) := by
    refine ⟨lagl_isH10_of_ae_value ?_ hs.1, hs.2⟩
    exact hu.2.2.symm.mono fun x hx ↦ congrArg (· - ξ ⬝ᵥ x) hx
  have huv : IsContinuousSolution ν m ξ ω u := by
    refine ⟨hu.1, ?_, D, ?_⟩
    · rw [← hcube]
      exact hu.2.1
    · rw [← hcoeff, ← hcube]
      exact hsol
  refine ⟨u, huv, fun v hv ↦ ?_⟩
  have same (w : Vec d → ℝ) (hw : IsContinuousSolution ν m ξ ω w) :
      w = LagrangianIntermittency.continuousSolution M m ξ (envEquiv ω) := by
    obtain ⟨hcont, hout, D', hD'⟩ := hw
    rw [← hcoeff, ← hcube] at hD'
    exact (LagrangianIntermittency.continuousSolution_eq M (m := m) (ξ := ξ) (ω := envEquiv ω)
      ⟨hcont, fun x hx ↦ hout x (fun h ↦ hx ((cube_eq 0 m) ▸ h)), (Bridge.IsSolution.ae_eq hU ha hD').1⟩).symm
  exact (same v hv).trans (same u huv).symm

/-- The Wiener measure exists and is unique (LAG). -/
theorem existsUnique_isWiener (d : ℕ) : ∃! W : Measure (Path d), IsWiener W := by
  exact ⟨_, (isWiener_iff _).mpr rfl, fun W hW ↦ (isWiener_iff W).mp hW⟩

/-- Standard real Wiener law exists and is unique. -/
theorem existsUnique_isRealWiener : ∃! W : Measure C(ℝ≥0, ℝ), IsRealWiener W := by
  exact ⟨_, (lagl_isRealWiener_iff _).mpr rfl, fun W hW ↦ (lagl_isRealWiener_iff W).mp hW⟩

namespace MatrixChaos

/-- The matrix Brownian limit exists and is unique modulo null sets. -/
theorem existsUnique_tendstoInL2_eulerProductRight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d} {σS2 σΩ2 : ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L := by
  exact lagl_existsUnique_tendstoInL2_eulerProductRight hG T

/-- A driving matrix Brownian motion with the required covariance exists. -/
theorem exists_isSlBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : ℝ≥0 → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsSlBrownian P G σS2 σΩ2 := by
  obtain ⟨Ω, mΩ, P, G, hP, hG⟩ := _root_.MatrixChaos.exists_isSlBrownian hd hS hΩ
  exact ⟨Ω, mΩ, P, G, hP, ⟨hG.measurable, hG.continuous, hG.zero, hG.traceless, hG.gaussian,
    hG.indepIncrements, hG.cov⟩⟩

/-- The admissible heights are realized by a finite rooted metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData {r : ℕ} {lam : Fin r → ℝ}
    {lam₂ : Fin r → Fin r → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree r, T.height = lam ∧ T.branchHeight = lam₂ := by
  obtain ⟨T, hh, hb⟩ := _root_.MatrixChaos.exists_rootedMetricTree_of_isTreeData h
  exact ⟨⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩, hh, hb⟩

/-- Every tree admits independent edges with the prescribed matrix marginals. -/
theorem exists_isEdgeFamily {r : ℕ} (T : RootedMetricTree r) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Mat d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y := by
  obtain ⟨Ω, mΩ, P, Ξ, hP, hΞ⟩ := _root_.MatrixChaos.exists_isEdgeFamily T.toOriginal Y
  exact ⟨Ω, mΩ, P, Ξ, hP, ⟨hΞ.indep, hΞ.law⟩⟩

end MatrixChaos


/-- Theorem 3.18 (t.L). Continuity, joint cell and displacement law, two affine estimates, and the full joint law. -/
theorem tendsto_law_path (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let Q : ℕ → Path d → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → Env d → Path d → Mat d := fun N ω w ↦
      cellMatrix (ν N) (m N) (Q N w) ω
    let Y : ℕ → Env d → Path d → Mat d := fun N ω w ↦
      energyTensor (P N) (ν N) (m N) (Q N w) ω
    let Xt : ℕ → Path d → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N w ↦
      windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
    let Mt : ℕ → Env d → Path d → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
    let Af : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (ν N) (g N ω) t w).toReal
    let At : ℕ → Env d → Path d → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) (Af N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (BW : Measure (Path d)), IsWiener BW →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      let W : Path d → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
        windowOf 0 t₀ 1 fun t ↦ w (2 * t)
      (∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦
          Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1) ∧
      (∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW
            ∂P₀))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (s * τ N).toNNReal w -
                ((B N ω w) *ᵥ ξ) ⬝ᵥ ((3 : ℝ) ^ (-n N) •
                  (w (stoppedTime (U N) (s * τ N).toNNReal w) - w 0))|
          then 1 else 0) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |Af N ω w (s * τ N).toNNReal - 2 * s * vnorm ((B N ω w) *ᵥ ξ) ^ 2|
          then 1 else 0) atTop (𝓝 0)) ∧
      ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
          C(Set.Icc (0 : ℝ) t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
              windowOf 0 t₀ 1 (fun t ↦ ((F ω₀) *ᵥ ξ) ⬝ᵥ (w (2 * t))),
              windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vnorm ((F ω₀) *ᵥ ξ) ^ 2)) ∂BW
            ∂P₀)) := by
  let : NeZero d := ⟨by omega⟩
  let M := fun N ↦ lagl_libModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have libP : ∀ N, AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    fun N ↦ isShellModel_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N)
  have libRot : ∀ N, AnomalousScaling.IsRotationInvariant (M N) :=
    fun N ↦ isRotationInvariant_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (hRot N)
  have hn : ∀ᶠ N in atTop, n N ≤ m N - 2 :=
    (hmn.eventually_ge_atTop 2).mono fun N h ↦ by omega
  have libLim : Tendsto (fun N ↦ IntermittentField.height (M N).nu (γ N) cstar (m N) (n N))
      atTop (𝓝 lam) :=
    hlim.congr' (hn.mono fun N h ↦ height_eq (ν N) (γ N) cstar h)
  have hτ (N k) := lagl_time_eq hd (hγ N) hcstar.1 (hν N) (hP N) k
  have hσ (N k) := effectiveDiffusivity_eq hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) k
  have hu (N) := ae_continuousSolution hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (m N)
  have hA (N) := lagl_ae_pathDissipation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) ξ
  dsimp only
  intro Ω₀ _ P₀ _ G₀ hG₀ BW hBW
  rw [lagl_brownianSL_eq hG₀]
  obtain ⟨hcont, htriple, hlin, hquad, hjoint⟩ :=
    LagrangianIntermittency.tendsto_law_path d hd cstar hcstar R γ hγ hγ0 M libP
      libRot m n hmn hϱ lam hlam libLim ξ hξ t₀ ht₀ Ω₀ P₀ G₀ hG₀.toOriginal
  have hB (N) (hnm : n N ≤ m N - 2) := lagl_ae_cell_data hd (hγ N) hcstar.1 (hν N) (hP N) hnm
  have hstart (N) := lagl_ae_diffusion_spec hd (hγ N) hcstar.1 (hν N) (hP N) (m N)
  have changeClock (g : Path d → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ w, g (lagl_doubleClock w) ∂BW =
        ∫⁻ w, g w ∂(SpontaneousStochasticity.Brown.brownianPathLaw ⟨1, one_pos⟩ 0).toMeasure := by
    rw [← lagl_map_doubleClock hBW, lintegral_map hg lagl_measurable_doubleClock]
  let : BorelSpace (Mat d) := ⟨(inferInstance : BorelSpace (Fin d → Fin d → ℝ)).measurable_eq⟩
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hW := lagl_measurable_limit_window (d := d) 0 t₀ id continuous_id
  have hDot (a : Vec d) : Continuous (fun x : Vec d ↦ a ⬝ᵥ x) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hdoteq (a x : Vec d) : a ⬝ᵥ x = Homogenization.vecDot a x := rfl
  simp only [lagl_vnorm_sq, ← lagl_matVecMul_eq, hdoteq]
  refine ⟨fun N ↦ ?_, fun f ↦ ?_, fun e he ↦ (hlin e he).congr' ?_,
    fun e he ↦ (hquad e he).congr' ?_, fun f ↦ ?_⟩
  · refine (lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N) ?_).trans (hcont N)
    filter_upwards [hA N] with ω hw
    filter_upwards [hw] with x hx
    filter_upwards [hx] with w h
    simp only [hτ N, h]
    rfl
  · have hlimW (ω₀ : Ω₀) :=
      changeClock (fun w ↦ f (_root_.MatrixChaos.brownianSL hG₀.toOriginal lam.toNNReal ω₀,
        Real.exp (-lam) • ((_root_.MatrixChaos.brownianSL hG₀.toOriginal lam.toNNReal ω₀).transpose *
          _root_.MatrixChaos.brownianSL hG₀.toOriginal lam.toNNReal ω₀),
        LagrangianIntermittency.windowOf 0 t₀ 1 (fun t ↦ w t)))
        (f.continuous.measurable.coe_nnreal_ennreal.comp
          (measurable_const.prodMk (measurable_const.prodMk hW)))
    have heq := lintegral_congr hlimW (μ := P₀)
    simp only [← lagl_windowOf_eq, lagl_doubleClock_apply] at heq
    rw [heq]
    refine (htriple f).congr' ?_
    filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hB N hN, hstart N] with ω hb hxW
    filter_upwards [ae_restrict_mem (show MeasurableSet (cube (0 : Vec d) (m N - 2)) by
      rw [cube_eq]
      exact (AnomalousScaling.cube_isDomain _ _).1.measurableSet)] with x hx
    filter_upwards [hxW.1.1.2.1 x |>.2] with w hw
    have hz := IntermittentField.gndesc_cellOf_mem hN (show x ∈ AnomalousScaling.cube 0 (m N - 2)
      from (cube_eq 0 (m N - 2)) ▸ hx)
    have h := hb (cellOf (n N) (w 0)) (hw.symm ▸ hz)
    simp only [h.1, h.2, hτ N]
    rw [cube_eq]
    rfl
  · filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hB N hN, hstart N, hu N] with ω hb hxW huω
    filter_upwards [ae_restrict_mem (show MeasurableSet (cube (0 : Vec d) (m N - 2)) by
      rw [cube_eq]
      exact (AnomalousScaling.cube_isDomain _ _).1.measurableSet)] with x hx
    filter_upwards [hxW.1.1.2.1 x |>.2] with w hw
    have hz := IntermittentField.gndesc_cellOf_mem hN (show x ∈ AnomalousScaling.cube 0 (m N - 2)
      from (cube_eq 0 (m N - 2)) ▸ hx)
    have h := hb (cellOf (n N) (w 0)) (hw.symm ▸ hz)
    simp only [h.1, hτ N, huω ξ]
    rw [cube_eq]
    rfl
  · filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hB N hN, hstart N, hA N] with ω hb hxW hAω
    filter_upwards [ae_restrict_mem (show MeasurableSet (cube (0 : Vec d) (m N - 2)) by
      rw [cube_eq]
      exact (AnomalousScaling.cube_isDomain _ _).1.measurableSet), hAω] with x hx ha
    filter_upwards [hxW.1.1.2.1 x |>.2, ha] with w hw h
    have hz := IntermittentField.gndesc_cellOf_mem hN (show x ∈ AnomalousScaling.cube 0 (m N - 2)
      from (cube_eq 0 (m N - 2)) ▸ hx)
    have hcell := hb (cellOf (n N) (w 0)) (hw.symm ▸ hz)
    simp only [hcell.1, hτ N, h]
    rfl
  · have hlimW (ω₀ : Ω₀) :
        let F := _root_.MatrixChaos.brownianSL hG₀.toOriginal lam.toNNReal ω₀
        let g := fun w : Path d ↦ f (F, Real.exp (-lam) • (F.transpose * F),
          LagrangianIntermittency.windowOf 0 t₀ 1 (fun t ↦ w t),
          LagrangianIntermittency.windowOf 0 t₀ 1 (fun t ↦ Homogenization.vecDot
            (Homogenization.matVecMul F ξ) (w t)),
          LagrangianIntermittency.windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) *
            Homogenization.vecNormSq (Homogenization.matVecMul F ξ)))
        ∫⁻ w, g (lagl_doubleClock w) ∂BW =
          ∫⁻ w, g w ∂(SpontaneousStochasticity.Brown.brownianPathLaw ⟨1, one_pos⟩ 0).toMeasure := by
      intro F g
      apply changeClock (fun w ↦ (g w : ℝ≥0∞))
      apply Measurable.comp f.continuous.measurable.coe_nnreal_ennreal
      exact measurable_const.prodMk (measurable_const.prodMk
        (hW.prodMk ((lagl_measurable_limit_window 0 t₀ _ (hDot _)).prodMk measurable_const)))
    have heq := lintegral_congr hlimW (μ := P₀)
    simp only [← lagl_windowOf_eq, lagl_doubleClock_apply] at heq
    rw [heq]
    refine (hjoint f).congr' ?_
    filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hB N hN, hstart N, hA N, hu N] with ω hb hxW hAω huω
    filter_upwards [ae_restrict_mem (show MeasurableSet (cube (0 : Vec d) (m N - 2)) by
      rw [cube_eq]
      exact (AnomalousScaling.cube_isDomain _ _).1.measurableSet), hAω] with x hx ha
    filter_upwards [hxW.1.1.2.1 x |>.2, ha] with w hw h
    have hz := IntermittentField.gndesc_cellOf_mem hN (show x ∈ AnomalousScaling.cube 0 (m N - 2)
      from (cube_eq 0 (m N - 2)) ▸ hx)
    have hcell := hb (cellOf (n N) (w 0)) (hw.symm ▸ hz)
    simp only [hcell.1, hcell.2, hτ N, huω ξ, h]
    rw [cube_eq]
    rfl

/-- Corollary 3.19 (c.L.mixture). Gaussian and lognormal laws, moments, and normalized structure functions. -/
theorem tendsto_law_mixture (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let b : ℝ := 1 / ((d : ℝ) + 2)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (β : Measure C(ℝ≥0, ℝ)), IsRealWiener β →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (τ N).toNNReal w)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ z, f (Real.sqrt 2 * vnorm ((F ω₀) *ᵥ ξ) * z)
          ∂gaussianReal 0 1 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * (pathMaxIncrement (U N) (u N ω) (τ N).toNNReal w).toReal)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f (Real.sqrt 2 * vnorm ((F ω₀) *ᵥ ξ) *
          ⨆ s : Set.Icc (0 : ℝ≥0) 1, |w s|) ∂β ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((pathDissipation (U N) (ν N) (g N ω) (τ N).toNNReal w).toReal /
            (2 * τ N * effectiveDiffusivity (P N) (ν N) (m N)))) atTop
        (𝓝 (∫⁻ ω₀, f (Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2) ∂P₀))) ∧
      P₀.map (fun ω₀ ↦ Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2) =
        (gaussianReal 0 lam.toNNReal).map
          (fun z ↦ Real.exp (2 * Real.sqrt b * z - 2 * b * lam)) ∧
      (∀ p : ℝ, 0 < p →
        let s : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p))
        let G : ℝ := Real.exp (growthExponent d p * lam)
        let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
          ∂β
        Tendsto (fun N ↦ s N * lag .inc (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lag .diss (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ s N * lag .max (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar))) ∧
      ((∀ p : ℝ, 1 ≤ p →
        let s : ℕ → ℝ≥0∞ := fun N ↦
          ENNReal.ofReal (((((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ) *
            effectiveDiffusivity (P N) (ν N) (m N)) ^ (p / 2))⁻¹)
        let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
        let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
          ∂β
        Tendsto (fun N ↦ s N * lag .inc (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lag .max (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
          Tendsto (fun N ↦ s N * lag .diss (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ s N * lagAvg .inc (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lagAvg .max (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
          Tendsto (fun N ↦ s N * lagAvg .diss (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ lagLawFlatness (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 ((∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) * ENNReal.ofReal G))) ∧
      Tendsto (fun N ↦ lagLawFlatness (P N) (ν N) 4 (m N) (n N)) atTop
        (𝓝 (ENNReal.ofReal (3 * Real.exp (4 * lam / ((d : ℝ) + 2)))))) := by
  let : NeZero d := ⟨by omega⟩
  let M := fun N ↦ lagl_libModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have libP : ∀ N, AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    fun N ↦ isShellModel_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N)
  have libRot : ∀ N, AnomalousScaling.IsRotationInvariant (M N) :=
    fun N ↦ isRotationInvariant_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (hRot N)
  have hn : ∀ᶠ N in atTop, n N ≤ m N - 2 :=
    (hmn.eventually_ge_atTop 2).mono fun N h ↦ by omega
  have libLim : Tendsto (fun N ↦ IntermittentField.height (M N).nu (γ N) cstar (m N) (n N))
      atTop (𝓝 lam) :=
    hlim.congr' (hn.mono fun N h ↦ height_eq (ν N) (γ N) cstar h)
  have hτ (N k) := lagl_time_eq hd (hγ N) hcstar.1 (hν N) (hP N) k
  have hσ (N k) := effectiveDiffusivity_eq hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) k
  have hu (N) := ae_continuousSolution hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (m N)
  have hA (N) := lagl_ae_pathDissipation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) ξ
  dsimp only
  intro Ω₀ _ P₀ _ G₀ hG₀ β hβ
  rw [(lagl_isRealWiener_iff β).mp hβ, lagl_brownianSL_eq hG₀]
  obtain ⟨hinc, hmax, hdiss, hlog⟩ :=
    LagrangianIntermittency.tendsto_law_mixture d hd cstar hcstar R γ hγ hγ0 M libP libRot m n
      hmn hϱ lam hlam libLim ξ hξ Ω₀ P₀ G₀ hG₀.toOriginal
  have hmom := LagrangianIntermittency.tendsto_lagMoments d hd cstar hcstar R γ hγ hγ0 M libP
    libRot m n hmn hϱ lam hlam libLim ξ hξ
  have hnorm := LagrangianIntermittency.tendsto_lagStructureFn_normalized d hd cstar hcstar R γ hγ hγ0
    M libP libRot m n hmn hϱ lam hlam libLim ξ hξ
  simp only [lagl_vnorm_eq, Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, ← lagl_matVecMul_eq]
  refine ⟨fun f ↦ (hinc f).congr' ?_, fun f ↦ (hmax f).congr' ?_,
    fun f ↦ (hdiss f).congr' ?_, hlog, ?_, ?_⟩
  · filter_upwards with N
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N] with ω hw
    exact ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ by
      simp only [hτ N, hw ξ, cube_eq]
      rfl
  · filter_upwards with N
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N] with ω hw
    exact ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ by
      simp only [hτ N, hw ξ, cube_eq]
      rfl
  · filter_upwards with N
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hA N] with ω hw
    filter_upwards [hw] with x hx
    filter_upwards [hx] with w h
    simp only [hτ N, hσ N, h]
    rfl
  · simpa only [lagl_gaussAbsMoment_eq, lagl_growthExponent_eq, lag_inc_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _),
      lag_max_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _),
      lag_diss_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _)] using hmom
  · simpa only [lagl_gaussAbsMoment_eq, lagl_growthExponent_eq, hτ, hσ, lag_inc_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _),
      lag_max_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _),
      lag_diss_eq hd (lagl_gamma (hγ _)) hcstar.1 (hν _) (hP _) (hγ _),
      lagl_lag_avg_eq hd (hγ _) hcstar.1 (hν _) (hP _),
      lagl_flatness_eq hd (hγ _) hcstar.1 (hν _) (hP _)] using hnorm

/-- Corollary 3.20 (c.L.similarity). Refined similarity on a time window and at time one. -/
theorem tendsto_refined_similarity_law (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (ε t₀ : ℝ) (hε : 0 < ε) (hεt : ε < t₀) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let A : ℕ → Env d → Path d → ℝ≥0 → ℝ≥0∞ := fun N ω w t ↦
      pathDissipation (U N) (ν N) (g N ω) t w
    let θf : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      pathIncrement (U N) (u N ω) t w / Real.sqrt (A N ω w t).toReal
    let Df : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      (A N ω w t).toReal / (2 * (t : ℝ) * effectiveDiffusivity (P N) (ν N) (m N))
    let Θ : ℕ → Env d → Path d → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      if 0 < A N ω w (ε * τ N).toNNReal then windowOf ε t₀ (τ N) (θf N ω w) else 0
    let D : ℕ → Env d → Path d → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      windowOf ε t₀ (τ N) (Df N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (β : Measure C(ℝ≥0, ℝ)), IsRealWiener β →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      (∀ N, E N (fun ω w ↦
          if Continuous (fun s : Set.Icc ε t₀ ↦ Df N ω w ((s : ℝ) * τ N).toNNReal) ∧
            (0 < A N ω w (ε * τ N).toNNReal →
              Continuous (fun s : Set.Icc ε t₀ ↦ θf N ω w ((s : ℝ) * τ N).toNNReal))
          then 1 else 0) = 1) ∧
      Tendsto (fun N ↦ E N fun ω w ↦ if A N ω w (ε * τ N).toNNReal = 0 then 1 else 0) atTop
        (𝓝 0) ∧
      (∀ f : (C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (Θ N ω w, D N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (windowOf ε t₀ 1 (fun t ↦ w t / Real.sqrt t),
              windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2))
            ∂β ∂P₀))) ∧
      ∀ f : (ℝ × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f (if A N ω w (τ N).toNNReal = 0 then 0 else θf N ω w (τ N).toNNReal,
              Df N ω w (τ N).toNNReal)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2)
            ∂gaussianReal 0 1 ∂P₀)) := by
  let : NeZero d := ⟨by omega⟩
  let M := fun N ↦ lagl_libModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have libP : ∀ N, AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    fun N ↦ isShellModel_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N)
  have libRot : ∀ N, AnomalousScaling.IsRotationInvariant (M N) :=
    fun N ↦ isRotationInvariant_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (hRot N)
  have hn : ∀ᶠ N in atTop, n N ≤ m N - 2 :=
    (hmn.eventually_ge_atTop 2).mono fun N h ↦ by omega
  have libLim : Tendsto (fun N ↦ IntermittentField.height (M N).nu (γ N) cstar (m N) (n N))
      atTop (𝓝 lam) :=
    hlim.congr' (hn.mono fun N h ↦ height_eq (ν N) (γ N) cstar h)
  have hτ (N k) := lagl_time_eq hd (hγ N) hcstar.1 (hν N) (hP N) k
  have hσ (N k) := effectiveDiffusivity_eq hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) k
  have hu (N) := ae_continuousSolution hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (m N)
  have hA (N) := lagl_ae_pathDissipation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) ξ
  dsimp only
  intro Ω₀ _ P₀ _ G₀ hG₀ β hβ
  rw [(lagl_isRealWiener_iff β).mp hβ, lagl_brownianSL_eq hG₀]
  obtain ⟨hcont, hzero, hlaw, hpair⟩ :=
    LagrangianIntermittency.tendsto_refined_similarity_law d hd cstar hcstar R γ hγ hγ0 M libP
      libRot m n hmn hϱ lam hlam libLim ξ hξ ε t₀ hε hεt Ω₀ P₀ G₀ hG₀.toOriginal
  have htransport (N : ℕ) {F : Env d → Path d → ℝ≥0∞}
      {G : (ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) → Path d → ℝ≥0∞}
      (heq : ∀ ω w, continuousSolution (ν N) (m N) ξ ω =
          LagrangianIntermittency.continuousSolution (M N) (m N) ξ (envEquiv ω) →
        (∀ t : ℝ≥0, pathDissipation (cube 0 (m N)) (ν N)
            (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2 t w =
          LagrangianIntermittency.pathDissipation (AnomalousScaling.cube 0 (m N)) (ν N)
            (AnomalousScaling.solutionGrad (AnomalousScaling.cube 0 (m N))
              (AnomalousScaling.cube_isDomain 0 (m N)) (AnomalousScaling.coeffField (ν N) (m N) (envEquiv ω))
              (AnomalousScaling.coeffField_isUniformlyElliptic (hν N) (m N) (envEquiv ω)
                (AnomalousScaling.cube_isDomain 0 (m N)).2.1) ξ 0) t w) →
        F ω w = G (envEquiv ω) w) :
      lagExpect (P N) (ν N) (m N) F = LagrangianIntermittency.lagExpect (M N) hd (hγ N) (m N) G := by
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N, hA N] with ω hw ha
    filter_upwards [ha] with x hx
    exact hx.mono fun w h ↦ heq ω w (hw ξ) h
  simp only [lagl_vnorm_sq, ← lagl_matVecMul_eq]
  refine ⟨fun N ↦ ?_, hzero.congr' ?_, fun f ↦ (hlaw f).congr' ?_, fun f ↦ (hpair f).congr' ?_⟩
  · refine Eq.trans ?_ (hcont N)
    apply htransport N
    intro ω w hw ha
    simp only [hτ N, hσ N, hw, ha]
    try rw [cube_eq]
    rfl
  all_goals
    filter_upwards with N
    symm
    apply htransport N
    intro ω w hw ha
    simp only [hτ N, hσ N, hw, ha]
    try rw [cube_eq]
    rfl

/-- Theorem 3.21 (t.L.tree). The increment tree law for both stopping cubes, central mixed and marginal moments,
and the normalized two-increment moment. -/
theorem tendsto_increments_tree (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1)
    (r : ℕ) (hr : 2 ≤ r) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, θ l ∈ Set.Icc 0 lam)
    (hθlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l))) :
    let lamT : Fin r → Fin r → ℝ := fun i j ↦
      if i = j then lam
      else ⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let tj : ℕ → Fin r → ℝ := fun N j ↦
      (j : ℝ) * τ N + ∑ l : Fin (r - 1),
        if l.val < j.val then α N l * ((diffusiveTime (P N) (ν N) (s N l) : ℝ≥0) : ℝ) else 0
    let Bj : ℕ → Env d → Vec d → Mat d := fun N ω x ↦
      if x ∈ cube (latticePt (n N) (cellOf (n N) x)) (n N) ∧
          cellOf (n N) x ∈ cells d (n N) (m N - 2)
      then cellMatrix (ν N) (m N) (cube (latticePt (n N) (cellOf (n N) x)) (n N)) ω
      else 0
    let Δ : ℕ → ℤ → Env d → Path d → Fin r → ℝ := fun N k ω w j ↦
      (3 : ℝ) ^ (-n N) * (pathIncrement (cube 0 k) (u N ω) (tj N j + τ N).toNNReal w -
        pathIncrement (cube 0 k) (u N ω) (tj N j).toNNReal w)
    let gp : ℝ → ℝ := fun p ↦ gaussAbsMoment p * Real.exp (growthExponent d p * lam)
    MatrixChaos.IsTreeData (fun _ ↦ lam) lamT ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) → T.branchHeight = lamT →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL (P := P₀) G₀) →
      let Fj : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      let lim : ((Fin r → Mat d × ℝ) →ᵇ ℝ≥0) → ℝ≥0∞ := fun f ↦
        ∫⁻ ω₁, ∫⁻ z, f (fun j ↦ (Fj ω₁ j,
            Real.sqrt 2 * vnorm ((Fj ω₁ j) *ᵥ ξ) * z j))
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N - 2) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ p : Fin r → ℝ, (∀ j, 0 < p j) →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (∏ j, |Δ N (m N - 2) ω w j| ^ p j)) atTop
          (𝓝 (ENNReal.ofReal ((∏ j, gp (p j)) *
            Real.exp (1 / ((d : ℝ) + 2) *
              ∑ i : Fin r, ∑ j : Fin r, if i < j then p i * p j * lamT i j else 0))))) ∧
      (∀ j : Fin r, ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (gp p)))) ∧
      ∀ _hr2 : r = 2, ∀ p q : ℝ, 0 < p → 0 < q →
        let j₁ : Fin r := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hr)⟩
        let j₂ : Fin r := ⟨1, hr⟩
        Tendsto (fun N ↦
            E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p * |Δ N (m N - 2) ω w j₂| ^ q)) /
              (E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p)) *
                E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₂| ^ q)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (p * q * θ ⟨0, Nat.sub_pos_of_lt hr⟩ / ((d : ℝ) + 2))))) := by
  let : NeZero d := ⟨by omega⟩
  let M := fun N ↦ lagl_libModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have libP : ∀ N, AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    fun N ↦ isShellModel_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N)
  have libRot : ∀ N, AnomalousScaling.IsRotationInvariant (M N) :=
    fun N ↦ isRotationInvariant_toModel hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (hRot N)
  have hn : ∀ᶠ N in atTop, n N ≤ m N - 2 :=
    (hmn.eventually_ge_atTop 2).mono fun N h ↦ by omega
  have libLim : Tendsto (fun N ↦ IntermittentField.height (M N).nu (γ N) cstar (m N) (n N))
      atTop (𝓝 lam) :=
    hlim.congr' (hn.mono fun N h ↦ height_eq (ν N) (γ N) cstar h)
  have hτ (N k) := lagl_time_eq hd (hγ N) hcstar.1 (hν N) (hP N) k
  have hσ (N k) := effectiveDiffusivity_eq hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) k
  have hu (N) := ae_continuousSolution hd (lagl_gamma (hγ N)) hcstar.1 (hν N) (hP N) (m N)
  have hA (N) := lagl_ae_pathDissipation hd (hγ N) hcstar.1 (hν N) (hP N) (m N) ξ
  have libθ (j) : Tendsto (fun N ↦ IntermittentField.height (M N).nu (γ N) cstar (m N) (s N j))
      atTop (𝓝 (θ j)) :=
    (hθlim j).congr fun N ↦ height_eq (ν N) (γ N) cstar (hs N j).2.le
  dsimp only
  obtain ⟨hdata, htree⟩ :=
    LagrangianIntermittency.tendsto_increments_tree d hd cstar hcstar R γ hγ hγ0 M libP
      libRot m n hmn hϱ lam hlam libLim ξ hξ r hr αm αp hα s hs α hαN hsn hms θ hθ libθ
  refine ⟨hdata, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T ht hbranch Ω₁ _ P₁ _ Ξ hΞ
  have edgeEq : MatrixChaos.brownianSL (P := P₀) G₀ = _root_.MatrixChaos.brownianSL hG₀.toOriginal :=
    funext (lagl_brownianSL_eq hG₀)
  rw [edgeEq] at hΞ
  obtain ⟨hfull, hcentral, hmixed, hmarg, hratio⟩ :=
    htree Ω₀ P₀ G₀ hG₀.toOriginal T.toOriginal ht hbranch Ω₁ P₁ Ξ hΞ.toOriginal
  have hBj (N) (hnm : n N ≤ m N - 2) := lagl_ae_cell_data hd (hγ N) hcstar.1 (hν N) (hP N) hnm
  simp only [lagl_vnorm_eq, ← lagl_matVecMul_eq, lagl_gaussAbsMoment_eq, lagl_growthExponent_eq]
  refine ⟨fun f ↦ (hfull f).congr' ?_, fun f ↦ (hcentral f).congr' ?_,
    fun p hp ↦ (hmixed p hp).congr' ?_, fun j p hp ↦ (hmarg j p hp).congr' ?_,
    fun hr2 p q hp hq ↦ (hratio hr2 p q hp hq).congr' ?_⟩
  · filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N, hBj N hN] with ω hw hB
    refine ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_
    simp only [hτ N, hw ξ, cube_eq, lagl_cells_eq, lagl_latticePt_eq, lagl_cellOf_eq]
    congr 2
    funext j
    congr 1
    split
    next h =>
      simpa only [cube_eq, lagl_latticePt_eq, M] using! (hB _ h.2).1
    · rfl
  · filter_upwards [hn] with N hN
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N, hBj N hN] with ω hw hB
    refine ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_
    simp only [hτ N, hw ξ, cube_eq, lagl_cells_eq, lagl_latticePt_eq, lagl_cellOf_eq]
    congr 2
    funext j
    congr 1
    split
    next h =>
      simpa only [cube_eq, lagl_latticePt_eq, M] using! (hB _ h.2).1
    · rfl
  · filter_upwards with N
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N] with ω hw
    refine ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_
    simp only [hτ N, hw ξ, cube_eq]
    rfl
  · filter_upwards with N
    symm
    apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
    filter_upwards [hu N] with ω hw
    refine ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_
    simp only [hτ N, hw ξ, cube_eq]
    rfl
  · filter_upwards with N
    symm
    refine congrArg₂ (· / ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
    all_goals
      apply lagl_lagExpect_congr hd (hγ N) hcstar.1 (hν N) (hP N)
      filter_upwards [hu N] with ω hw
      refine ae_of_all _ fun x ↦ ae_of_all _ fun w ↦ ?_
      simp only [hτ N, hw ξ, cube_eq]
      rfl
end
end IntermittencyChallenge
end
