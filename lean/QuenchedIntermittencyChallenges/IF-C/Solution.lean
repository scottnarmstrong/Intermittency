module
public import QuenchedIntermittencyChallenges.«IF-C».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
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
public import QuenchedIntermittencyChallenges.«IF-C».Lemmas

/-! # Solution of IF-C

The positive-viscosity and inviscid theorems are applied on pure viscosity subsequences. The
coefficient, solution and energy bridges transport the observations to the compact shell law.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}


/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ]. -/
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

namespace IFC

open Bridge
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

-- Match the coordinate product σ-algebras of the standalone statements.
attribute [-instance] Homogenization.instMeasurableSpaceVec Homogenization.instMeasurableSpaceMat
  Homogenization.instMatMeasurableSpace

/-- The positive effective diffusivity exists uniquely. -/
theorem existsUnique_effectiveDiffusivity : type_of% @existsUnique_effectiveDiffusivity_proof := @existsUnique_effectiveDiffusivity_proof

/-- The inviscid solution exists uniquely below a positive shell parameter threshold. -/
theorem existsUnique_isInviscidLimit : type_of% @existsUnique_isInviscidLimit_proof := @existsUnique_isInviscidLimit_proof

/-- Existence of the energy law used to observe the zero-viscosity tensor. -/
theorem exists_isEnergyMeasure : type_of% @exists_isEnergyMeasure_proof := @exists_isEnergyMeasure_proof

/-- The dyadic Euler limit exists uniquely. -/
theorem existsUnique_tendstoInL2_eulerProductRight : type_of% @existsUnique_tendstoInL2_eulerProductRight_proof := @existsUnique_tendstoInL2_eulerProductRight_proof

/-- Existence of the traceless Brownian driver with covariance `Ĉ`. -/
theorem exists_isSlBrownian : type_of% @exists_isSlBrownian_proof := @exists_isSlBrownian_proof

/-- The unique simple path used in the tree product. -/
theorem existsUnique_rootPath : type_of% @existsUnique_rootPath_proof := @existsUnique_rootPath_proof

/-- Realization of the limiting heights as a marked metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData : type_of% @exists_rootedMetricTree_of_isTreeData_proof := @exists_rootedMetricTree_of_isTreeData_proof

/-- Existence of independent edge matrices with the stated time laws. -/
theorem exists_isEdgeFamily : type_of% @exists_isEdgeFamily_proof := @exists_isEdgeFamily_proof

/-- Existence of the joint law of hierarchical samples (Definition 3.1). -/
theorem exists_isSamplingLaw : type_of% @exists_isSamplingLaw_proof := @exists_isSamplingLaw_proof

/-- Identification of the open cell containing a point. -/
theorem cellOf_eq_of_mem : type_of% @cellOf_eq_of_mem_proof := @cellOf_eq_of_mem_proof

/-- Independent factors for Corollary 3.3(b,c). -/
theorem exists_iIndepFun_brownianSL : type_of% @exists_iIndepFun_brownianSL_proof := @exists_iIndepFun_brownianSL_proof

/-- Corollary 3.3(a), a uniform cell. -/
theorem tendsto_cell_uniform : type_of% @tendsto_cell_uniform_proof := @tendsto_cell_uniform_proof

/-- Corollary 3.4(b), logarithmic wedge law and all nonnegative moments. -/
theorem tendsto_wedge : type_of% @tendsto_wedge_proof := @tendsto_wedge_proof

/-- Corollary 3.4(c), law and limiting mean of the log-sine of the angle. -/
theorem tendsto_log_sin_angle : type_of% @tendsto_log_sin_angle_proof := @tendsto_log_sin_angle_proof

/-- Corollary 3.3(b), nested cells. -/
theorem tendsto_cells_nested (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) Nat.zero_lt_one⟩ + 2) ≤ R)
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j))) :
    let last : Fin r := ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) Nat.zero_lt_one⟩
    let X : ℕ → (Fin d → ℤ) → Env d → Fin r → Mat d × Mat d := fun N y ω j ↦
      cellPair (P N) (μE N) (ν N) (m N)
        (latticePt (n N last) (ancestorCentre (n N last) (n N j) y)) (n N j) ω
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin r → Ω₁ → Mat d), iIndepFun Xl P₁ →
      (∀ j : Fin r, IdentDistrib (Xl j) (brownianSL hG₀
        (lam j - if (j : ℕ) = 0 then 0 else lam ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).toNNReal) P₁ P₀) →
      let Y : Ω₁ → Fin r → Mat d × Mat d := fun ω j ↦
        ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
          Real.exp (-lam j) •
            ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
              (((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N last) (m N - 2), AEMeasurable (X N y) (P N)) ∧
      (∀ g : (Fin r → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N last) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cells d (n N last) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N last) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N last)
          (m N - 2)) fun y ↦ opNorm ((X N y ω i).1 - (X N y ω j).1) ^ p)
          ∂(P N)) atTop (𝓝 0)) := by
  intro last X Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ Ω₁ mΩ₁ P₁ hP₁ Xl hInd hLaw Y
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot
  let D N := cells d (n N last) (m N - 2)
  let E N (g : (Fin r → Mat d × Mat d) → ℝ) ω := avg (D N) fun y ↦ g (X N y ω)
  have hn' N (j : Fin r) : n N j ≤ m N - 2 := (hanti N (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le _)).trans (hn N)
  have hlast (j : Fin r) : j ≤ last := Nat.le_sub_one_of_lt j.isLt
  have hLawM j := (brownianSL_eq hG₀
    (lam j - if (j : ℕ) = 0 then 0 else lam ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).toNNReal)
    ▸ hLaw j
  have hNorm (B : Mat d) : opNorm B = Homogenization.Book.Ch02.matrixOperatorNorm B := rfl
  have hPure (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hpure : (∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) :
      AverageConvergence (P ∘ s) (D ∘ s) (X ∘ s) (E ∘ s) P₁ Y ∧
      ∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (D (s N)) fun y ↦
          opNorm ((X (s N) y ω i).1 - (X (s N) y ω j).1) ^ p) ∂P (s N)) atTop (𝓝 0) := by
    rcases hpure with hv | hv
    ·
      have hh j := library_height_pos hd hγ hcstar.1 hP hs hv
        (m := m) (n := fun N ↦ n N j) (fun N ↦ hn' N j) (hlim j)
      have hm N : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (n (s N) last + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N)
      let Z N (y : Fin d → ℤ) (ω : ℤ → ShellField d) (j : Fin r) :=
        libraryCellPair (M (s N)) (m (s N))
          (latticePt (n (s N) last) (ancestorCentre (n (s N) last) (n (s N) j) y)) (n (s N) j) ω
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ D (s N),
          X (s N) y ω = Z N y (envEquiv ω) := by
        refine Eventually.of_forall fun N ↦ ?_
        filter_upwards [ae_pair_viscous hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N))]
          with ω hω y hy
        funext j
        exact hω (m (s N)) (n (s N) j) _
          (nested_subset (hanti (s N) (hlast j)) (hn' (s N) j) hy)
      have hL := IntermittentField.tendsto_cells_nested d hd cstar hcstar r hr R
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hanti (s N)) (fun N ↦ hn (s N))
        hm lam hlam hh Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) Ω₁ P₁ Xl hInd hLawM
      refine ⟨?_, ?_⟩
      · apply averageConvergence_on_cells hobs
        refine ⟨?_, ?_, ?_⟩
        · refine Eventually.of_forall fun N y hy ↦ ?_
          change AEMeasurable (fun ω ↦ Z N y ω) _
          change y ∈ cells d (n (s N) last) (m (s N) - 2) at hy
          rw [cells_eq] at hy
          simpa only [Z, libraryCellPair, ancestorCentre_eq, latticePt_eq, M, model_measure, Function.comp_apply] using! hL.1 N y hy
        · simpa only [avg_eq_library, Z, libraryCellPair, ancestorCentre_eq, latticePt_eq,
            M, model_measure, Function.comp_apply, Y] using hL.2.1
        · simp only [avg_eq_library]
          simpa only [cells_eq, Z, libraryCellPair, ancestorCentre_eq, latticePt_eq,
            M, model_measure, Function.comp_apply, Y] using hL.2.2.1
      · intro i j hij p hp
        refine Tendsto.congr' (hobs.mono fun N h ↦
          (avg_lintegral_eq h (fun B ↦ opNorm ((B i).1 - (B j).1) ^ p)).symm) ?_
        simpa only [avg_eq_library, D, Z, libraryCellPair, ancestorCentre_eq, latticePt_eq,
          M, model_measure, Function.comp_apply, hNorm] using hL.2.2.2 i j hij p hp
    ·
      have hh j := library_height_zero hs hv
        (m := m) (n := fun N ↦ n N j) (fun N ↦ hn' N j) (hlim j)
      have hE : ∀ᶠ N in atTop, IntermittentField.IsEnergyMeasure (M (s N)) (m (s N))
          (μE (s N) ∘ envEquiv.symm) := by
        filter_upwards [hs.eventually hμE] with N hN
        exact model_energy (ν := ν (s N)) hd (hγ (s N)) hcstar.1 (hP (s N)) _ _ (hN (hv N))
      let Z N (y : Fin d → ℤ) (ω : ℤ → ShellField d) (j : Fin r) :=
        libraryInviscidPair (μE (s N)) (m (s N))
          (latticePt (n (s N) last) (ancestorCentre (n (s N) last) (n (s N) j) y)) (n (s N) j) ω
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ y ∈ D (s N),
          X (s N) y ω = Z N y (envEquiv ω) := by
        filter_upwards [hs.eventually hA] with N hN
        filter_upwards [ae_pair_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) hN]
          with ω hω y _
        funext j
        exact hω (m (s N)) (n (s N) j) _
      have hL := IntermittentField.tendsto_cells_nested_inviscid d hd cstar hcstar r hr
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n ∘ s) (fun N ↦ hanti (s N)) (fun N ↦ hn (s N))
        (fun N ↦ μE (s N) ∘ envEquiv.symm) hE lam hlam hh Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) Ω₁ P₁ Xl hInd hLawM
      refine ⟨?_, ?_⟩
      · apply averageConvergence_on_cells hobs
        refine ⟨?_, ?_, ?_⟩
        · filter_upwards [hL.1] with N hN y hy
          change AEMeasurable (fun ω ↦ Z N y ω) _
          change y ∈ cells d (n (s N) last) (m (s N) - 2) at hy
          rw [cells_eq] at hy
          simpa only [Z, libraryInviscidPair, ancestorCentre_eq, latticePt_eq, M, model_measure, Function.comp_apply] using! hN y hy
        · simpa only [avg_eq_library, Z, libraryInviscidPair, ancestorCentre_eq, latticePt_eq,
            M, model_measure, Function.comp_apply, Y] using hL.2.1
        · simp only [avg_eq_library]
          simpa only [cells_eq, Z, libraryInviscidPair, ancestorCentre_eq, latticePt_eq,
            M, model_measure, Function.comp_apply, Y] using hL.2.2.1
      · intro i j hij p hp
        refine Tendsto.congr' (hobs.mono fun N h ↦
          (avg_lintegral_eq h (fun B ↦ opNorm ((B i).1 - (B j).1) ^ p)).symm) ?_
        simpa only [avg_eq_library, D, Z, libraryInviscidPair, ancestorCentre_eq, latticePt_eq,
          M, model_measure, Function.comp_apply, hNorm] using hL.2.2.2 i j hij p hp
  have h := averageConvergence_of_pure hν (fun s hs hv ↦ (hPure s hs hv).1)
  exact ⟨h.measurable, h.bounded, h.polynomial, fun i j hij p hp ↦
    tendsto_of_pure hν (fun s hs hv ↦ (hPure s hs hv).2 i j hij p hp)⟩

private theorem child_subset {n k m : ℤ} {p y : Fin d → ℤ}
    (hn : n ≤ k) (hk : k ≤ m - 2) (hp : p ∈ cells d k (m - 2))
    (hy : y - (3 : ℤ) ^ (k - n).toNat • p ∈ cells d n k) :
    cube (latticePt n y) n ⊆ cube (0 : Vec d) m := by
  let z := y - (3 : ℤ) ^ (k - n).toNat • p
  have hz : z ∈ AnomalousScaling.cellIndex d n k := (cells_eq n k) ▸ hy
  have hsub := IntermittentField.gncells_cube_sub hn hz
  have hpt : latticePt n y = latticePt k p + latticePt n z := by
    have hscale := IntermittentField.osc_latticePt_scale hn p
    change latticePt n ((3 : ℤ) ^ (k - n).toNat • p) = latticePt k p at hscale
    rw [← hscale]
    ext i
    simp only [latticePt, z, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub]
    ring
  refine Set.Subset.trans ?_ (cell_subset hk hp)
  intro x hx
  have hx' : x - latticePt k p ∈ cube (latticePt n z) n := by
    rw [hpt] at hx
    intro i
    simpa only [Pi.add_apply, Pi.sub_apply, sub_sub] using hx i
  rw [← cube_eq, ← latticePt_eq] at hsub
  have hx'' := hsub hx'
  rw [← cube_eq] at hx''
  intro i
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using hx'' i

private theorem separated_averages {A : Type*} {n k m : ℤ} {α : ℝ}
    {X Z : (Fin d → ℤ) × (Fin d → ℤ) → A}
    (h : ∀ p ∈ cells d k (m - 2), ∀ c ∈ separatedPairs α k n p, X c = Z c)
    (g : A → ℝ) :
    (avg (cells d k (m - 2)) fun p ↦
      (∑ᶠ c : separatedPairs α k n p, g (X c)) / Nat.card (separatedPairs α k n p)) =
    avg (cells d k (m - 2)) fun p ↦
      (∑ᶠ c : separatedPairs α k n p, g (Z c)) / Nat.card (separatedPairs α k n p) := by
  refine avg_congr_on fun p hp ↦ ?_
  congr 1
  exact finsum_congr fun c ↦ congrArg g (h p hp c c.2)

/-- The compact separation set agrees with the set of child pairs in the theorem. -/
private theorem separatedPairs_eq (α : ℝ) (k n : ℤ) (p : Fin d → ℤ) :
    separatedPairs α k n p =
      {c | c.1 - (3 : ℤ) ^ (k - n).toNat • p ∈ AnomalousScaling.cellIndex d n k ∧
        c.2 - (3 : ℤ) ^ (k - n).toNat • p ∈ AnomalousScaling.cellIndex d n k ∧
        α * (3 : ℝ) ^ k ≤ ‖AnomalousScaling.latticePt n c.1 - AnomalousScaling.latticePt n c.2‖} := by
  simp only [separatedPairs, cells_eq, latticePt_eq]

private theorem separatedAverage_eq (α : ℝ) (k n m : ℤ)
    (f : (Fin d → ℤ) × (Fin d → ℤ) → ℝ) :
    (avg (cells d k (m - 2)) fun p ↦
      (∑ᶠ c : separatedPairs α k n p, f c) / Nat.card (separatedPairs α k n p)) =
    AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d k (m - 2)) (fun p ↦
      (∑ᶠ c : IntermittentField.Corollaries.Separated.sepPairs d k n α p, f c) /
        Nat.card (IntermittentField.Corollaries.Separated.sepPairs d k n α p)) := by
  rw [avg_eq_library]
  apply congrArg (AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d k (m - 2)))
  funext p
  let avgPair (S : Set ((Fin d → ℤ) × (Fin d → ℤ))) := (∑ᶠ c : S, f c) / Nat.card S
  change avgPair (separatedPairs α k n p) =
    avgPair (IntermittentField.Corollaries.Separated.sepPairs d k n α p)
  apply congrArg avgPair
  rw [separatedPairs_eq]
  rfl

/-- Corollary 3.3(c), separated cells. -/
theorem tendsto_cells_separated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    let Pairs := fun N ↦ separatedPairs (d := d) α (n₁ N) (n₂ N)
    let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → Env d → (Mat d × Mat d) × (Mat d × Mat d) :=
      fun N c ω ↦
        (cellPair (P N) (μE N) (ν N) (m N) (latticePt (n₂ N) c.1) (n₂ N) ω,
          cellPair (P N) (μE N) (ν N) (m N) (latticePt (n₂ N) c.2) (n₂ N) ω)
    let E : ℕ → ((Mat d × Mat d) × (Mat d × Mat d) → ℝ) → Env d → ℝ := fun N g ω ↦
      avg (cells d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, g (X N c ω)) / Nat.card (Pairs N p)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
        ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
          (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
      (∀ᶠ N in atTop, ∀ p ∈ cells d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
        AEMeasurable (X N c) (P N)) ∧
      (∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cells d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X N c ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) := by
  intro Pairs X E Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ Ω₁ mΩ₁ P₁ hP₁ Xl hInd h₀ h₁ h₂ Y
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot
  let D N := {c | ∃ p ∈ cells d (n₁ N) (m N - 2), c ∈ Pairs N p}
  have hn₂ N : n₂ N ≤ m N - 2 := (hn N).1.le.trans (hn N).2
  rw [brownianSL_eq] at h₀ h₁ h₂
  have hC : AverageConvergence P D X E P₁ Y := by
    apply averageConvergence_of_pure hν
    intro s hs hpure
    rcases hpure with hv | hv
    ·
      have hh₁ := library_height_pos hd hγ hcstar.1 hP hs hv (fun N ↦ (hn N).2) hlim₁
      have hh₂ := library_height_pos hd hγ hcstar.1 hP hs hv hn₂ hlim₂
      have hm N : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (n₂ (s N) + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N)
      let F N y := libraryCellPair (M (s N)) (m (s N)) (latticePt (n₂ (s N)) y) (n₂ (s N))
      let Z N (c : (Fin d → ℤ) × (Fin d → ℤ)) (ω : ℤ → ShellField d) := (F N c.1 ω, F N c.2 ω)
      let L N (g : ((Mat d × Mat d) × (Mat d × Mat d)) → ℝ) ω :=
        AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n₁ (s N)) (m (s N) - 2)) fun p ↦
          (∑ᶠ c : IntermittentField.Corollaries.Separated.sepPairs d (n₁ (s N)) (n₂ (s N)) α p,
            g (Z N c ω)) /
            Nat.card (IntermittentField.Corollaries.Separated.sepPairs d (n₁ (s N)) (n₂ (s N)) α p)
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ c ∈ D (s N),
          X (s N) c ω = Z N c (envEquiv ω) := by
        refine Eventually.of_forall fun N ↦ ?_
        filter_upwards [ae_pair_viscous hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N))]
          with ω hω c hc
        obtain ⟨p, hp, hc⟩ := hc
        exact Prod.ext
          (hω _ _ _ (child_subset (hn (s N)).1.le (hn (s N)).2 hp hc.1))
          (hω _ _ _ (child_subset (hn (s N)).1.le (hn (s N)).2 hp hc.2.1))
      have hL := IntermittentField.tendsto_cells_separated d hd cstar hcstar R α hα
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n₁ ∘ s) (n₂ ∘ s) (fun N ↦ hn (s N))
        hm lam₁ lam₂ hlam hh₁ hh₂
        Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) Ω₁ P₁ Xl hInd h₀ h₁ h₂
      have hAvg : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ g, E (s N) g ω = L N g (envEquiv ω) :=
        hobs.mono fun _ h ↦ h.mono fun _ hω g ↦
          (separated_averages (fun p hp c hc ↦ hω c ⟨p, hp, hc⟩) g).trans
            (separatedAverage_eq α _ _ _ (fun c ↦ g (Z _ c (envEquiv _))))
      apply averageConvergence_transfer hobs hAvg
      refine ⟨?_, ?_, ?_⟩
      · refine Eventually.of_forall fun N c hc ↦ ?_
        obtain ⟨p, hp, hc⟩ := hc
        rw [cells_eq] at hp
        change c ∈ separatedPairs α (n₁ (s N)) (n₂ (s N)) p at hc
        rw [separatedPairs_eq] at hc
        exact hL.1 N p hp c hc
      · exact hL.2.1
      · intro g hg hgrowth
        obtain ⟨hi, hY, ht⟩ := hL.2.2 g hg hgrowth
        refine ⟨?_, hY, ?_⟩
        · filter_upwards [hi] with N hN c hc
          obtain ⟨p, hp, hc⟩ := hc
          rw [cells_eq] at hp
          change c ∈ separatedPairs α (n₁ (s N)) (n₂ (s N)) p at hc
          rw [separatedPairs_eq] at hc
          exact hN p hp c hc
        · exact ht
    ·
      have hh₁ := library_height_zero hs hv (fun N ↦ (hn N).2) hlim₁
      have hh₂ := library_height_zero hs hv hn₂ hlim₂
      have hE : ∀ᶠ N in atTop, IntermittentField.IsEnergyMeasure (M (s N)) (m (s N))
          (μE (s N) ∘ envEquiv.symm) := by
        filter_upwards [hs.eventually hμE] with N hN
        exact model_energy (ν := ν (s N)) hd (hγ (s N)) hcstar.1 (hP (s N)) _ _ (hN (hv N))
      let F N y := libraryInviscidPair (μE (s N)) (m (s N)) (latticePt (n₂ (s N)) y) (n₂ (s N))
      let Z N (c : (Fin d → ℤ) × (Fin d → ℤ)) (ω : ℤ → ShellField d) := (F N c.1 ω, F N c.2 ω)
      let L N (g : ((Mat d × Mat d) × (Mat d × Mat d)) → ℝ) ω :=
        AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (n₁ (s N)) (m (s N) - 2)) fun p ↦
          (∑ᶠ c : IntermittentField.Corollaries.Separated.sepPairs d (n₁ (s N)) (n₂ (s N)) α p,
            g (Z N c ω)) /
            Nat.card (IntermittentField.Corollaries.Separated.sepPairs d (n₁ (s N)) (n₂ (s N)) α p)
      have hobs : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ c ∈ D (s N),
          X (s N) c ω = Z N c (envEquiv ω) := by
        filter_upwards [hs.eventually hA] with N hN
        filter_upwards [ae_pair_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) hN]
          with ω hω c _
        exact Prod.ext (hω _ _ _) (hω _ _ _)
      have hL := IntermittentField.tendsto_cells_separated_inviscid d hd cstar hcstar α hα
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N))
        (fun N ↦ hRotM (s N)) (m ∘ s) (n₁ ∘ s) (n₂ ∘ s) (fun N ↦ hn (s N))
        (fun N ↦ μE (s N) ∘ envEquiv.symm) hE lam₁ lam₂ hlam hh₁ hh₂
        Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) Ω₁ P₁ Xl hInd h₀ h₁ h₂
      have hAvg : ∀ᶠ N in atTop, ∀ᵐ ω ∂P (s N), ∀ g, E (s N) g ω = L N g (envEquiv ω) :=
        hobs.mono fun _ h ↦ h.mono fun _ hω g ↦
          (separated_averages (fun p hp c hc ↦ hω c ⟨p, hp, hc⟩) g).trans
            (separatedAverage_eq α _ _ _ (fun c ↦ g (Z _ c (envEquiv _))))
      apply averageConvergence_transfer hobs hAvg
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hL.1] with N hN c hc
        obtain ⟨p, hp, hc⟩ := hc
        rw [cells_eq] at hp
        change c ∈ separatedPairs α (n₁ (s N)) (n₂ (s N)) p at hc
        rw [separatedPairs_eq] at hc
        exact hN p hp c hc
      · exact hL.2.1
      · intro g hg hgrowth
        obtain ⟨hi, hY, ht⟩ := hL.2.2 g hg hgrowth
        refine ⟨?_, hY, ?_⟩
        · filter_upwards [hi] with N hN c hc
          obtain ⟨p, hp, hc⟩ := hc
          rw [cells_eq] at hp
          change c ∈ separatedPairs α (n₁ (s N)) (n₂ (s N)) p at hc
          rw [separatedPairs_eq] at hc
          exact hN p hp c hc
        · exact ht
  refine ⟨hC.measurable.mono (fun _ h p hp c hc ↦ h c ⟨p, hp, hc⟩), hC.bounded, ?_⟩
  intro g hg hgrowth
  obtain ⟨hI, hY, ht⟩ := hC.polynomial g hg hgrowth
  exact ⟨hI.mono (fun _ h p hp c hc ↦ h c ⟨p, hp, hc⟩), hY, ht⟩

/-! ### Product laws and conditional convergence -/

private structure ProductConvergence {A I Ω Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (μ : ℕ → Measure I) (P : ℕ → Measure Ω) (X : ℕ → I × Ω → A)
    (P₀ : Measure Ω₀) (Y : Ω₀ → A) : Prop where
  measurable : ∀ᶠ N in atTop, AEMeasurable (X N) ((μ N).prod (P N))
  bounded : ∀ g : A →ᵇ ℝ,
    Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))
  polynomial : ∀ g : A → ℝ, Continuous g →
    (∃ C q : ℝ, ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) →
    (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (P N))) ∧
    Integrable (fun ω ↦ g (Y ω)) P₀ ∧
    Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))
  conditional : ∀ g : A →ᵇ ℝ,
    Tendsto (fun N ↦ ∫ y, (∫ ω, g (X N (y, ω)) ∂P N - ∫ ω, g (Y ω) ∂P₀) ^ 2 ∂μ N) atTop (𝓝 0)

private theorem productConvergence_of_pure {A I Ω Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ν : ℕ → ℝ} (hν : ∀ N, 0 ≤ ν N)
    {μ : ℕ → Measure I} {P : ℕ → Measure Ω} {X : ℕ → I × Ω → A} {P₀ : Measure Ω₀} {Y : Ω₀ → A}
    (h : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ((∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) →
      ProductConvergence (μ ∘ s) (P ∘ s) (X ∘ s) P₀ Y) : ProductConvergence μ P X P₀ Y := by
  refine ⟨eventually_of_pure hν (fun s hs hv ↦ (h s hs hv).measurable),
    fun g ↦ tendsto_of_pure hν (fun s hs hv ↦ (h s hs hv).bounded g), ?_,
    fun g ↦ tendsto_of_pure hν (fun s hs hv ↦ (h s hs hv).conditional g)⟩
  intro g hg hpoly
  obtain ⟨s, hs, hv⟩ := exists_strictMono_viscosity_subseq ν hν
  exact ⟨eventually_of_pure hν (fun t ht hv' ↦ ((h t ht hv').polynomial g hg hpoly).1),
    ((h s hs.tendsto_atTop hv).polynomial g hg hpoly).2.1,
    tendsto_of_pure hν (fun t ht hv' ↦ ((h t ht hv').polynomial g hg hpoly).2.2)⟩

private def productEnvEquiv {I : Type*} [MeasurableSpace I] :
    I × Env d ≃ᵐ I × (ℤ → ShellField d) :=
  (MeasurableEquiv.refl I).prodCongr envEquiv

private theorem product_map_eq {I : Type*} [MeasurableSpace I] (μ : Measure I) (P : Measure (Env d))
    [SFinite μ] [SFinite P] :
    μ.prod (P.map envEquiv) = (μ.prod P).map productEnvEquiv := by
  calc
    μ.prod (P.map envEquiv) = (μ.map id).prod (P.map envEquiv) := by rw [Measure.map_id]
    _ = _ := Measure.map_prod_map μ P measurable_id envEquiv.measurable

private theorem productConvergence_transfer {A I Ω₀ : Type*} [MeasurableSpace A] [Norm A]
    [TopologicalSpace A] [MeasurableSpace I] [MeasurableSpace Ω₀]
    {μ : ℕ → Measure I} {P : ℕ → Measure (Env d)}
    [∀ N, IsProbabilityMeasure (μ N)] [∀ N, IsProbabilityMeasure (P N)]
    {X : ℕ → I × Env d → A} {Z : ℕ → I × (ℤ → ShellField d) → A}
    {P₀ : Measure Ω₀} {Y : Ω₀ → A}
    (hobs : ∀ᶠ N in atTop, X N =ᵐ[(μ N).prod (P N)] Z N ∘ productEnvEquiv)
    (hl : ProductConvergence μ (fun N ↦ (P N).map envEquiv) Z P₀ Y) :
    ProductConvergence μ P X P₀ Y := by
  have he (g : A → ℝ) :
      (fun N ↦ ∫ p, g (Z N p) ∂(μ N).prod ((P N).map envEquiv)) =ᶠ[atTop]
        fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N) := by
    filter_upwards [hobs] with N hN
    rw [product_map_eq, integral_map_equiv]
    exact integral_congr_ae (hN.mono fun _ h ↦ congrArg g h.symm)
  refine ⟨?_, fun g ↦ (hl.bounded g).congr' (he g), ?_, ?_⟩
  · filter_upwards [hobs, hl.measurable] with N hN hM
    rw [product_map_eq] at hM
    exact ((aemeasurable_map_equiv_iff productEnvEquiv).1 hM).congr hN.symm
  · intro g hg hpoly
    obtain ⟨hi, hY, ht⟩ := hl.polynomial g hg hpoly
    refine ⟨?_, hY, ht.congr' (he g)⟩
    filter_upwards [hobs, hi] with N hN hI
    rw [product_map_eq] at hI
    exact ((integrable_map_equiv productEnvEquiv _).1 hI).congr (hN.mono fun _ h ↦ congrArg g h.symm)
  · intro g
    apply (hl.conditional g).congr'
    filter_upwards [hobs] with N hN
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hN] with y hy
    have h : (∫ ω, g (Z N (y, ω)) ∂(P N).map envEquiv) = ∫ ω, g (X N (y, ω)) ∂P N := by
      rw [integral_map_equiv]
      exact integral_congr_ae (hy.mono fun _ hω ↦ congrArg g hω.symm)
    rw [h]

private theorem cellOf_eq (n : ℤ) (x : Vec d) :
    cellOf n x = IntermittentField.cellOf n x := rfl

private theorem edgeProduct_eq {k : ℕ} (T : RootedMetricTree k) (Ξ : Sym2 T.V → Mat d) (v : T.V) :
    (treeToLibrary T).edgeProduct Ξ v = T.edgeProduct Ξ v := rfl

private theorem sampling_support {V : ℕ} (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ))
    (hπ : S.IsSamplingLaw π) :
    ∀ᵐ q ∂π.toMeasure, ∀ v, cube (latticePt (S.scale v) (q v)) (S.scale v) ⊆ cube (0 : Vec d) S.outer := by
  have h : ∀ᵐ q ∂π.toMeasure, q ∈ π.support := by
    apply ae_iff.2
    exact (π.toMeasure_apply_eq_zero_iff π.support_countable.measurableSet.compl).2 disjoint_compl_right
  filter_upwards [h] with q hq v
  have hdens := (samplingToLibrary S).gnhier_dens ((samplingLaw_iff S π).1 hπ) le_rfl
    ((π.mem_support_iff q).1 hq)
  rw [cube_eq, cube_eq, latticePt_eq]
  exact (hdens.1 v).trans (IntermittentField.gnsplit_cube_mono
    (show (samplingToLibrary S).outer - 2 ≤ S.outer from sub_le_self _ (by norm_num)))

private theorem productObs_viscous {I : Type*} [MeasurableSpace I] {k : ℕ} [NeZero d]
    (hd : 2 ≤ d) {ν γ cstar : ℝ} {P : Measure (Env d)} (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (hc : 0 < cstar) (hP : IsShellModel P γ cstar) (hν : 0 < ν)
    (μE : Env d → VectorMeasure (Vec d) (Mat d)) (μ : Measure I) [IsProbabilityMeasure μ]
    (m : ℤ) (n : Fin k → ℤ) (c : I → Fin k → Vec d)
    (hQ : ∀ᵐ y ∂μ, ∀ i, cube (c y i) (n i) ⊆ cube 0 m) :
    (fun p : I × Env d ↦ fun i ↦ cellPair P μE ν m (c p.1 i) (n i) p.2)
       =ᵐ[μ.prod P] (fun p ↦ fun i ↦ libraryCellPair (libraryModel (ν := ν) hd hγ hc hP)
         m (c p.1 i) (n i) p.2) ∘ productEnvEquiv := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ,
    Measure.quasiMeasurePreserving_snd.ae (ae_pair_viscous hd hγ hc hP hν μE)] with p hp hω
  funext i
  exact hω m (n i) (c p.1 i) (hp i)

private theorem productObs_zero {I : Type*} [MeasurableSpace I] {k : ℕ} [NeZero d]
    (hd : 2 ≤ d) {ν γ cstar : ℝ} {P : Measure (Env d)} (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (hc : 0 < cstar) (hP : IsShellModel P γ cstar) (hν : ν = 0)
    (μE : Env d → VectorMeasure (Vec d) (Mat d)) (μ : Measure I)
    (m : ℤ) (n : Fin k → ℤ) (c : I → Fin k → Vec d)
    (hA : ∀ᵐ ω ∂(libraryModel (ν := ν) hd hγ hc hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    (fun p : I × Env d ↦ fun i ↦ cellPair P μE ν m (c p.1 i) (n i) p.2)
      =ᵐ[μ.prod P] (fun p ↦ fun i ↦ libraryInviscidPair μE m (c p.1 i) (n i) p.2) ∘ productEnvEquiv := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pair_zero hd hγ hc hP hν μE hA)]
    with p hω
  funext i
  exact hω m (n i) (c p.1 i)

/-! ### Genealogy limits -/

/-- Theorem 3.2(a), translated cells. -/
theorem tendsto_cells_translated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N i, molecularRatio (ν N) (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    let X : ℕ → Vec d × Env d → Fin k → Mat d × Mat d := fun N p i ↦
      cellPair (P N) (μE N) (ν N) (m N)
        (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i) p.2
    IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
      let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
          Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((μ N).prod (P N))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω)) ∂(P N) -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)) := by
  intro X
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot
  let _ : ∀ N, IsProbabilityMeasure (μ N) := hμ
  let _ : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hP N).isProbabilityMeasure
  let outer := m
  let scale := n
  let centre N (u : Vec d) i := latticePt (n N i) (cellOf (n N i) (u + r N i))
  have hQ N : ∀ᵐ u ∂μ N, ∀ i, cube (centre N u i) (n N i) ⊆ cube (0 : Vec d) (m N) := by
    filter_upwards [ae_all_iff.2 (hr N)] with u hu i
    exact cellOf_subset (hn N i) (hu i)
  have hdensL N : μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (AnomalousScaling.cube 0 (m N - 2)) := by
    rw [← cube_eq]
    exact hdens N
  have hPure (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hpure : (∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) :
      IsTreeData (fun i ↦ lam i i) lam ∧
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
        (T : RootedMetricTree k), T.height = (fun i ↦ lam i i) →
        T.branchHeight = lam →
      ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
        (Ξ : Sym2 T.V → Ω₁ → Mat d),
        IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
        let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
          (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
            Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
              T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
        ProductConvergence (μ ∘ s) (P ∘ s) (X ∘ s) P₁ Y := by
    rcases hpure with hv | hv
    ·
      have hh i j := library_height_pos hd hγ hcstar.1 hP hs hv (m := m)
        (n := fun N ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j))
        (fun N ↦ pairScale_le _ _ _ _ _) (hlim i j)
      simp only [pairScale_eq] at hh
      have hm N i : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (scale (s N) i + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N) i
      let Z N (p : Vec d × (ℤ → ShellField d)) i := libraryCellPair (M (s N)) (outer (s N))
        (centre (s N) p.1 i) (scale (s N) i) p.2
      have hobs : ∀ᶠ N in atTop, X (s N) =ᵐ[(μ (s N)).prod (P (s N))] Z N ∘ productEnvEquiv := by
        exact Eventually.of_forall fun N ↦
          productObs_viscous hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) (μ (s N))
            (outer (s N)) (scale (s N)) (centre (s N)) (hQ (s N))
      have hL := IntermittentField.tendsto_cells_translated d hd cstar hcstar k hk K R
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N)) (fun N ↦ hRotM (s N))
        (m ∘ s) (n ∘ s) (fun N i ↦ hn (s N) i) hm
        (μ ∘ s) (fun N ↦ hμ (s N)) (fun N ↦ hdensL (s N)) (r ∘ s)
        (fun N ↦ hr0 (s N)) (fun N i ↦ by
          change ∀ᵐ u ∂μ (s N), u + r (s N) i ∈ AnomalousScaling.cube 0 (m (s N) - 2)
          rw [← cube_eq]
          exact hr (s N) i)
        lam hh
      refine ⟨hL.1, ?_⟩
      intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
      have hΞL : MatrixChaos.IsEdgeFamily (treeToLibrary T) P₁ Ξ P₀
          (MatrixChaos.brownianSL (slBrownianToLibrary hG₀)) := by
        refine ⟨hΞ.indep, fun E hE ↦ ?_⟩
        rw [← brownianSL_eq hG₀]
        exact hΞ.law E hE
      have h := hL.2 Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) (treeToLibrary T) hT hB Ω₁ P₁ Ξ hΞL
      apply productConvergence_transfer hobs
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Z, libraryCellPair, outer, scale, centre, latticePt_eq, cellOf_eq, edgeProduct_eq, M, model_measure, Function.comp_apply, Y] using! Eventually.of_forall h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    ·
      have hh i j := library_height_zero hs hv (m := m)
        (n := fun N ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j))
        (fun N ↦ pairScale_le _ _ _ _ _) (hlim i j)
      simp only [pairScale_eq] at hh
      have hE : ∀ᶠ N in atTop, IntermittentField.IsEnergyMeasure (M (s N)) (outer (s N))
          (μE (s N) ∘ envEquiv.symm) := by
        filter_upwards [hs.eventually hμE] with N hN
        exact model_energy (ν := ν (s N)) hd (hγ (s N)) hcstar.1 (hP (s N)) _ _ (hN (hv N))
      let Z N (p : Vec d × (ℤ → ShellField d)) i := libraryInviscidPair (μE (s N)) (outer (s N))
        (centre (s N) p.1 i) (scale (s N) i) p.2
      have hobs : ∀ᶠ N in atTop, X (s N) =ᵐ[(μ (s N)).prod (P (s N))] Z N ∘ productEnvEquiv := by
        filter_upwards [hs.eventually hA] with N hN
        exact productObs_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) (μ (s N))
          (outer (s N)) (scale (s N)) (centre (s N)) hN
      have hL := IntermittentField.tendsto_cells_translated_inviscid d hd cstar hcstar k hk K
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N)) (fun N ↦ hRotM (s N))
        (m ∘ s) (n ∘ s) (fun N i ↦ hn (s N) i)
        (μ ∘ s) (fun N ↦ hμ (s N)) (fun N ↦ hdensL (s N)) (r ∘ s)
        (fun N ↦ hr0 (s N)) (fun N i ↦ by
          change ∀ᵐ u ∂μ (s N), u + r (s N) i ∈ AnomalousScaling.cube 0 (m (s N) - 2)
          rw [← cube_eq]
          exact hr (s N) i)
        (fun N ↦ μE (s N) ∘ envEquiv.symm) hE lam hh
      refine ⟨hL.1, ?_⟩
      intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
      have hΞL : MatrixChaos.IsEdgeFamily (treeToLibrary T) P₁ Ξ P₀
          (MatrixChaos.brownianSL (slBrownianToLibrary hG₀)) := by
        refine ⟨hΞ.indep, fun E hE ↦ ?_⟩
        rw [← brownianSL_eq hG₀]
        exact hΞ.law E hE
      have h := hL.2 Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) (treeToLibrary T) hT hB Ω₁ P₁ Ξ hΞL
      apply productConvergence_transfer hobs
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Z, libraryInviscidPair, outer, scale, centre, latticePt_eq, cellOf_eq, edgeProduct_eq, M, model_measure, Function.comp_apply, Y] using! h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
  obtain ⟨s, hs, hv⟩ := exists_strictMono_viscosity_subseq ν hν
  refine ⟨(hPure s hs.tendsto_atTop hv).1, ?_⟩
  intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
  have h : ProductConvergence μ P X P₁ Y :=
    productConvergence_of_pure hν fun t ht hνt ↦
      (hPure t ht hνt).2 Ω₀ P₀ G₀ hG₀ T hT hB Ω₁ P₁ Ξ hΞ
  exact ⟨h.measurable, h.bounded, h.polynomial, h.conditional⟩

/-- Theorem 3.2(b), hierarchical sampling. -/
theorem tendsto_cells_hierarchical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) ((S N).outer) (μE N))
    (hϱ : ∀ N v, molecularRatio (ν N) (γ N) cstar ((S N).scale v + 2) ≤ R)
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N)) :
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    let X : ℕ → (Fin V → Fin d → ℤ) × Env d → Fin V → Mat d × Mat d := fun N p v ↦
      cellPair (P N) (μE N) (ν N) (S N).outer
        (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v) p.2
    IsTreeData lam lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree V), T.height = lam → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
      let Y : Ω₁ → Fin V → Mat d × Mat d := fun ω v ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
          Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((π N).toMeasure.prod (P N))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop,
          Integrable (fun p ↦ g (X N p)) ((π N).toMeasure.prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂(P N) -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂(π N).toMeasure) atTop (𝓝 0)) := by
  intro lam₂ X
  let μs N := (π N).toMeasure
  have hμs (N : ℕ) : IsProbabilityMeasure (μs N) := inferInstance
  have : NeZero d := ⟨by omega⟩
  let M (N : ℕ) := libraryModel (ν := ν N) hd (hγ N) hcstar.1 (hP N)
  have hM N : AnomalousScaling.IsShellModel (M N) (γ N) cstar :=
    isShellModel_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N)
  have hRotM N : AnomalousScaling.IsRotationInvariant (M N) :=
    isRotationInvariant_toModel hd (hγ N) hcstar.1 (libViscosity_pos (ν N)) (hP N) (hRot N)
  have hA := model_inviscid_eventually (ν := ν) hd hcstar hγ hγ0 hP hRot
  let _ : ∀ N, IsProbabilityMeasure (μs N) := hμs
  let _ : ∀ N, IsProbabilityMeasure (P N) := fun N ↦ (hP N).isProbabilityMeasure
  let Sl N := samplingToLibrary (S N)
  have hπl N := (samplingLaw_iff (S N) (π N)).1 (hπ N)
  have hbufl N : (Sl N).buffer ≤ Kb := hbuf N
  have hSub (s : ℕ → ℕ) : (fun v w : Fin V ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (Sl (s 0)).parent^[k] v = u) ∧
        ∃ k : ℕ, (Sl (s 0)).parent^[k] w = u}, lam u) = lam₂ := by
    have hp : (Sl (s 0)).parent = (S 0).parent := hpar (s 0)
    exact congrArg (fun par : Fin V → Fin V ↦ fun v w : Fin V ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, par^[k] v = u) ∧ ∃ k : ℕ, par^[k] w = u}, lam u) hp
  let outer N := (S N).outer
  let scale N := (S N).scale
  let centre N (q : Fin V → Fin d → ℤ) v := latticePt (scale N v) (q v)
  have hQ N : ∀ᵐ q ∂μs N, ∀ v, cube (centre N q v) (scale N v) ⊆ cube (0 : Vec d) (outer N) :=
    sampling_support (S N) (π N) (hπ N)
  have hPure (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hpure : (∀ N, 0 < ν (s N)) ∨ ∀ N, ν (s N) = 0) :
      IsTreeData lam lam₂ ∧
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
        (T : RootedMetricTree V), T.height = lam → T.branchHeight = lam₂ →
      ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
        (Ξ : Sym2 T.V → Ω₁ → Mat d),
        IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
        let Y : Ω₁ → Fin V → Mat d × Mat d := fun ω v ↦
          (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
            Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
              T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))
        ProductConvergence (μs ∘ s) (P ∘ s) (X ∘ s) P₁ Y := by
    rcases hpure with hv | hv
    ·
      have hh v := library_height_pos hd hγ hcstar.1 hP hs hv (m := outer) (n := fun N ↦ scale N v)
        (fun N ↦ (S N).scale_le v) (hlim v)
      have hm N i : AnomalousScaling.molecularRatio (M (s N)).nu (γ (s N)) cstar (scale (s N) i + 2) ≤ R := by
        rw [model_molecular hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N)]
        exact hϱ (s N) i
      let Z N (p : (Fin V → Fin d → ℤ) × (ℤ → ShellField d)) i := libraryCellPair (M (s N)) (outer (s N))
        (centre (s N) p.1 i) (scale (s N) i) p.2
      have hobs : ∀ᶠ N in atTop, X (s N) =ᵐ[(μs (s N)).prod (P (s N))] Z N ∘ productEnvEquiv := by
        exact Eventually.of_forall fun N ↦
          productObs_viscous hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) (μs (s N))
            (outer (s N)) (scale (s N)) (centre (s N)) (hQ (s N))
      have hL := IntermittentField.tendsto_cells_hierarchical d hd cstar hcstar V R Kb
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N)) (fun N ↦ hRotM (s N))
        (Sl ∘ s)
        (fun N ↦ (hroot (s N)).trans (hroot (s 0)).symm)
        (fun N ↦ (hpar (s N)).trans (hpar (s 0)).symm)
        (fun N v ↦ (hrule (s N) v).trans (hrule (s 0) v).symm) (fun N ↦ hbufl (s N))
        hm lam hh (π ∘ s) (fun N ↦ hπl (s N))
      simp only [Function.comp_apply] at hL
      rw [hSub s] at hL
      refine ⟨hL.1, ?_⟩
      intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
      have hΞL : MatrixChaos.IsEdgeFamily (treeToLibrary T) P₁ Ξ P₀
          (MatrixChaos.brownianSL (slBrownianToLibrary hG₀)) := by
        refine ⟨hΞ.indep, fun E hE ↦ ?_⟩
        rw [← brownianSL_eq hG₀]
        exact hΞ.law E hE
      have h := hL.2 Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) (treeToLibrary T) hT hB Ω₁ P₁ Ξ hΞL
      apply productConvergence_transfer hobs
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Z, libraryCellPair, outer, scale, centre, latticePt_eq, cellOf_eq, edgeProduct_eq, M, model_measure, Function.comp_apply, Y, μs, Sl, samplingToLibrary] using! Eventually.of_forall h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    ·
      have hh v := library_height_zero hs hv (m := outer) (n := fun N ↦ scale N v)
        (fun N ↦ (S N).scale_le v) (hlim v)
      have hE : ∀ᶠ N in atTop, IntermittentField.IsEnergyMeasure (M (s N)) (outer (s N))
          (μE (s N) ∘ envEquiv.symm) := by
        filter_upwards [hs.eventually hμE] with N hN
        exact model_energy (ν := ν (s N)) hd (hγ (s N)) hcstar.1 (hP (s N)) _ _ (hN (hv N))
      let Z N (p : (Fin V → Fin d → ℤ) × (ℤ → ShellField d)) i := libraryInviscidPair (μE (s N)) (outer (s N))
        (centre (s N) p.1 i) (scale (s N) i) p.2
      have hobs : ∀ᶠ N in atTop, X (s N) =ᵐ[(μs (s N)).prod (P (s N))] Z N ∘ productEnvEquiv := by
        filter_upwards [hs.eventually hA] with N hN
        exact productObs_zero hd (hγ (s N)) hcstar.1 (hP (s N)) (hv N) (μE (s N)) (μs (s N))
          (outer (s N)) (scale (s N)) (centre (s N)) hN
      have hL := IntermittentField.tendsto_cells_hierarchical_inviscid d hd cstar hcstar V Kb
        (γ ∘ s) (fun N ↦ (hγ (s N)).1) (hγ0.comp hs) (M ∘ s) (fun N ↦ hM (s N)) (fun N ↦ hRotM (s N))
        (Sl ∘ s)
        (fun N ↦ (hroot (s N)).trans (hroot (s 0)).symm)
        (fun N ↦ (hpar (s N)).trans (hpar (s 0)).symm)
        (fun N v ↦ (hrule (s N) v).trans (hrule (s 0) v).symm) (fun N ↦ hbufl (s N))
        (fun N ↦ μE (s N) ∘ envEquiv.symm) hE lam hh (π ∘ s) (fun N ↦ hπl (s N))
      simp only [Function.comp_apply] at hL
      rw [hSub s] at hL
      refine ⟨hL.1, ?_⟩
      intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
      have hΞL : MatrixChaos.IsEdgeFamily (treeToLibrary T) P₁ Ξ P₀
          (MatrixChaos.brownianSL (slBrownianToLibrary hG₀)) := by
        refine ⟨hΞ.indep, fun E hE ↦ ?_⟩
        rw [← brownianSL_eq hG₀]
        exact hΞ.law E hE
      have h := hL.2 Ω₀ P₀ G₀ (slBrownianToLibrary hG₀) (treeToLibrary T) hT hB Ω₁ P₁ Ξ hΞL
      apply productConvergence_transfer hobs
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Z, libraryInviscidPair, outer, scale, centre, latticePt_eq, cellOf_eq, edgeProduct_eq, M, model_measure, Function.comp_apply, Y, μs, Sl, samplingToLibrary] using! h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
  obtain ⟨s, hs, hv⟩ := exists_strictMono_viscosity_subseq ν hν
  refine ⟨(hPure s hs.tendsto_atTop hv).1, ?_⟩
  intro Ω₀ mΩ₀ P₀ hP₀ G₀ hG₀ T hT hB Ω₁ mΩ₁ P₁ hP₁ Ξ hΞ Y
  have h : ProductConvergence μs P X P₁ Y :=
    productConvergence_of_pure hν fun t ht hνt ↦
      (hPure t ht hνt).2 Ω₀ P₀ G₀ hG₀ T hT hB Ω₁ P₁ Ξ hΞ
  exact ⟨h.measurable, h.bounded, h.polynomial, h.conditional⟩

end IFC

end
end IntermittencyChallenge
end
