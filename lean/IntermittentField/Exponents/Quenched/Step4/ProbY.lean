module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Exponents.Second.Cell
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Conventions.Ratio
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Heights.Profile
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Zero.Comparison.Energy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.BorelCantelli

/-!
# Step 2: second line of (e.ex.as), deterministic, probabilistic and almost sure forms (08:296-299).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 2: the second inequality of (e.ex.as) at positive viscosity (08:297) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

theorem quenched_det_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ω : ℤ → ShellField d) (ξ c : Vec d) (i : ℤ), i + 2 ≤ 0 → cube c (i + 2) ⊆ cube 0 0 →
      M.nu ≤ profile 0 γ cstar ((i + 2 : ℤ) : ℝ) → ∀ K : ℝ,
      exjZ M (N := 0) (fun _ ↦ c) (i + 2) ω ≤ K →
      vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ) ≤
        4 * C₂ * (3 : ℝ) ^ (γ * ((i : ℝ) + 2)) * K ^ 4 *
          cubeOscillation (cube c (i + 2)) (i + 2) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
            (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ 2 := by
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hc
  obtain ⟨C₂, hC₂, HC⟩ := extwo_cacc_det d
  refine ⟨γ₁, C₂, hγ₁, hC₂, fun γ hγ hle M hM hrot ω ξ c i hi hU hν K hZ ↦ ?_⟩
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hQD : cube c i ⊆ cube 0 0 :=
    (AnomalousScaling.TwoLevel.chainA_cube_subset c (by omega : i ≤ i + 2)).trans hU
  have hrat := (HR γ hγ hle M hM hrot 0 (i + 2) hi).2 hν
  have hγN : (3 : ℝ) ^ (-(γ * (((0 : ℤ) : ℝ) - ((i + 2 : ℤ) : ℝ)))) = (3 : ℝ) ^ (γ * ((i : ℝ) + 2)) := by
    congr 2; push_cast; ring
  rw [hγN] at hrat
  have hcacc := HC M ω ξ hU (exjZ_ge M (N := 0) (fun _ ↦ c) (i + 2) ω 0)
  have hy0 := equi_energy_nonneg M 0 i c ξ hQD ω
  have hZ1 := extwo_one_le_exjZ M ω c (i + 2)
  have hZK : exjZ M (N := 0) (fun _ ↦ c) (i + 2) ω ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (by linarith) hZ 4
  set m := cubeOscillation (cube c (i + 2)) (i + 2) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
    (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) with hm
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  set Z := exjZ M (N := 0) (fun _ ↦ c) (i + 2) ω
  have h1 : sigmaBar M 0 * vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ) ≤
      sigmaBar M 0 * (4 * C₂ * (3 : ℝ) ^ (γ * ((i : ℝ) + 2)) * K ^ 4 * m ^ 2) := by
    refine hcacc.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ C₂ * Z ^ 4 * m ^ 2)
    have h3 : 0 ≤ (3 : ℝ) ^ (γ * ((i : ℝ) + 2)) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hZK (mul_nonneg (mul_nonneg hC₂.le h3) hm2)
    have h5 := hσ 0
    nlinarith [h2, h4, h5]
  exact le_of_mul_le_mul_left h1 (hσ 0)

end

section
/-! ### Quenched exponents, Step 2: `M(U; u^ν_0[ξ]) → M(U; u⁰_0[ξ])` as `ν ↓ 0` (08:297, Theorem 3.1(a)) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

theorem quenched_osc_tendsto (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ cubeOscillation (cube c l) l
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
            (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, -, H'⟩ := H γ hγ hle
  filter_upwards [(H' M hM hrot).1] with ω hω ξ c l hsub
  obtain ⟨hc, -, hlim⟩ := (hω 0 ξ).1
  have hdom := cube_isDomain c l
  have hfin : volume (cube c l) ≠ ⊤ := hdom.2.1.measure_lt_top.ne
  have hpos : 0 < (volume (cube c l)).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hfin
  have hmem : ∀ ν : {v : ℝ // 0 < v}, MemLp (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) 2 (volume.restrict (cube c l)) := fun ν ↦ by
    have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
    exact (exosc_memLp_of_continuous (measurableSet_cube _ _) hdom.2.1 hℓ).add
      ((Lp.memLp (DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0)
        (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))).mono_measure
          (Measure.restrict_mono_set _ hsub))
  exact exosc_tendsto_oscillation (measurableSet_cube _ _) hpos hfin hsub l hmem
    (exosc_memLp_of_continuous (measurableSet_cube _ _) hdom.2.1 hc) hlim

end

section
/-! ### Quenched exponents, Step 2: the second inequality of (e.ex.as) at viscosity `0` (08:296-299) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_prob_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (j : ℕ) (t : ℝ), 2 ≤ j → 1 ≤ t →
      M.P.toMeasure {ω | ∃ y ∈ cellIndex d (-(j : ℤ)) 0, cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 ∧
        ∃ ξ : Vec d, C' * (3 : ℝ) ^ (-(γ * j)) * (C * (1 + t) ^ 6) ^ 4 *
          cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ 2 <
          vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ)} ≤
        ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-t)) := by
  obtain ⟨C, γt, hC, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γ₁, C₂, hγ₁, hC₂, H1⟩ := quenched_det_Y d hd cstar hc
  obtain ⟨γ₃, hγ₃, H3⟩ := zcomp_tendsto_errY d hd cstar hc
  obtain ⟨γ₄, hγ₄, H4⟩ := quenched_osc_tendsto d hd cstar hc.1
  refine ⟨C, 36 * C₂, min (min (min γt γ₁) (min γ₃ γ₄)) 1, hC, by positivity,
    lt_min (lt_min (lt_min hγt hγ₁) (lt_min hγ₃ hγ₄)) one_pos,
    fun γ hγ hle M hM hrot μ hμ j t hj ht ↦ ?_⟩
  classical
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle1, hle2⟩, hle3, hle4⟩, hle5⟩ := hle
  set P := M.P.toMeasure with hP
  set S := cellIndex d (-(j : ℤ)) 0 with hS
  obtain ⟨ν, hν, hY⟩ := quenched_cells_seq M μ hμ j fun y hQ ↦
    H3 γ hγ hle3 M hM hrot 0 μ hμ (-(j : ℤ)) y hQ 1 one_pos
  set Mi : ℕ → ABKModel d := fun i ↦ { M with nu := (ν i).1, nu_pos := (ν i).2 } with hMi
  set Kc : ℝ := 36 * C₂ * (3 : ℝ) ^ (-(γ * j)) * (C * (1 + t) ^ 6) ^ 4 with hKc
  set F : Set (S → Mat d × (Vec d → ℝ)) := {x | ∀ (y : S),
    cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2) ⊆ cube 0 0 → ∀ ξ : Vec d,
    vecDot ξ (matVecMul (x y).1 ξ) ≤ Kc * (x y).2 ξ ^ 2} with hFdef
  have hF : IsClosed F := by
    have : F = ⋂ (y : S) (_ : cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2) ⊆ cube 0 0) (ξ : Vec d),
        {x : S → Mat d × (Vec d → ℝ) | vecDot ξ (matVecMul (x y).1 ξ) ≤ Kc * (x y).2 ξ ^ 2} := by
      ext x; simp [hFdef]
    rw [this]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun ξ ↦ isClosed_le ?_ ?_
    · simp only [vecDot, matVecMul]; fun_prop
    · fun_prop
  set X : ℕ → (ℤ → ShellField d) → (S → Mat d × (Vec d → ℝ)) := fun i ω y ↦
    (energyTensor (Mi i) 0 (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))) ω,
      fun ξ ↦ if cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2) ⊆ cube 0 0 then
        cubeOscillation (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2)) (-(j : ℤ) + 2)
        (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν i).1 0 ω)
          (coeffField_isUniformlyElliptic (ν i).2 0 ω (cube_isDomain 0 0).2.1) ξ 0) else 0) with hX
  set X' : (ℤ → ShellField d) → (S → Mat d × (Vec d → ℝ)) := fun ω y ↦
    ((volume (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))),
      fun ξ ↦ if cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2) ⊆ cube 0 0 then
        cubeOscillation (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2)) (-(j : ℤ) + 2)
        (inviscidSolution 0 ξ ω) else 0) with hX'
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun i ↦ X i ω) atTop (𝓝 (X' ω)) := by
    have hosc : ∀ᵐ ω ∂P, ∀ (ξ c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 → Tendsto (fun i ↦ cubeOscillation (cube c l) l
        (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν i).1 0 ω)
          (coeffField_isUniformlyElliptic (ν i).2 0 ω (cube_isDomain 0 0).2.1) ξ 0)) atTop
        (𝓝 (cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω))) := by
      filter_upwards [H4 γ hγ hle4 M hM hrot] with ω hω ξ c l hcl
      exact (hω ξ c l hcl).comp hν
    filter_upwards [hY, hosc] with ω hYω hoω
    refine tendsto_pi_nhds.2 fun y ↦ Tendsto.prodMk_nhds (hYω y) (tendsto_pi_nhds.2 fun ξ ↦ ?_)
    by_cases hU : cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ) + 2) ⊆ cube 0 0
    · simpa only [hX, hX', hU, ite_true] using hoω ξ _ _ hU
    · simpa only [hX, hX', hU, ite_false] using tendsto_const_nhds
  have hp0 : 0 < profile 0 γ cstar (((-(j : ℤ) + 2 : ℤ)) : ℝ) := profile_pos (ν := 0) hγ hc.1 _
  have hev : ∀ᶠ i : ℕ in atTop, (ν i).1 ≤ profile 0 γ cstar (((-(j : ℤ) + 2 : ℤ)) : ℝ) := by
    have h0 : Tendsto (fun i : ℕ ↦ (ν i).1) atTop (𝓝 0) :=
      (tendsto_comap_iff.1 hν).mono_right nhdsWithin_le_nhds
    exact (h0.eventually (gt_mem_nhds hp0)).mono fun i hi ↦ hi.le
  have key := quenched_closed_limit P hF hconv (δ := ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) *
    ENNReal.ofReal (C * Real.exp (-t))) (hev.mono fun i hi ↦
    quenched_union_cells (Mi i) j (-(j : ℤ) + 2) (K := C * (1 + t) ^ 6)
      (fun y ↦ HT γ (Mi i) hM hrot hle1 _ _ (by omega) t ht) fun ω hω y hU ξ ↦ by
      have h1 := H1 γ hγ hle2 (Mi i) hM hrot ω ξ (latticePt (-(j : ℤ)) y) (-(j : ℤ)) (by omega) hU hi
        (C * (1 + t) ^ 6) (hω y)
      simp only [hX, hU, ite_true]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have e : (3 : ℝ) ^ (γ * (((-(j : ℤ) : ℤ) : ℝ) + 2)) ≤ 9 * (3 : ℝ) ^ (-(γ * j)) := by
        have : (3 : ℝ) ^ (γ * (((-(j : ℤ) : ℤ) : ℝ) + 2)) = (3 : ℝ) ^ (-(γ * j)) * (3 : ℝ) ^ (2 * γ) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        rw [this, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (3 : ℝ) ^ (2 * γ) ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 9 := by norm_num
      calc 4 * C₂ * (3 : ℝ) ^ (γ * (((-(j : ℤ) : ℤ) : ℝ) + 2)) * (C * (1 + t) ^ 6) ^ 4
          ≤ 4 * C₂ * (9 * (3 : ℝ) ^ (-(γ * j))) * (C * (1 + t) ^ 6) ^ 4 := by gcongr
        _ = Kc := by rw [hKc]; ring)
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨y, hy, hU, ξ, h⟩ hω
  have := hω ⟨y, hy⟩ hU ξ
  simp only [hX', hU, ite_true] at this
  exact absurd this (not_le.2 (by simpa [hKc, mul_assoc] using h))

end

section
/-! ### Quenched exponents, Step 2: (e.ex.as), second line, almost surely for large `j` (08:296-299) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_as_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
        cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 → ∀ ξ : Vec d,
        vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
          C * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * j)) *
            cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2)
              (inviscidSolution 0 ξ ω) ^ 2 := by
  obtain ⟨C₀, C', γ₀, hC₀, hC', hγ₀, H⟩ := quenched_prob_Y d hd cstar hc
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = d * Real.log 3 + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  refine ⟨C' * C₀ ^ 4 * (2 * L + 1) ^ 24, γ₀, by positivity, hγ₀, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  filter_upwards [quenched_bc_cells (P := M.P.toMeasure) d hC₀ hL 2 (E := fun j t ↦
    {ω | ∃ y ∈ cellIndex d (-(j : ℤ)) 0, cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2) ⊆ cube 0 0 ∧
        ∃ ξ : Vec d, C' * (3 : ℝ) ^ (-(γ * j)) * (C₀ * (1 + t) ^ 6) ^ 4 *
          cubeOscillation (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ) + 2)) (-(j : ℤ) + 2)
            (inviscidSolution 0 ξ ω) ^ 2 <
          vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ)})
    fun j hj t ht ↦ H γ hγ hle M hM hrot μ hμ j t hj ht] with ω hω
  filter_upwards [hω] with j hj y hy hU ξ
  have hj' := not_lt.1 fun h ↦ hj ⟨y, hy, hU, ξ, h⟩
  refine hj'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h1 : 1 + L * ((j : ℝ) + 2) ≤ (2 * L + 1) * ((j : ℝ) + 3) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ L) (Nat.cast_nonneg (α := ℝ) j)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : (1 + L * ((j : ℝ) + 2)) ^ 24 ≤ ((2 * L + 1) * ((j : ℝ) + 3)) ^ 24 :=
    pow_le_pow_left₀ (by positivity) h1 24
  rw [mul_pow] at h2
  calc C' * (3 : ℝ) ^ (-(γ * j)) * (C₀ * (1 + L * ((j : ℝ) + 2)) ^ 6) ^ 4
      = C' * C₀ ^ 4 * (1 + L * ((j : ℝ) + 2)) ^ 24 * (3 : ℝ) ^ (-(γ * j)) := by ring
    _ ≤ C' * C₀ ^ 4 * ((2 * L + 1) ^ 24 * ((j : ℝ) + 3) ^ 24) * (3 : ℝ) ^ (-(γ * j)) := by gcongr
    _ = _ := by ring

end

end IntermittentField
