module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Restrict
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Doubling.Chain
import ScalarMultifractal.One.Doubling.Count
import ScalarMultifractal.One.Doubling.GoodCell
import ScalarMultifractal.One.Pair.CellDim
import ScalarMultifractal.One.Pair.Constants
import ScalarMultifractal.One.Pair.Density
import ScalarMultifractal.One.Pair.Failure
import ScalarMultifractal.One.Pair.Limit
import ScalarMultifractal.One.Pair.Windows

/-! # From the central ninth to the cube (Section 14.1, Step 6)

Source: `sections/14b-one.tex:160-215`. If with probability at least `1/4` the local dimensions of the
energy measure `τ` are in a Borel set `S` at almost every point of `A_*`, then almost surely they are in
`S` at almost every point of the closed cube. The threshold for `γ` does not depend on `S`. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Doubling

open Blocks Pair

variable {d : ℕ}

/-- The event `𝖠` that the local dimensions are in `S` at almost every point of `A_*`. -/
theorem measurableSet_dims_central {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → VectorMeasure (Vec d) (Mat d)} (hA : ∀ ω E, MeasurableSet E → (A ω E).PosSemidef)
    (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ A ω E) {S : Set (EReal × EReal)} (hS : MeasurableSet S) :
    MeasurableSet {ω | traceMeasure (A ω) (hA ω) (dimSet Sᶜ (A ω) (hA ω)) = 0} := by
  have h (ω : Ω) : traceMeasure (A ω) (hA ω) (dimSet Sᶜ (A ω) (hA ω)) =
      ENNReal.ofReal (Matrix.trace (dimRestrict Sᶜ (A ω) (hA ω) univ)) := by
    rw [← traceMeasure_apply (posSemidef_dimRestrict (hA ω) hS.compl) .univ,
      traceMeasure_dimRestrict (hA ω) hS.compl, Measure.restrict_apply_univ]
  simp only [h]
  have h1 := measurable_dimRestrict hA hm hS.compl .univ
  exact (Finset.measurable_sum _ fun i _ ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp h1)).ennreal_ofReal
      (measurableSet_singleton 0)

private theorem half_mass_le {τ : Measure (Vec d)} [IsFiniteMeasure τ] {I E : Set (Vec d)}
    (hE : MeasurableSet E) (h : τ.real (I ∩ Eᶜ) ≤ 1 / 2 * τ.real I) : 1 / 2 * τ I ≤ τ (I ∩ E) := by
  have h1 := measureReal_inter_add_sdiff (μ := τ) (s := I) hE
  rw [sdiff_eq] at h1
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def]
  linarith

/-- **The sequence of viscosities and the event of the windows of all cells.** -/
private theorem exists_seq_cells {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ) :
    haveI := neZero_of_model M
    ∃ ν : ℕ → {v : ℝ // 0 < v},
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ χ : Vec d → ℝ, Continuous χ →
          Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω))) ∧
        ∀ (l : ℤ) (z : Fin d → ℤ),
          (∀ χ : Vec d → ℝ, Continuous χ →
            Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity γ (l + 2) (ν n))
              (freshEnv γ (latticePt l z) (l + 2) ω) χ) atTop
              (𝓝 (∫ᵛ y, χ y ∂•μ (freshEnv γ (latticePt l z) (l + 2) ω)))) ∧
          ∀ (v : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
            v.1 * ∫ y in cube (latticePt l z) (l + 2), χ ((3 : ℝ) ^ (-(l + 2)) • (y - latticePt l z)) *
              vecNormSq (solutionGrad (cube (latticePt l z) (l + 2)) (cube_isDomain (latticePt l z) (l + 2))
                (coeffField v.1 (l + 2) ω) (coeffField_isUniformlyElliptic v.2 (l + 2) ω
                  (cube_isDomain (latticePt l z) (l + 2)).2.1) ζ 0 y) =
            sigmaBar { M with nu := v.1, nu_pos := v.2 } (l + 2) *
              (volume (cube (latticePt l z : Vec d) (l + 2))).toReal *
              vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity γ (l + 2) v)
                (freshEnv γ (latticePt l z) (l + 2) ω) χ) ζ) := by
  have := neZero_of_model M
  let x (p : Option (ℤ × (Fin d → ℤ))) : Vec d := p.elim 0 fun p ↦ latticePt p.1 p.2
  let w (p : Option (ℤ × (Fin d → ℤ))) : ℤ := p.elim 0 fun p ↦ p.1 + 2
  obtain ⟨ν, -, h⟩ := exists_seq_tendsto_windows M hM hc hrot hμ x w
  refine ⟨ν, ?_⟩
  have hu : ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℤ × (Fin d → ℤ), _ :=
    ae_all_iff.2 fun p ↦ ae_window_units M hM hc hrot (latticePt p.1 p.2) (p.1 + 2)
  filter_upwards [h, hu] with ω h hu
  refine ⟨fun χ hχ ↦ ?_, fun l z ↦ ⟨h (some (l, z)), hu (l, z)⟩⟩
  have h0 := h none χ hχ
  simpa only [x, w, Option.elim_none, freshEnv_zero, viscosity_zero] using h0

/-- **Step 6 for the local dimensions.** For `γ ≤ γ_tr`, with `γ_tr` depending only on `d` and `c_*`: if with
probability at least `1/4` the local dimensions of `τ` are in `S` at almost every point of `A_*`, then
almost surely they are in `S` at `τ`-almost every point. -/
theorem exists_ae_localDims_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γtr : ℝ, 0 < γtr ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtr → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ S : Set (EReal × EReal), MeasurableSet S →
      1 / 4 ≤ M.P.toMeasure {ω | ∀ᵐ x ∂(traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)),
        localDims (traceMeasure (μ ω) (hμ ω)) x ∈ S} →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂traceMeasure (μ ω) (hμ ω), localDims (traceMeasure (μ ω) (hμ ω)) x ∈ S := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨g, hg⟩ := exists_geometry_count d
  obtain ⟨B, hB, H⟩ := exists_localDims_le d hd cstar hcstar g
  obtain ⟨b₀, t, Hc⟩ := exists_hasCopy_count d hd hcstar.1 hB
  obtain ⟨b, ε₂, hb, hε₂, H⟩ := H b₀
  obtain ⟨γ₁, hγ₁, H₁⟩ := H t
  obtain ⟨γ₂, C, hγ₂, H₂⟩ := Hc b g ε₂ hb hε₂
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_lt_lowerLocalDim d hd cstar hcstar
    (θ := 1 / (2 * (200 * (b + g + 3) : ℕ) * Real.log 3))
    (by have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity)
  obtain ⟨γ₄, hγ₄, H₄⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄),
    fun γ hγ hle M hM hrot μ hμE hμ S hS hprob ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨ν, hν⟩ := exists_seq_cells M hM hcstar.1 hrot hμE
  obtain rfl : M.gamma = γ := hM.1
  let τ (ω : ℤ → ShellField d) : Measure (Vec d) := traceMeasure (μ ω) (hμ ω)
  have hτ (ω : ℤ → ShellField d) : IsFiniteMeasure (τ ω) := inferInstance
  -- the event of the copies
  let F : Set (ℤ → ShellField d) := {ω | τ ω (dimSet Sᶜ (μ ω) (hμ ω)) = 0}
  have hF : MeasurableSet F := measurableSet_dims_central hμ hμE.2.1 hS
  have hFp : 1 / 4 ≤ M.P.toMeasure F := by
    refine hprob.trans (measure_mono fun ω hω ↦ ?_)
    have h1 := (ae_restrict_iff' (measurableSet_cube (0 : Vec d) (-2))).1 hω
    refine measure_eq_zero_iff_ae_notMem.2 (h1.mono fun x hx h ↦ h.2 (hx h.1))
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hν)
  let 𝒜 (x : Vec d) (l : ℤ) : Set (ℤ → ShellField d) := freshEnv M.gamma x (l + 2) ⁻¹' F ∩ Zᶜ
  have h𝒜 (x : Vec d) (l : ℤ) : MeasurableSet (𝒜 x l) := (measurable_freshEnv _ _ _ hF).inter hZm.compl
  have h𝒜p (x : Vec d) (l : ℤ) : 1 / 4 ≤ M.P.toMeasure (𝒜 x l) := by
    rw [measure_inter_conull (by rwa [compl_compl]),
      (measurePreserving_freshEnv M hM hcstar.1 hrot x (l + 2)).measure_preimage hF.nullMeasurableSet]
    exact hFp
  -- the good cells at almost every point
  have hcells := ae_frequently_of_count (P := M.P.toMeasure) hτ (le_max_right C 0)
    (H₃ M.gamma hγ hle3 M hM hrot μ hμE hμ) (hg b)
    (G := fun j z ω ↦ HasCopy M ν (𝒜 (latticePt (blockScale b g j) z) (blockScale b g j)) b ε₂ t B
      (latticePt (blockScale b g j) z) (blockScale b g j) ω)
    (fun x k ↦ (H₂ M.gamma M hM hrot hle2 ν 𝒜 h𝒜 h𝒜p x k).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
  filter_upwards [hcells, hν, H₄ M.gamma hγ hle4 M hM hrot μ hμE] with ω hω hconv ⟨_, hfaces⟩
  have hface : ∀ (n : ℤ) (z : Fin d → ℤ), τ ω (frontier (cube (latticePt n z) n)) = 0 := (hfaces none).2.1
  have h00 : (latticePt 0 (0 : Fin d → ℤ) : Vec d) = 0 := TwoLevel.latticePt_zero _
  have hD : τ ω (cube 0 0)ᶜ = 0 := by
    have h1 : τ ω (closure (cube 0 0))ᶜ = 0 := (hfaces none).1
    have h2 := hface 0 0
    rw [h00] at h2
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 h2)
    by_cases h : x ∈ closure (cube (0 : Vec d) 0)
    · exact Or.inr ⟨h, fun h' ↦ hx (interior_subset h')⟩
    · exact Or.inl h
  have hE : MeasurableSet (localDims (τ ω) ⁻¹' S) := measurable_localDims (τ ω) hS
  have hdiff : τ ω (cube 0 0 \ localDims (τ ω) ⁻¹' S) = 0 := by
    refine measure_diff_eq_zero_of_frequently hface (cube_isDomain 0 0).1 hE
      (c := 1 / 2) (by simp) (n := blockScale b g)
      (antitone_nat_of_succ_le fun j ↦ ?_) ?_ ?_
    · simp only [blockScale_eq]; push_cast; lia
    · refine tendsto_atBot.2 fun m ↦ ?_
      filter_upwards [eventually_ge_atTop m.natAbs] with j hj
      rw [blockScale_eq]
      have : (j : ℤ) ≤ (j * (b + g + 3) + (b + g + 2) : ℕ) := by push_cast; nlinarith
      omega
    · filter_upwards [ae_restrict_of_ae hω, ae_restrict_of_ae (ae_measure_cube_ne_zero hface),
        ae_restrict_mem (measurableSet_cube 0 0)] with x hx hxpos hxD
      refine hx.mono fun j ⟨⟨hZj, η, ⟨hηF, hηZ⟩, hfreq⟩, hinner, hlight⟩ ↦ ?_
      set l := blockScale b g j with hl
      set c : Vec d := latticePt l (cellOf l x)
      have hUs : l + 2 + b + g = blockTop b g j := by rw [hl, blockScale]; push_cast; ring
      have hU : cube (latticePt (blockTop b g j) (cellOf (blockTop b g j) x)) (blockTop b g j) ⊆
          cube (0 : Vec d) 0 := by
        have h1 := cube_cellOf_subset (n := 0) (show blockTop b g j ≤ 0 by rw [blockTop_eq]; omega) x
        rwa [cellOf_eq_of_mem (n := 0) (z := 0) (by rwa [h00]), h00] at h1
      have hηc := not_not.1 fun h ↦ hηZ (hZ h)
      have hdens := density_of_not_isLight hface (A := 2 ^ 32) (by positivity)
        (by rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; exact hlight)
      have hpos : 0 < (τ ω).real (cube c l) := ENNReal.toReal_pos (hxpos l) (measure_ne_top _ _)
      have hgood := H₁ M.gamma M hM hle1 (hμ ω) (hμ (freshEnv M.gamma c (l + 2) η)) (hμE.1 ω)
        (hμE.1 (freshEnv M.gamma c (l + 2) η)) (l := l)
        (by rw [hl, blockScale_eq]; push_cast; nlinarith) (x := c)
        (z := latticePt (blockTop b g j) (cellOf (blockTop b g j) x)) (by rw [hUs]; exact hinner)
        (by rw [hUs]; exact hU) hconv.1 (hηc.2 l (cellOf l x)).1 (hηc.2 l (cellOf l x)).2
        (hface l _) (by rw [hUs]; exact hface _ _) hpos (by rw [hUs]; exact hdens) hZj hfreq hS hηF
      exact half_mass_le hE hgood
  have hall : τ ω (localDims (τ ω) ⁻¹' S)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ by
      by_cases h : x ∈ cube (0 : Vec d) 0
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h) (measure_union_null hD hdiff)
  exact ae_iff.2 hall

end ScalarMultifractal.One.Doubling
