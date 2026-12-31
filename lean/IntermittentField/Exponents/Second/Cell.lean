module

public import IntermittentField.Exponents.Second.Det
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Inviscid.PreA.Parameters
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Ratio
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Second order, Step 2: one cell at positive viscosity (08:246-257)

Per cell `Q = c + □_{-N}` of `A_*` and a unit `ξ`: with `b = |𝔹_Q ξ|`, `y = ξ·𝕐_Q ξ` and `m = M(U_Q; u^ν_0[ξ])`,
`U_Q = c + □_{2-N}`, on the event `Z, Z' ≤ K` one has `b² ≤ 4·3^{γN} K² y` and `y ≤ C 3^{-γ(N-2)} K⁴ m²`;
off it `b ≤ C_d 3^N` and `y ≤ 3^{dN} R²` (`R = ivpre_R`). Raising to the power `q` and integrating gives
`extwo_cell_B` and `extwo_cell_Y`, with the bad event's probability bounded by `η²`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Splitting an integral along a bad event `S`: `f ≤ A g` off `S` and `f ≤ h` on `S`. -/
theorem extwo_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g h : Ω → ℝ≥0∞} {A : ℝ≥0∞}
    (hA : A ≠ ⊤) (S : Set Ω) (hh : Measurable h) (hf : ∀ ω, ω ∉ S → f ω ≤ A * g ω)
    (hfS : ∀ ω ∈ S, f ω ≤ h ω) :
    ∫⁻ ω, f ω ∂μ ≤ A * ∫⁻ ω, g ω ∂μ + ∫⁻ ω in toMeasurable μ S, h ω ∂μ := by
  have hB := measurableSet_toMeasurable μ S
  calc ∫⁻ ω, f ω ∂μ ≤ ∫⁻ ω, (A * g ω + (toMeasurable μ S).indicator h ω) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ S
        · exact (hfS ω hω).trans (by
            rw [Set.indicator_of_mem (subset_toMeasurable μ S hω)]; exact le_add_self)
        · exact (hf ω hω).trans le_self_add
    _ = A * ∫⁻ ω, g ω ∂μ + ∫⁻ ω in toMeasurable μ S, h ω ∂μ := by
        rw [lintegral_add_right _ (hh.indicator hB), lintegral_const_mul' _ _ hA, lintegral_indicator hB]

omit [NeZero d] in
/-- Cauchy-Schwarz on a bad event: `∫_S R ≤ (∫ R²)^{1/2} μ(S)^{1/2}`. -/
theorem extwo_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {R : Ω → ℝ≥0∞} (hR : Measurable R)
    (S : Set Ω) :
    ∫⁻ ω in toMeasurable μ S, R ω ∂μ ≤ (∫⁻ ω, R ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ S ^ (1 / 2 : ℝ) := by
  have hB := measurableSet_toMeasurable μ S
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    hR.aemeasurable ((measurable_one.indicator hB : Measurable ((toMeasurable μ S).indicator
      (1 : Ω → ℝ≥0∞))).aemeasurable)
  have e1 : ∫⁻ ω, (R * (toMeasurable μ S).indicator (1 : Ω → ℝ≥0∞)) ω ∂μ =
      ∫⁻ ω in toMeasurable μ S, R ω ∂μ := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ toMeasurable μ S <;> simp [hω]
  have e2 : ∫⁻ ω, (toMeasurable μ S).indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂μ = μ S := by
    have : ∀ ω, (toMeasurable μ S).indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) =
        (toMeasurable μ S).indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
      by_cases hω : ω ∈ toMeasurable μ S <;> simp [hω]
    simp_rw [this]
    rw [lintegral_indicator hB]
    simp
  rw [e1, e2] at h
  simpa using h

/-- The tail of the variable `Z` of (e.ex.Z) on one cube `c + □_l`, `l ≤ 0` (Lemma 8.2(a) with `θ = 1`). -/
theorem extwo_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (c : Vec d) (l : ℤ), l ≤ 0 → ∀ t : ℝ, 1 ≤ t →
      M.P.toMeasure {ω | C * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ c) l ω} ≤
        ENNReal.ofReal (C * Real.exp (-t)) := by
  have hsq : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (NeZero.one_le : 1 ≤ d))
  obtain ⟨γ₀, hγ₀, H⟩ := exproj_tail_unif d hd hc hsq 0
  obtain ⟨C, hC, H⟩ := H 1 le_rfl
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hrot hγ c l hl t ht ↦ ?_⟩
  have hcube := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) c l
  rw [compare_rotCube_one] at hcube
  have := H γ M hM hrot hγ (i := l) (m := 0) hl (U := cube c l) hcube.1 hcube.2.2
    (fun y hy z hz ↦ vecNorm_sub_le_of_mem_cube c l hy hz) (fun _ ↦ c) (fun _ ↦ (compare_rotCube_one c l).le) t ht
  rw [one_mul] at this
  exact this

/-- The variable `Z` of (e.ex.Z) is at least `1`. -/
theorem extwo_one_le_exjZ (M : ABKModel d) (ω : ℤ → ShellField d) (c : Vec d) (l : ℤ) :
    1 ≤ exjZ M (N := 0) (fun _ ↦ c) l ω :=
  le_trans (le_add_of_nonneg_right (homogErrorS_nonneg (d := d) (s := 1 / 32) (R := 1) (x := c)
    (l := l) (a := fun p ↦ coeffField M.nu 0 ω p - exjH ω c l) (σ := sigmaBar M l)
    (by norm_num) ..)) (exjZ_ge M (N := 0) (fun _ ↦ c) l ω 0)

omit [NeZero d] in
/-- The cells `Q ∈ 𝒞_{-N}(A_*)` lie in `D`. -/
theorem extwo_cell_sub {N : ℤ} (hN : 2 ≤ N) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d (-N) (0 - 2)) :
    cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := by
  have := (gndesc_cell_subset (x := 0) (n := -N) (s := 0) (by omega) hy).2
  rwa [TwoLevel.latticePt_zero] at this

private theorem extwo_rpow_step {x y A Z K q : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A)
    (hZ : Z ≤ K) (hZ1 : 1 ≤ Z) {n : ℕ} (h : x ≤ A * Z ^ n * y) :
    x ^ q ≤ (A * K ^ n) ^ q * y ^ q := by
  have hK : Z ^ n ≤ K ^ n := pow_le_pow_left₀ (by linarith) hZ n
  have h2 : x ≤ A * K ^ n * y := h.trans (by gcongr)
  rw [← Real.mul_rpow (mul_nonneg hA (pow_nonneg (by linarith) n)) hy]
  exact Real.rpow_le_rpow hx h2 hq

/-- `(e.ex.cell)`, first bound, for the `q`-th moment of one cell (08:249, 08:255): off the bad event,
`|𝔹_Q ξ|² ≤ 4·3^{γN} Z² ξ·𝕐_Q ξ`; on it, `|𝔹_Q ξ| ≤ C_d 3^N`. -/
theorem extwo_cell_B (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ Cf : ℝ, 0 < γ₀ ∧ 0 < Cf ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ),
      y - 0 ∈ cellIndex d (-N) (0 - 2) → ∀ (K : ℝ) (η : ℝ≥0∞),
      M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N) ω} ≤ η → ∀ q : ℝ, 0 ≤ q →
      ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
          (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ (2 * q)) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * K ^ 2) ^ q) *
          ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul
            (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure +
        ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q)) * η := by
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hc
  obtain ⟨Cf, hCf, HF⟩ := exconv_face_le d
  refine ⟨γ₁, Cf, hγ₁, hCf, fun γ hγ hle M hM hrot ξ hξ N hN y hy K η hη q hq ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  set c := latticePt (-N) y with hcdef
  have hQD : cube c (-N) ⊆ cube 0 0 := extwo_cell_sub hN hy
  set S : Set (ℤ → ShellField d) := {ω | K < exjZ M (N := 0) (fun _ ↦ c) (-N) ω} with hS
  have hq0 : 0 ≤ q := hq
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hrat := (HR γ hγ hle M hM hrot 0 (-N) (by omega)).1
  have hγN : (3 : ℝ) ^ (γ * (((0 : ℤ) : ℝ) - ((-N : ℤ) : ℝ))) = (3 : ℝ) ^ (γ * N) := by
    congr 2; push_cast; ring
  rw [hγN] at hrat
  refine (extwo_split μ (A := ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * K ^ 2) ^ q))
    (g := fun ω ↦ ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ) ^ q))
    ENNReal.ofReal_ne_top S (h := fun _ ↦ ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q)))
    measurable_const ?_ ?_).trans ?_
  · intro ω hω
    have hZ : exjZ M (N := 0) (fun _ ↦ c) (-N) ω ≤ K := not_lt.1 hω
    have hmean := extwo_mean_det M ω ξ hQD (exjZ_ge M (N := 0) (fun _ ↦ c) (-N) ω 0)
    have hy0 := equi_energy_nonneg M 0 (-N) c ξ hQD ω
    have hb0 : 0 ≤ vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c (-N)) ω) ξ) := vecNormSq_nonneg _
    have hZ1 := extwo_one_le_exjZ M ω c (-N)
    have hb : vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c (-N)) ω) ξ) ≤
        4 * (3 : ℝ) ^ (γ * N) * exjZ M (N := 0) (fun _ ↦ c) (-N) ω ^ 2 *
          vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ) := by
      have h1 : sigmaBar M (-N) * vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c (-N)) ω) ξ) ≤
          sigmaBar M (-N) * (4 * (3 : ℝ) ^ (γ * N) * exjZ M (N := 0) (fun _ ↦ c) (-N) ω ^ 2 *
            vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ)) := by
        refine hmean.trans ?_
        have := mul_le_mul_of_nonneg_left hrat (by positivity :
          0 ≤ 2 * exjZ M (N := 0) (fun _ ↦ c) (-N) ω ^ 2 * vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ))
        nlinarith [this, hy0, hσ (-N)]
      exact le_of_mul_le_mul_left h1 (hσ (-N))
    have := extwo_rpow_step hq0 hb0 hy0 (by positivity : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ (γ * N)) hZ hZ1 hb
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (by positivity) (by positivity)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul (vecNorm_nonneg _), Real.rpow_two, vecNorm_sq_eq_vecNormSq]
    exact this
  · intro ω _
    have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
    have hcell : y - 0 ∈ cellIndex d (-N) (0 - 2) := hy
    have hmat : cubeMatrix M.nu_pos 0 (latticePt (-N) 0) (cube (latticePt (-N) y) (-N)) ω =
        cellMatrix M.nu_pos (by omega : -N + 2 ≤ 0) hcell ω := cubeMatrix_eq_cellMatrix M.nu_pos _ hcell ω
    rw [hz0] at hmat
    have hb := (HF M.nu_pos (n := -N) (m := 0) (by omega) hcell ω).1 ξ
    rw [← hmat, hξ, mul_one, sub_neg_eq_add, zero_add] at hb
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow (vecNorm_nonneg _) hb (by linarith) |>.trans_eq (by
      rw [mul_comm 2 q])
  · gcongr
    rw [setLIntegral_const, measure_toMeasurable]
    exact mul_le_mul_right hη _

/-- The energy of a cell is at most `|Q|⁻¹ R²`, `R = ivpre_R` the affine energy factor (Lemma 7.1(i)). -/
theorem extwo_energy_le (M : ABKModel d) (ω : ℤ → ShellField d) {ξ : Vec d} (hξ : vecNorm ξ = 1)
    {c : Vec d} {l : ℤ} (hQ : cube c l ⊆ cube 0 0) :
    vecDot ξ (matVecMul (energyTensor M 0 (cube c l) ω) ξ) ≤
      (((3 : ℝ) ^ l) ^ d)⁻¹ * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2 := by
  obtain ⟨hI, hE⟩ := ivpre_energy M ⟨M.nu, M.nu_pos⟩ ω ξ
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hV : (volume (cube c l)).toReal = ((3 : ℝ) ^ l) ^ d := TwoLevel.chain_volume_cube c l
  have hVp : 0 < ((3 : ℝ) ^ l) ^ d := by positivity
  have hnn : ∀ x, 0 ≤ vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x) := fun _ ↦ vecNormSq_nonneg _
  rw [vecDot_energyTensor M 0 c l hQ ω ξ, volumeAverage, hV, integral_const_mul]
  have h1 : ∫ x in cube c l, vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x) ≤
      ∫ x in cube 0 0, vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x) :=
    setIntegral_mono_set hI (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hQ)
  have h2 : M.nu * ∫ x in cube 0 0, vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 x) ≤
      sigmaBar M 0 * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2 := by
    have hξ1 : vecNormSq ξ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow]
    have := hE
    rw [hξ1, mul_one] at this
    exact this
  have h3 := mul_le_mul_of_nonneg_left h1 M.nu_pos.le
  calc (sigmaBar M 0)⁻¹ * ((((3 : ℝ) ^ l) ^ d)⁻¹ * (M.nu * ∫ x in cube c l, vecNormSq _))
      ≤ (sigmaBar M 0)⁻¹ * ((((3 : ℝ) ^ l) ^ d)⁻¹ * (sigmaBar M 0 * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity))
          (inv_nonneg.2 hσ.le)
    _ = _ := by field_simp

/-- `(e.ex.cell)`, second bound, for the `q`-th moment of one cube `c_y + □_{-N}` with `U_Q ⊆ □_0` (08:250, 08:256): off the bad event,
`ξ·𝕐_Q ξ ≤ 4 C 3^{-γ(N-2)} Z'⁴ M(U_Q; u)²`; on it, `ξ·𝕐_Q ξ ≤ 3^{dN} R²`, and the bad event contributes by
Cauchy-Schwarz with the moments of `R`. -/
theorem extwo_cell_Y_sub (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ),
      cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 →
      M.nu ≤ profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) → ∀ (K : ℝ) (η B : ℝ≥0∞) (q : ℝ), 0 ≤ q →
      M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N + 2) ω} ≤ η ^ 2 →
      ∫⁻ ω, ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (4 * q) ∂M.P.toMeasure ≤ B →
      ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul
          (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) ^ q) *
          ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ (2 * q))
            ∂M.P.toMeasure +
        ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B ^ (1 / 2 : ℝ) * η := by
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hc
  obtain ⟨C₂, hC₂, HC⟩ := extwo_cacc_det d
  refine ⟨γ₁, C₂, hγ₁, hC₂, fun γ hγ hle M hM hrot ξ hξ N hN y hU hν K η B q hq hη hB ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  set c := latticePt (-N) y with hcdef
  have hQD : cube c (-N) ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset _ (by omega)).trans hU
  set S : Set (ℤ → ShellField d) := {ω | K < exjZ M (N := 0) (fun _ ↦ c) (-N + 2) ω} with hS
  have hq0 : 0 ≤ q := hq
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hrat := (HR γ hγ hle M hM hrot 0 (-N + 2) (by omega)).2 hν
  have hγN : (3 : ℝ) ^ (-(γ * (((0 : ℤ) : ℝ) - ((-N + 2 : ℤ) : ℝ)))) = (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) := by
    congr 2; push_cast; ring
  rw [hγN] at hrat
  have hRm : Measurable (ivpre_R M ⟨M.nu, M.nu_pos⟩) := ivpre_measurable_R M _
  refine (extwo_split μ (A := ENNReal.ofReal ((4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) ^ q))
    (g := fun ω ↦ ENNReal.ofReal (cubeOscillation (cube c (-N + 2)) (-N + 2)
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ (2 * q)))
    ENNReal.ofReal_ne_top S
    (h := fun ω ↦ ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) *
      ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (2 * q))
    (measurable_const.mul (hRm.ennreal_ofReal.pow_const _)) ?_ ?_).trans ?_
  · intro ω hω
    have hZ : exjZ M (N := 0) (fun _ ↦ c) (-N + 2) ω ≤ K := not_lt.1 hω
    have hcacc := HC M ω ξ hU (exjZ_ge M (N := 0) (fun _ ↦ c) (-N + 2) ω 0)
    have hy0 := equi_energy_nonneg M 0 (-N) c ξ hQD ω
    have hZ1 := extwo_one_le_exjZ M ω c (-N + 2)
    set m := cubeOscillation (cube c (-N + 2)) (-N + 2)
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) with hm
    have hm0 : 0 ≤ m := mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
    have hy1 : vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ) ≤
        4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * exjZ M (N := 0) (fun _ ↦ c) (-N + 2) ω ^ 4 * m ^ 2 := by
      have h1 : sigmaBar M 0 * vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ) ≤
          sigmaBar M 0 * (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) *
            exjZ M (N := 0) (fun _ ↦ c) (-N + 2) ω ^ 4 * m ^ 2) := by
        refine hcacc.trans ?_
        have := mul_le_mul_of_nonneg_left hrat (by positivity :
          0 ≤ C₂ * exjZ M (N := 0) (fun _ ↦ c) (-N + 2) ω ^ 4 * m ^ 2)
        nlinarith [this, hσ 0]
      exact le_of_mul_le_mul_left h1 (hσ 0)
    have := extwo_rpow_step hq0 hy0 (sq_nonneg m) (by positivity : (0 : ℝ) ≤ 4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))))
      hZ hZ1 (n := 4) (by simpa [mul_assoc] using hy1)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul hm0, Real.rpow_two]
    simpa [mul_assoc] using this
  · intro ω _
    have hb := extwo_energy_le M ω hξ hQD
    have hR1 := ivpre_one_le_R M ⟨M.nu, M.nu_pos⟩ ω
    rw [ENNReal.ofReal_rpow_of_nonneg (x := ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) (by linarith)
      (by linarith : 0 ≤ 2 * q), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul (by linarith), Real.rpow_two, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (equi_energy_nonneg M 0 (-N) c ξ hQD ω) hb (by linarith)
  · gcongr
    have hRe : Measurable fun ω ↦ ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (2 * q) :=
      hRm.ennreal_ofReal.pow_const _
    rw [lintegral_const_mul _ hRe, mul_assoc]
    gcongr
    refine (extwo_holder μ hRe S).trans ?_
    gcongr
    · have h1 : ∫⁻ ω, (ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (2 * q)) ^ (2 : ℝ) ∂μ ≤ B := by
        refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) hB
        rw [← ENNReal.rpow_mul]
        ring_nf
      exact h1
    · calc μ S ^ (1 / 2 : ℝ) ≤ (η ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hη (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = η := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num

/-- `(e.ex.cell)`, second bound, for the `q`-th moment of one cell (08:250, 08:256): off the bad event,
`ξ·𝕐_Q ξ ≤ 4 C 3^{-γ(N-2)} Z'⁴ M(U_Q; u)²`; on it, `ξ·𝕐_Q ξ ≤ 3^{dN} R²`, and the bad event contributes by
Cauchy-Schwarz with the moments of `R`. -/
theorem extwo_cell_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C₂ : ℝ, 0 < γ₀ ∧ 0 < C₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ),
      y - 0 ∈ cellIndex d (-N) (0 - 2) → cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 →
      M.nu ≤ profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) → ∀ (K : ℝ) (η B : ℝ≥0∞) (q : ℝ), 0 ≤ q →
      M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N + 2) ω} ≤ η ^ 2 →
      ∫⁻ ω, ENNReal.ofReal (ivpre_R M ⟨M.nu, M.nu_pos⟩ ω) ^ (4 * q) ∂M.P.toMeasure ≤ B →
      ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul
          (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) ^ q) *
          ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ (2 * q))
            ∂M.P.toMeasure +
        ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B ^ (1 / 2 : ℝ) * η := by
  obtain ⟨γ₁, C₂, h1, hC₂, H⟩ := extwo_cell_Y_sub d hd cstar hc
  exact ⟨γ₁, C₂, h1, hC₂, fun γ hγ hle M hM hrot ξ hξ N hN y hy hU hν K η B q hq hη hB ↦
    H γ hγ hle M hM hrot ξ hξ N hN y hU hν K η B q hq hη hB⟩

end IntermittentField
