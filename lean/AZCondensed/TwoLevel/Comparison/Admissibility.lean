module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.sigmaLE
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.TwoLevel.Comparison.Range
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Admissibility of the fresh comparisons on the two levels. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem nested_interior {z : Vec d} {m L : ℤ}
    (hz : z ∈ cube 0 (m - 2)) (hL : L ≤ m) :
    cube z (L - 2) ⊆ cube (0 : Vec d) m ∧
      ∀ x ∈ cube z (L - 2), ∀ a ∈ frontier (cube (0 : Vec d) m),
        (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  have hscale : (3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hscale' : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hbound (x : Vec d) (hx : x ∈ cube z (L - 2)) (i : Fin d) :
      |x i| < (3 : ℝ) ^ m / 9 := by
    have hi := Prelim.mem_cube_iff_coord.1 hx i
    have hj := Prelim.mem_cube_iff_coord.1 hz i
    simp only [Pi.zero_apply, sub_zero, hscale'] at hj
    rw [hscale'] at hscale
    calc
      |x i| = |(x i - z i) + z i| := by rw [sub_add_cancel]
      _ ≤ |x i - z i| + |z i| := abs_add_le _ _
      _ < _ := by linarith only [hi, hj, hscale]
  have hpos : 0 < (3 : ℝ) ^ m := by positivity
  constructor
  · intro x hx
    rw [Prelim.mem_cube_iff_coord]
    intro i
    simp only [Pi.zero_apply, sub_zero]
    linarith only [hbound x hx i, hpos]
  · intro x hx a ha
    have hnot : a ∉ cube (0 : Vec d) m := by
      intro h
      have hh : a ∈ cube (0 : Vec d) m ∩ frontier (cube (0 : Vec d) m) := ⟨h, ha⟩
      have ho : IsOpen (cube (0 : Vec d) m) := (Model.cube_isDomain 0 m).1
      rw [ho.inter_frontier_eq] at hh
      exact hh
    rw [Prelim.mem_cube_iff_coord] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    simp only [Pi.zero_apply, sub_zero] at hi
    have htri := abs_add_le (a i - x i) (x i)
    rw [sub_add_cancel] at htri
    have hc : |a i - x i| ≤ vecNorm (x - a) := by
      rw [abs_sub_comm]
      have h : |(x - a) i| ≤ ‖x - a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x - a) i
      exact h.trans (norm_le_vecNorm _)
    linarith only [hi, htri, hc, hbound x hx i, hpos]

private theorem lattice_inner_center (m L : ℤ) (hL : L ≤ m) (k : Fin d → ℤ)
    (hk : k ∈ cellIndex d (L - 2) (m - 2)) (z' : Vec d) :
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (k i : ℝ)
    z' - z ∈ cube 0 (L - 2) → z' ∈ cube 0 (m - 2) := by
  intro z hz'
  have hz : z ∈ cube 0 (m - 2) := by
    simpa only [cube, zero_vadd, cellIndex, Set.mem_ofPred_eq] using hk
  rw [Prelim.mem_cube_iff_coord] at hz hz' ⊢
  simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at hz hz' ⊢
  have hs : 0 < (3 : ℝ) ^ (L - 2) := by positivity
  let N := (m - L).toNat
  have hN : (N : ℤ) = m - L := Int.toNat_of_nonneg (by omega)
  have he : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ (L - 2) * ((3 : ℕ) ^ N : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), hN]
    congr 1; omega
  intro i
  have hi := hz i
  change |(3 : ℝ) ^ (L - 2) * (k i : ℝ)| < _ at hi
  rw [he, abs_mul, abs_of_pos hs] at hi
  have hki : |(k i : ℝ)| < (3 : ℝ) ^ N / 2 := by
    push_cast at hi
    nlinarith only [hi, hs, mul_pos hs (show 0 < (3 : ℝ) ^ N / 2 - |(k i : ℝ)| by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 h)
      nlinarith only [hi, this])]
  have hki' : (2 * |k i| : ℤ) < ((3 : ℕ) ^ N : ℕ) := by
    exact_mod_cast (show 2 * |(k i : ℝ)| < ((3 : ℕ) ^ N : ℝ) from by push_cast; linarith only [hki])
  have hki'' : (2 * |k i| + 1 : ℤ) ≤ ((3 : ℕ) ^ N : ℕ) := by omega
  have hr : 2 * |(k i : ℝ)| + 1 ≤ ((3 : ℕ) ^ N : ℝ) := by exact_mod_cast hki''
  have hzi : |z i| = (3 : ℝ) ^ (L - 2) * |(k i : ℝ)| := by
    change |(3 : ℝ) ^ (L - 2) * (k i : ℝ)| = _
    rw [abs_mul, abs_of_pos hs]
  calc
    |z' i| = |(z' i - z i) + z i| := by rw [sub_add_cancel]
    _ ≤ |z' i - z i| + |z i| := abs_add_le _ _
    _ < (1 / 2) * (3 : ℝ) ^ (m - 2) := by
      rw [he, hzi]
      have hmul := mul_le_mul_of_nonneg_left hr hs.le
      push_cast at hmul ⊢
      nlinarith only [hz' i, hmul]

/-- Proposition 7.3 (admissibility). The parent fresh slope deviates from its unit loading by at
most the stated 128p moment. Together with the zero deviation of the constant parent loading, the
two scale and centre conditions permit both local fresh comparisons. -/
theorem twoLevel_admissibility_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    AEStronglyMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ vecNorm (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ - ξ))
      (ENNReal.ofReal (128 * p)) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (p * γ * blockLength γ)) ∧
    eLpNorm (fun _ : ℤ → ShellField d ↦ vecNorm (ξ - ξ)) (ENNReal.ofReal (128 * p)) M.P.toMeasure = 0 ∧
    1 ≤ m - c ∧ 1 ≤ L₁ - c ∧ L₁ - c ≤ 3 * (J : ℤ) * blockLength γ ∧
    3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) ∧
    z ∈ cube 0 (m - 2) ∧ z' ∈ cube 0 (m - 2) ∧ z' ∈ cube z (L₁ - 2) ∧
    cube z L₁ ⊆ cube 0 m ∧
    ∀ i : ℤ, c ≤ i → i ≤ L₁ - 3 → cube z' i ⊆ cube z L₁ := by
  obtain ⟨C, C', δ, _, hC', hδ, hδmax, hmom⟩ := fresh_moments
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) (le_max_left ..)
  have hCJ : 3 * (J : ℝ) ≤ C₀ := le_max_right ..
  obtain ⟨δ', hδ', hsmall⟩ := exists_twoLevel_scale_bounds J (by omega)
  refine ⟨C₀, le_rfl, 1 + C' * Real.sqrt (128 * (3 * (J : ℝ))) * 3,
    min δ (min δ' C₀⁻¹), le_add_of_nonneg_right (by positivity),
    lt_min hδ (lt_min hδ' (inv_pos.mpr hC₀)), (min_le_right ..).trans (min_le_right ..), ?_⟩
  intro γ hγ hγmax p hp hrange M hM hrot n m L₁ c _ hgap hgap' hgapmax k hk k' hk' z z' ξ hξ
  have hγquarter : γ ≤ 1 / 4 := hγmax.trans ((min_le_left ..).trans hδmax)
  have hC₀1 : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left ..)
  obtain ⟨hh1, hscaled, _, _⟩ := hsmall γ hγ (le_min
    (hγmax.trans ((min_le_right ..).trans (min_le_left ..))) hγquarter) p hp
    (hrange.trans (inv_le_one_of_one_le₀ hC₀1))
  have hh : 0 < blockLength γ := by omega
  have hhreal : 0 < (blockLength γ : ℝ) := by exact_mod_cast hh
  have hJpos : (1 : ℤ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hgap1 := mul_le_mul_of_nonneg_right hJpos hh.le
  have hLc : c < L₁ := by omega
  have hmL : L₁ < m := by omega
  let g := (m - L₁).toNat
  have hgcast : (g : ℤ) = m - L₁ := Int.toNat_of_nonneg (by omega)
  have hgmax : (g : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by
    exact_mod_cast (show (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ by omega)
  have hγg : γ * g ≤ 1 := by
    have h1 : γ * g ≤ C₀ * (γ * blockLength γ) := by
      calc
        _ ≤ γ * (3 * (J : ℝ) * blockLength γ) := mul_le_mul_of_nonneg_left hgmax hγ.le
        _ = (3 * (J : ℝ)) * (γ * blockLength γ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCJ (by positivity)
    have h2 : p ^ 2 * (γ * g) ≤ 1 := by
      calc
        _ ≤ p ^ 2 * (C₀ * (γ * blockLength γ)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = C₀ * (p ^ 2 * γ * blockLength γ) := by ring
        _ ≤ C₀ * C₀⁻¹ := mul_le_mul_of_nonneg_left hrange hC₀.le
        _ = 1 := mul_inv_cancel₀ hC₀.ne'
    exact (le_mul_of_one_le_left (by positivity) (by nlinarith only [hp])).trans h2
  have hz : z ∈ cube 0 (m - 2) := by simpa only [cube, zero_vadd, cellIndex, Set.mem_ofPred_eq] using hk
  have hz' : z' - z ∈ cube 0 (L₁ - 2) := by
    change z + (3 : ℝ) ^ (c - 2) • (fun i ↦ (k' i : ℝ)) - z ∈ _
    rw [add_sub_cancel_left]
    simpa only [cube, zero_vadd, cellIndex, Set.mem_ofPred_eq] using hk'
  have hi := nested_interior hz hmL.le
  have hvol : 0 < volume (cube z (L₁ - 2)) := by
    have h := Prelim.volume_cube_toReal z (L₁ - 2)
    exact (ENNReal.toReal_pos_iff.1 (h.symm ▸ (by positivity : 0 < ((3 : ℝ) ^ (L₁ - 2)) ^ d))).1
  obtain ⟨hT, hbound, hB⟩ := hmom γ hγ (hγmax.trans (min_le_left ..)) M hM hrot 0 m g
    (cube z (L₁ - 2)) (Model.cube_isDomain z (L₁ - 2)).1.measurableSet.nullMeasurableSet hi.1 hvol hi.2
    (128 * p) (by linarith)
  let T := fun ω ↦ volumeAverageMat (cube z (L₁ - 2)) (freshTensor M 0 m g ω)
  have hcont : Continuous fun A : Mat d ↦ matVecMul (1 + A) ξ := by
    refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
    change Continuous (fun A : Mat d ↦ ((1 : Mat d) i j + A i j) * ξ j)
    have h : Continuous (fun A : Mat d ↦ A i j) := by
      change Continuous (fun A : Fin d → Fin d → ℝ ↦ A i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact (continuous_const.add h).mul continuous_const
  have hmeas : AEStronglyMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ) M.P.toMeasure :=
    hcont.comp_aestronglyMeasurable hT
  refine ⟨hmeas, ?_, ?_, by omega, by omega, by omega, hscaled, hz,
    lattice_inner_center m L₁ hmL.le k hk z' hz', ?_, ?_, ?_⟩
  · have hs : AEStronglyMeasurable (fun ω ↦ vecNorm (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ - ξ))
        M.P.toMeasure := continuous_vecNorm.comp_aestronglyMeasurable (hmeas.sub aestronglyMeasurable_const)
    have hm : eLpNorm (fun ω ↦ vecNorm (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ - ξ))
        (ENNReal.ofReal (128 * p)) M.P.toMeasure ≤
        eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal (128 * p)) M.P.toMeasure := by
      apply eLpNorm_mono_real hs
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _)]
      have he : matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ - ξ = matVecMul (T ω) ξ := by
        change (1 + T ω).mulVec ξ - ξ = _
        rw [Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
        rfl
      rw [he]
      simpa only [hξ, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (T ω) ξ
    refine hm.trans (hbound.trans (ENNReal.ofReal_le_ofReal (hB.trans ?_)))
    have hroot : Real.sqrt (128 * p * γ * g) ≤
        Real.sqrt (128 * (3 * (J : ℝ))) * Real.sqrt (p * γ * blockLength γ) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (128 * p * γ) * (3 * (J : ℝ) * blockLength γ) := mul_le_mul_of_nonneg_left hgmax (by positivity)
        _ = _ := by ring
    have hexp : (3 : ℝ) ^ (γ * g) ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγg
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hroot hC'.le) hexp (by positivity) (by positivity)
    calc
      _ ≤ (C' * Real.sqrt (128 * (3 * (J : ℝ))) * 3) * Real.sqrt (p * γ * blockLength γ) := by
        convert hmul using 1; ring
      _ ≤ _ := by gcongr; linarith
  · simp [vecNorm]
  · rw [Prelim.mem_cube_iff_coord] at hz' ⊢
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using hz'
  · apply (Prelim.cube_subset_cube_iff hmL.le z 0).2
    have hzn : ‖z‖ ≤ (1 / 2) * (3 : ℝ) ^ (m - 2) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        simpa [Real.norm_eq_abs] using (Prelim.mem_cube_iff_coord.1 hz i).le
    rw [sub_zero]
    have hpow : (3 : ℝ) ^ L₁ ≤ (3 : ℝ) ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hzn
    norm_num at hpow hzn
    linarith only [hzn, hpow, show 0 < (3 : ℝ) ^ m by positivity]
  · intro i _ hi'
    apply (Prelim.cube_subset_cube_iff (by omega : i ≤ L₁) z' z).2
    have hn : ‖z' - z‖ ≤ (1 / 2) * (3 : ℝ) ^ (L₁ - 2) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
        simpa [Real.norm_eq_abs] using (Prelim.mem_cube_iff_coord.1 hz' j).le
    have hpow : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (L₁ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow hn
    norm_num at hpow hn
    linarith only [hn, hpow, show 0 < (3 : ℝ) ^ L₁ by positivity]

end AZCondensed.TwoLevel
