module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Conventions.Ratio
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Second.Cell
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# Dissipation and cell matrices (Lemma 8.1, `06-zero.tex:6-14`)

At `m = 0` and positive viscosity, on an event of probability at least `1 - C e^{-N}`, every cell
`Q ∈ 𝒞_{-N}(A_*)` and every `ξ` satisfy `ξ·𝕐_Q ξ ≥ c (N+3)^{-12} 3^{-γN} |𝔹_Q ξ|²`.

Proof as in the paper: the tail `exproj_tail_unif` (*The intermittent field* Lemma 11.2(a), `N = 0`
extra cubes, `θ = d log 3 + 1`, `t = N + 2`) and a union bound over the `3^{d(N-2)}` cells give the
event; on it, the deterministic mean bound `extwo_mean_det` (*The intermittent field* (11.11)) and
the diffusivity ratio `exconv_ratio` (AZ (5.2)) give the inequality.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency

/-- The deterministic step of Lemma 8.1 on one cell `Q = c + □_{-N} ⊆ □_0`: if the variable `Z` of
*The intermittent field* (11.9) is at most `K`, then `|𝔹_Q ξ|² ≤ 4·3^{γN} K² ξ·𝕐_Q ξ`. -/
private theorem qidiss_cell_le {d : ℕ} [NeZero d] (M : ABKModel d) {γ : ℝ} {N : ℤ}
    (hrat : sigmaBar M 0 ≤ 2 * (3 : ℝ) ^ (γ * N) * sigmaBar M (-N))
    {c : Vec d} (hQ : cube c (-N) ⊆ cube 0 0) (ω : ℤ → ShellField d) (ξ : Vec d) {K : ℝ}
    (hZ : exjZ M (N := 0) (fun _ ↦ c) (-N) ω ≤ K) :
    vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c (-N)) ω) ξ) ^ 2 ≤
      4 * (3 : ℝ) ^ (γ * N) * K ^ 2 *
        vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ) := by
  have hmean := extwo_mean_det M ω ξ hQ (exjZ_ge M (N := 0) (fun _ ↦ c) (-N) ω 0)
  have hy := equi_energy_nonneg M 0 (-N) c ξ hQ ω
  have hZ1 := extwo_one_le_exjZ M ω c (-N)
  have hσ : 0 < sigmaBar M (-N) := (Annealed.sigmaBar M (-N)).2
  rw [vecNorm_sq_eq_vecNormSq]
  refine le_of_mul_le_mul_left ?_ hσ
  have h1 := mul_le_mul_of_nonneg_left hrat (by positivity :
    0 ≤ 2 * exjZ M (N := 0) (fun _ ↦ c) (-N) ω ^ 2 * vecDot ξ (matVecMul
      (energyTensor M 0 (cube c (-N)) ω) ξ))
  have h2 : exjZ M (N := 0) (fun _ ↦ c) (-N) ω ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) hZ 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity :
    0 ≤ sigmaBar M (-N) * (4 * (3 : ℝ) ^ (γ * N) *
      vecDot ξ (matVecMul (energyTensor M 0 (cube c (-N)) ω) ξ)))
  nlinarith [hmean, h1, h3]

/-- **Lemma 8.1** (dissipation and cell matrices, `06-zero.tex:6-14`). There are `γ₀, c, C > 0`
depending only on `d` and `c_*` such that for `γ ≤ γ₀`, every law as in Definition 2.1 (rotation
invariant), and every integer `N ≥ 2`, on an event `G` with `P[Gᶜ] ≤ C e^{-N}` and for all
`ω ∈ G`, cells `Q = latticePt (-N) y + □_{-N}` of `𝒞_{-N}(A_*)` (`y ∈ cellIndex d (-N) (-2)`) and
`ξ`, with `m = 0` and `ν = M.nu > 0`:
`ξ·𝕐_Q ξ ≥ c (N+3)^{-12} 3^{-γN} |𝔹_Q ξ|²`. -/
theorem qidiss_zero_diss (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ c C : ℝ, 0 < γ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ N : ℤ, 2 ≤ N → ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) ∧
        ∀ ω ∈ G, ∀ y ∈ cellIndex d (-N) (-2), ∀ ξ : Vec d,
          c * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
              vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ 2 ≤
            vecDot ξ (matVecMul (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hcstar
  have hsq : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (NeZero.one_le : 1 ≤ d))
  obtain ⟨γ₂, hγ₂, H⟩ := exproj_tail_unif d hd hcstar.1 hsq 0
  have hθ : 1 ≤ (d : ℝ) * Real.log 3 + 1 := by
    have : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  obtain ⟨C₁, hC₁, H⟩ := H _ hθ
  refine ⟨min γ₁ γ₂, (4 * C₁ ^ 2)⁻¹, C₁, lt_min hγ₁ hγ₂, by positivity, hC₁,
    fun γ hγ hle M hM hrot N hN ↦ ?_⟩
  have hle₁ : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hle₂ : γ ≤ γ₂ := hle.trans (min_le_right _ _)
  let K : ℝ := C₁ * ((N : ℝ) + 3) ^ 6
  let F := (finite_cellIndex d (-N) (-2)).toFinset
  let S (y : Fin d → ℤ) : Set (ℤ → ShellField d) :=
    {ω | C₁ * (1 + ((N : ℝ) + 2)) ^ 6 < exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N) ω}
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS (y : Fin d → ℤ) : M.P.toMeasure (S y) ≤
      ENNReal.ofReal (C₁ * Real.exp (-(((d : ℝ) * Real.log 3 + 1) * ((N : ℝ) + 2)))) := by
    have hcube := isOpenBoundedConvexDomain_rotCube
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (latticePt (-N) y) (-N)
    rw [compare_rotCube_one] at hcube
    have := H γ M hM hrot hle₂ (i := -N) (m := 0) (by omega) (U := cube (latticePt (-N) y) (-N))
      hcube.1 hcube.2.2 (fun a ha b hb ↦ vecNorm_sub_le_of_mem_cube _ _ ha hb) (fun _ ↦ latticePt (-N) y)
      (fun _ ↦ (compare_rotCube_one _ _).le) ((N : ℝ) + 2) (by linarith)
    exact this
  refine ⟨{ω | ∀ y ∈ cellIndex d (-N) (-2), exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N) ω ≤ K},
    ?_, ?_⟩
  · have hsub : {ω | ∀ y ∈ cellIndex d (-N) (-2),
        exjZ M (N := 0) (fun _ ↦ latticePt (-N) y) (-N) ω ≤ K}ᶜ ⊆ ⋃ y ∈ F, S y := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨y, hy, hlt⟩ := hω
      simp only [Set.mem_iUnion]
      exact ⟨y, (Set.Finite.mem_toFinset _).2 hy, by
        simp only [S, Set.mem_ofPred_eq]
        convert hlt using 2; ring⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le F S).trans ?_)
    refine (Finset.sum_le_card_nsmul F _ _ fun y _ ↦ hS y).trans ?_
    have hcard : F.card = 3 ^ (d * (-2 - -N).toNat) := by
      rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d (-N) (-2))]
      exact TwoLevel.ncard_cellIndex_eq_pow (by omega)
    rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : ((-2 - -N).toNat : ℝ) = (N : ℝ) - 2 := by
      have h : (((-2 - -N).toNat : ℕ) : ℤ) = N - 2 := by omega
      have := congrArg (Int.cast (R := ℝ)) h
      push_cast at this
      exact this
    have h3 : ((3 ^ (d * (-2 - -N).toNat) : ℕ) : ℝ) =
        Real.exp ((d : ℝ) * ((N : ℝ) - 2) * Real.log 3) := by
      rw [Nat.cast_pow, ← Real.exp_log (by positivity : (0 : ℝ) < ((3 : ℕ) : ℝ) ^ (d * (-2 - -N).toNat)),
        Real.log_pow]
      push_cast
      rw [hn]
    have hX : 0 ≤ (d : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    rw [h3, ← mul_assoc, mul_comm _ C₁, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
    nlinarith [hX]
  · intro ω hω y hy ξ
    have hQ : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := by
      have := extwo_cell_sub hN (y := y) (by simpa using hy)
      exact this
    have hrat : sigmaBar M 0 ≤ 2 * (3 : ℝ) ^ (γ * N) * sigmaBar M (-N) := by
      have := (HR γ hγ hle₁ M hM hrot 0 (-N) (by omega)).1
      convert this using 4
      push_cast; ring
    have h := qidiss_cell_le M hrat hQ ω ξ (hω y hy)
    have hN3 : 0 < (N : ℝ) + 3 := by linarith
    have hp : ((N : ℝ) + 3) ^ (-(12 : ℝ)) * ((N : ℝ) + 3) ^ 12 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN3]; norm_num
    have hq : (3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (γ * N) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc _ ≤ (4 * C₁ ^ 2)⁻¹ * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
          (4 * (3 : ℝ) ^ (γ * N) * K ^ 2 *
            vecDot ξ (matVecMul (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((4 * C₁ ^ 2)⁻¹ * (4 * C₁ ^ 2)) * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * ((N : ℝ) + 3) ^ 12) *
          ((3 : ℝ) ^ (-(γ * N)) * (3 : ℝ) ^ (γ * N)) *
            vecDot ξ (matVecMul (energyTensor M 0 (cube (latticePt (-N) y) (-N)) ω) ξ) := by
          simp only [K]; ring
      _ = _ := by rw [hp, hq, inv_mul_cancel₀ (by positivity)]; ring

end QuenchedIntermittency
