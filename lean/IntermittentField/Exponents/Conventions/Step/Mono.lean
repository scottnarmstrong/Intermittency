module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Mean
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Cells

/-!
# Monotonicity of `𝒮_p(m; n)` in `n` and of `𝒮⁰_p(N)` in `N` (08:24-26)

The matrix of a cell is the average of the matrices of its `3^d` children (the average of the gradient over
the cell, `volumeAverage_cube_eq_cellAvg`). By Jensen's inequality `𝒮^ν_p(m; n+1) ≤ 𝒮^ν_p(m; n)`; as
`ν ↓ 0` (`exconv_limit`) this gives `𝒮⁰_p(N) ≤ 𝒮⁰_p(N+1)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The cube matrix of a cube is the average of the cube matrices of its children of scale `k`. -/
theorem exconv_cubeMatrix_children [NeZero d] {ν : ℝ} (hν : 0 < ν) (m k : ℤ) (c : Vec d)
    (hc : cube c (k + 1) ⊆ cube 0 m) (ω : ℤ → ShellField d) (i j : Fin d) :
    cubeMatrix hν m 0 (cube c (k + 1)) ω i j = cellAvg (cellIndex d k (k + 1)) fun w ↦
      cubeMatrix hν m 0 (cube (c + (3 : ℝ) ^ k • fun a ↦ (w.1 a : ℝ)) k) ω i j := by
  let f : Vec d → ℝ := fun x ↦ solutionGrad (cube (0 : Vec d) m) (cube_isDomain 0 m)
    (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1)
    (Pi.single j 1) 0 x i
  have hf : IntegrableOn f (cube (0 : Vec d) m) volume := by
    have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
      isFiniteMeasure_restrict.2 (volume_cube_lt_top (0 : Vec d) m).ne
    unfold f solutionGrad
    refine (integrable_const _).add ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp _)).integrable one_le_two
  have key (Q : Set (Vec d)) : cubeMatrix hν m 0 Q ω i j = volumeAverage Q f := rfl
  rw [key, volumeAverage_cube_eq_cellAvg (show k ≤ k + 1 by omega) c (hf.mono_set hc)]
  rfl

/-- Jensen's inequality for `|Bᵗ e'|^p`: if `B₀` is the entrywise average of the `B r` then
`|B₀ᵗ e'|^p ≤` the average of `|(B r)ᵗ e'|^p`. -/
theorem exconv_jensen_cells {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Mat d) (B₀ : Mat d)
    (hB : ∀ i j, B₀ i j = (∑ r, B r i j) / (Fintype.card ι : ℝ)) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    vecNorm (matVecMul (matTranspose B₀) e') ^ p ≤
      (∑ r, vecNorm (matVecMul (matTranspose (B r)) e') ^ p) / (Fintype.card ι : ℝ) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let v : ι → EuclideanSpace ℝ (Fin d) := fun r ↦ WithLp.toLp 2 (matVecMul (matTranspose (B r)) e')
  have hv : (WithLp.toLp 2 (matVecMul (matTranspose B₀) e') : EuclideanSpace ℝ (Fin d)) =
      ∑ r, N⁻¹ • v r := by
    ext i
    simp only [matVecMul, matTranspose, Matrix.transpose_apply, hB, v, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, div_eq_inv_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : vecNorm (matVecMul (matTranspose B₀) e') ≤ ∑ r, N⁻¹ * vecNorm (matVecMul (matTranspose (B r)) e') := by
    unfold vecNorm
    rw [hv]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
  have hw : ∑ _r : ι, N⁻¹ = 1 := by
    simp [hN, Finset.sum_const, Finset.card_univ]
  refine (Real.rpow_le_rpow (vecNorm_nonneg _) h1 (by linarith)).trans ?_
  have := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : ι ↦ N⁻¹)
    (fun r ↦ vecNorm (matVecMul (matTranspose (B r)) e')) (fun _ _ ↦ inv_nonneg.2 hN0.le) hw
    (fun r _ ↦ vecNorm_nonneg _) hp
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- `𝒮_p(m; n)` is nonincreasing in `n` (Jensen over the children of each cell). -/
theorem exconv_structureFn_antitone (M : ABKModel d) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) {m n : ℤ}
    (hl : n + 3 ≤ m) :
    structureFn M e' p m (n + 1) (by omega) ≤ structureFn M e' p m n (by omega) := by
  have := neZero_of_model M
  have hz0 : ∀ k : ℤ, latticePt k (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero
  have hB : ∀ (k : ℤ) (hk : k + 2 ≤ m) (y : Fin d → ℤ) (hy : y - 0 ∈ cellIndex d k (m - 2))
      (ω : ℤ → ShellField d), cellMatrix M.nu_pos hk (z := 0) (z' := y) hy ω =
        cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω := fun k hk y hy ω ↦ by
    have := cubeMatrix_eq_cellMatrix M.nu_pos hk (z := 0) (z' := y) hy ω
    rw [hz0] at this
    exact this.symm
  unfold structureFn
  refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
  simp only [hB]
  rw [crvar2_cellAvg_group (n := n) (k := n + 1) (l := m - 2) (by omega) (by omega)]
  have h1 : (cellIndex d (n + 1) (m - 2)).Finite := finite_cellIndex _ _ _
  refine gndesc_cellAvg_mono h1 fun I ↦ ?_
  have hfin := (finite_cellIndex d n (n + 1)).to_subtype
  have := Fintype.ofFinite (cellIndex d n (n + 1))
  have hne : Nonempty (cellIndex d n (n + 1)) := ⟨⟨0, by simpa using crvar2_zero_mem (d := d) n (n + 1)⟩⟩
  have hsub : cube (latticePt (n + 1) I.1) (n + 1) ⊆ cube 0 m := by
    have := (gndesc_cell_subset (n := n + 1) (s := m) (by omega) (x := 0) (y := I.1)
      (by simp)).2
    rwa [hz0] at this
  have hpt : ∀ r : cellIndex d n (n + 1), latticePt n (crvar2Equiv (d := d) (n := n) (k := n + 1) (l := m - 2)
      (by omega) (by omega) (I, r)).1 = latticePt (n + 1) I.1 + (3 : ℝ) ^ n • fun a ↦ ((r.1 a : ℤ) : ℝ) := by
    intro r
    rw [crvar2Equiv_val]
    ext a
    simp only [crvar2Fine, latticePt, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [show (n + 1 - n).toNat = 1 by omega]
    push_cast
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  simp only [hpt, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine exconv_jensen_cells _ _ (fun i j ↦ ?_) e' hp
  rw [exconv_cubeMatrix_children M.nu_pos m n _ hsub ω i j]
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

/-- `𝒮⁰_p(N)` is nondecreasing in `N` (08:25-26). -/
theorem exconv_inviscidStructureFn_mono_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → ∀ (N : ℤ) (hN : 2 ≤ N),
        inviscidStructureFn M e' p N hN ≤ inviscidStructureFn M e' p (N + 1) (by omega) := by
  obtain ⟨γA, hγA, HL⟩ := exconv_limit_of_one_le d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp N hN ↦ ?_⟩
  have := ivlim_neBot
  have h1 := HL γ hγ hle M hM hrot e' he p hp N 0 (by omega)
  have h2 := HL γ hγ hle M hM hrot e' he p hp N (-1) (by omega)
  have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
    rintro a b rfl _ _
    rfl
  rw [hcongr (N - 0) N (sub_zero N) _ hN] at h1
  rw [hcongr (N - -1) (N + 1) (sub_neg_eq_add N 1) _ (by omega)] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun ν ↦ ?_
  have := exconv_structureFn_antitone { M with nu := ν.1, nu_pos := ν.2 } e' (p := p)
    hp (m := N) (n := -1) (by omega)
  exact this

/-- `𝒮⁰_p(N)` is nondecreasing in `N` (08:25-26). -/
theorem exconv_inviscidStructureFn_mono (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℤ) (hN : 2 ≤ N),
        inviscidStructureFn M e' p N hN ≤ inviscidStructureFn M e' p (N + 1) (by omega) := by
  obtain ⟨γA, hγA, H⟩ := exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp ↦ H γ hγ hle M hM hrot e' he p (by linarith)⟩

end IntermittentField
