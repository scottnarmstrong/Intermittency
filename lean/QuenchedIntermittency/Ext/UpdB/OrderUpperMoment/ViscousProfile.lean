module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Dissipation.Moments.Osc.Products
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.CellPower

/-! # The upper profile at positive viscosity

The first bound of Step 5 of Section 11 (`sections/12-order.tex:116–262`): the bound for one cell
passes to the transpose of the cell matrix and to the average over the cells, and the maximum
principle covers the depths `m - n ≤ 4`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- The transpose of a matrix at a unit vector is controlled by the columns of the matrix:
`|Bᵗ e|^p ≤ d^{p/2-1} ∑_a |B e_a|^p`. -/
theorem rpow_vecNorm_transpose_le_sum {d : ℕ} (hd : 0 < d) (B : Mat d) {e : Vec d}
    (he : vecNorm e = 1) {p : ℝ} (hp : 2 ≤ p) :
    vecNorm (matVecMul (matTranspose B) e) ^ p ≤
      (d : ℝ) ^ (p / 2 - 1) * ∑ a, vecNorm (matVecMul B (Pi.single a 1)) ^ p := by
  have hF := MatrixChaos.frobNorm_nonneg B
  have h₁ : matInner (matTranspose B) (matTranspose B) = MatrixChaos.frobNorm B ^ 2 := by
    rw [FirstOrder.dec_matInner_eq, MatrixChaos.frobNorm_sq_eq_sum_entries, Finset.sum_comm]
    simp only [matTranspose, Matrix.transpose_apply, pow_two]
  have h₂ : MatrixChaos.frobNorm B ^ p = matInner (matTranspose B) (matTranspose B) ^ (p / 2) := by
    rw [h₁, ← Real.rpow_natCast, ← Real.rpow_mul hF]
    congr 1
    push_cast
    ring
  exact ((Real.rpow_le_rpow (vecNorm_nonneg _) (exconv_vecNorm_transpose_le_frobNorm B he)
    (by linarith only [hp])).trans_eq h₂).trans (gndesc_matInner_rpow_le hd (matTranspose B) hp)

/-- Moments of the columns bound the moment of the transpose at a unit vector. -/
private theorem lintegral_transpose_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (hd : 0 < d) {B : Ω → Mat d} (hB : Measurable B) {e : Vec d} (he : vecNorm e = 1) {p C G : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (h : ∀ a : Fin d, ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (B ω) (Pi.single a 1)) ^ p) ∂μ ≤
      ENNReal.ofReal (C ^ p * G)) :
    ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose (B ω)) e) ^ p) ∂μ ≤
      ENNReal.ofReal ((d * C) ^ p * G) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : Measurable fun ω ↦ matTranspose (B ω) := measurable_pi_iff.2 fun i ↦
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hB)
  have hm (a : Fin d) : Measurable fun ω ↦
      ENNReal.ofReal (vecNorm (matVecMul (B ω) (Pi.single a 1)) ^ p) :=
    (((gndesc_continuous_vecNorm_transpose (Pi.single a 1 : Vec d)).measurable.comp
      ht).pow_const p).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ a : Fin d,
        ENNReal.ofReal (vecNorm (matVecMul (B ω) (Pi.single a 1)) ^ p) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (rpow_vecNorm_transpose_le_sum hd _ he hp)
    _ = ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ a : Fin d,
        ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (B ω) (Pi.single a 1)) ^ p) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun a _ ↦ hm a]
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ _a : Fin d, ENNReal.ofReal (C ^ p * G) :=
        mul_le_mul_right (Finset.sum_le_sum fun a _ ↦ h a) _
    _ = ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1) * (d * (C ^ p * G))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0.le,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : (d : ℝ) ^ (p / 2 - 1) * d ≤ (d : ℝ) ^ p := by
          rw [← Real.rpow_add_one hd0.ne']
          exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hp])
        calc _ = (d : ℝ) ^ (p / 2 - 1) * d * (C ^ p * G) := by ring
          _ ≤ (d : ℝ) ^ p * (C ^ p * G) := mul_le_mul_of_nonneg_right h₁ (by positivity)
          _ = _ := by rw [Real.mul_rpow hd0.le hC]; ring

/-- The bound of `𝒮_p(m;n)` from the bounds of the cells for `m - n ≥ 5`, and from the maximum
principle for `m - n ≤ 4`. -/
private theorem structureFn_le_of_cell {d : ℕ} [NeZero d] (M : ABKModel d) {p C D G K : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D) (hG : 1 ≤ G) (hK : 0 ≤ K) (hD₁ : d * C ≤ D)
    (hD₂ : K * 3 ^ (4 : ℤ) ≤ D) {m n : ℤ} (hmn : n + 2 ≤ m) {e' : Vec d} (he : vecNorm e' = 1)
    (hface : ∀ {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      MatrixChaos.frobNorm (cellMatrix M.nu_pos hmn hy ω) ≤ K * (3 : ℝ) ^ (m - n))
    (hcell : ∀ z ξ : Vec d, vecNorm ξ ≤ 1 → cube z (m - 1) ⊆ cube 0 m → n + 5 ≤ m →
      ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ) ^ p)
        ∂M.P.toMeasure ≤ ENNReal.ofReal (C ^ p * G)) :
    structureFn M e' p m n hmn ≤ ENNReal.ofReal (D ^ p * G) := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have := (finite_cellIndex d n (m - 2)).to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  have hy' (y : cellIndex d n (m - 2)) : (y : Fin d → ℤ) - 0 ∈ cellIndex d n (m - 2) := by
    rw [sub_zero]; exact y.2
  have hmeas (y : cellIndex d n (m - 2)) :
      Measurable (cellMatrix M.nu_pos hmn (hy' y)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ measurable_cellMatrix M.nu_pos hmn _ i j
  refine osc_lintegral_cellAvg_le M.P.toMeasure (cellIndex d n (m - 2))
    (f := fun y ω ↦ vecNorm (matVecMul (matTranspose
      (cellMatrix M.nu_pos hmn (hy' y) ω)) e') ^ p)
    (fun y ↦ ((gndesc_continuous_vecNorm_transpose e').measurable.comp (hmeas y)).pow_const p)
    (fun y ω ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) fun y ↦ ?_
  rcases le_or_gt (n + 5) m with h5 | h5
  · have hy : cube (latticePt n (y : Fin d → ℤ)) (m - 1) ⊆ cube 0 m := by
      refine inc_cube_subset (TwoLevel.chainA_cube_subset 0 (by omega : m - 2 ≤ m - 1) ?_) le_rfl
      exact Set.mem_vadd_set.2 ⟨_, y.2, zero_add _⟩
    have e (ω : ℤ → ShellField d) : cellMatrix M.nu_pos hmn (hy' y) ω =
        cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω := by
      rw [← cubeMatrix_eq_cellMatrix M.nu_pos hmn (hy' y) ω,
        show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]]
    refine (lintegral_transpose_le (Nat.pos_of_neZero d) (hmeas y) he hp hC hG0 fun a ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))
    simp only [e]
    exact hcell _ _ (bkrem_vecNorm_single a).le hy h5
  · have h₁ (ω : ℤ → ShellField d) : vecNorm (matVecMul (matTranspose
        (cellMatrix M.nu_pos hmn (hy' y) ω)) e') ^ p ≤ D ^ p * G := by
      refine (Real.rpow_le_rpow (vecNorm_nonneg _) (((exconv_vecNorm_transpose_le_frobNorm _ he).trans
        (hface (hy' y) ω)).trans (le_trans ?_ hD₂)) hp0).trans
          (le_mul_of_one_le_right (Real.rpow_nonneg hD _) hG)
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hK
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h₁ ω)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]

/-- The first bound of Step 5 (`12-order.tex:116–262`): `𝒮_p(m;n) ≤ C^p 3^{(1+ε)Υ(λ)(m-n)}`,
`p = λγ^{-1/2}`, at every positive viscosity. -/
theorem exists_structureFn_profile_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {ε Λ₀ Λ₁ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 2)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        ∀ lam ∈ Set.Icc Λ₀ Λ₁, ∀ e' : Vec d, vecNorm e' = 1 → ∀ (m n : ℤ) (hmn : n + 2 ≤ m),
          structureFn M e' (lam * γ ^ (-(1 / 2 : ℝ))) m n hmn ≤
            ENNReal.ofReal (C ^ (lam * γ ^ (-(1 / 2 : ℝ))) *
              (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ lam * ((m : ℝ) - n))) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨C, γ₁, hC, hγ₁, hcell⟩ := exists_cell_moment d hd cstar hcstar hε hε₁ hΛ₀ hΛ
  obtain ⟨K, hK, hface⟩ := exconv_face_le d
  let D : ℝ := max (d * C) (K * 3 ^ (4 : ℤ))
  have hD₁ : d * C ≤ D := le_max_left _ _
  have hD : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hd1 hC).trans hD₁
  refine ⟨D, min γ₁ ((Λ₀ / 2) ^ 2), hD, lt_min hγ₁ (by positivity), ?_⟩
  intro γ hγ hγle M hM hRot ρ hρ lam hlam e' he m n hmn
  obtain ⟨hU, hcell⟩ := hcell γ hγ (hγle.trans (min_le_left _ _)) M hM hRot lam hlam
  have hp := (two_le_order hΛ₀ hγ (hγle.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_right hlam.1 (Real.rpow_nonneg hγ.le _))
  have hmn' : (0 : ℝ) ≤ (m : ℝ) - n := by
    have h₁ : (n : ℝ) + 2 ≤ m := by exact_mod_cast hmn
    linarith only [h₁]
  exact structureFn_le_of_cell M hp (zero_le_one.trans hC) (zero_le_one.trans hD)
    (Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg (by positivity) hU) hmn')) hK.le hD₁
    (le_max_right _ _) hmn he (fun hy ω ↦ (hface M.nu_pos hmn hy ω).2)
    fun z ξ hξ hz h5 ↦ hcell z ξ n m hξ hz h5

end QuenchedIntermittency.OrderMoment
