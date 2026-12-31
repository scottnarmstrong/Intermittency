module

public import IntermittentField.Block.Decoupling.Bounds
public import IntermittentField.Block.Decoupling.Marginal
import IntermittentField.Block.Remainders.Columns
import AnomalousScaling.Proof.Recurrence.Observations

/-! # The growth and Lipschitz bounds of the pair-level test map

`03:92–93`: with `U = b⁻¹ 𝔹` on the cells of the pair, `b ≥ 3/4`, and the first-scale bound
`𝒮 ≥ 1/8`, the map `Ψ` of `dcPsi` is bounded by `6 K A_Θ V` and Lipschitz with constant `6 K L_Θ V`,
where `V = Σ_{j,α} (𝒮_{j,α} + ⨍_Q |𝔹_Qᵗ e_α|²)`.
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Proof
open scoped Matrix.Norms.Frobenius

namespace IntermittentField

variable {d r : ℕ}

/-- The cells of scale `n_j` of the pair `i` of scale `a`, as a type. -/
abbrev DcCells (D : Design d r) (L' : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ)) (k : Fin r) : Type :=
  pairCells d (D.slot k) L' (dcScale (D.slot k) D.ambient i.1, dcScale (D.slot k) D.ambient i.2)

/-- The matrix `U_{x,Q⃗,k} = b⁻¹ 𝔹_{Q_k}` of slot `k` for the ambient cell `x` and tuple `t`. -/
@[expose] noncomputable def dcU (D : Design d r) {L' : ℤ} (ha : D.ambient + 2 ≤ L')
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (G : ∀ k, DcCells D L' i k → Mat d) (b : ℝ) (k : Fin r)
    (x : pairCells d D.ambient L' i) (t : (j : Fin r) → cellIndex d (D.slot j) D.ambient) : Mat d :=
  b⁻¹ • G k (dcCellEquiv (D.slot_le k) ha i (x, t k))

/-- The weight `v_{k,α} = 𝒮_{k,α} + ⨍_y |G_k(y)ᵗ e_α|²`. -/
@[expose] noncomputable def dcV (D : Design d r) {L' : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ))
    (G : ∀ k, DcCells D L' i k → Mat d) (S : Fin r → Fin d → ℝ) (k : Fin r) (α : Fin d) : ℝ :=
  S k α + cellAvg _ fun y ↦ vecNorm (matVecMul (matTranspose (G k y)) (Pi.single α 1)) ^ 2

/-- `V = Σ_{k,α} v_{k,α}`. -/
@[expose] noncomputable def dcWeight (D : Design d r) {L' : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ))
    (G : ∀ k, DcCells D L' i k → Mat d) (S : Fin r → Fin d → ℝ) : ℝ :=
  ∑ k, ∑ α, dcV D i G S k α

private theorem dc_frobenius_le_sum (G : Mat d) :
    ‖G‖ ≤ ∑ α, vecNorm (matVecMul (matTranspose G) (Pi.single α 1)) := by
  have h := bkrem_matInner_self_eq_sum G
  rw [dc_matInner_self] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun α _ ↦ vecNorm_nonneg _)
    two_ne_zero).1 (h ▸ Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦ vecNorm_nonneg _)

private theorem dc_cellAvg_add_const {s : Set (Fin d → ℤ)} [Finite s] [Nonempty s] (c : ℝ)
    (f : s → ℝ) : cellAvg s (fun y ↦ c + f y) = c + cellAvg s f := by
  have : Fintype s := Fintype.ofFinite s
  have hN : (Nat.card s : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [cellAvg, cellAvg, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hN]

private theorem dc_sum_swap {X T ι κ : Type*} [Fintype X] [Fintype T] [Fintype ι] [Fintype κ]
    (c : ℝ) (w : T → ℝ) (f : ι → κ → X → T → ℝ) :
    c * ∑ x, ∑ t, w t * ∑ k, ∑ α, f k α x t = ∑ k, ∑ α, c * ∑ x, ∑ t, w t * f k α x t := by
  simp only [Finset.mul_sum]
  calc _ = ∑ x, ∑ k, ∑ t, ∑ α, c * (w t * f k α x t) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ t, ∑ α, c * (w t * f k α x t) := Finset.sum_comm
    _ = ∑ k, ∑ x, ∑ α, ∑ t, c * (w t * f k α x t) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ α, ∑ x, ∑ t, c * (w t * f k α x t) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

private theorem dc_cellAvg_nonneg {s : Set (Fin d → ℤ)} {f : s → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ cellAvg s f := by
  refine div_nonneg (finsum_nonneg hf) (Nat.cast_nonneg _)

/-- The weights are positive once the first-scale structure functions are. -/
theorem dcV_pos (D : Design d r) {L' : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ))
    (G : ∀ k, DcCells D L' i k → Mat d) {S : Fin r → Fin d → ℝ} (hS : ∀ k α, 1 / 8 ≤ S k α)
    (k : Fin r) (α : Fin d) : 0 < dcV D i G S k α := by
  have := dc_cellAvg_nonneg (s := pairCells d (D.slot k) L' (dcScale (D.slot k) D.ambient i.1,
    dcScale (D.slot k) D.ambient i.2)) (f := fun y ↦
      vecNorm (matVecMul (matTranspose (G k y)) (Pi.single α 1)) ^ 2) fun y ↦ sq_nonneg _
  have := hS k α
  unfold dcV
  linarith

/-- Growth and Lipschitz bounds of `Ψ` (`03:92–93`). -/
theorem dcPsi_bounds (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K) {L' : ℤ}
    (ha : D.ambient + 2 ≤ L') (i : (Fin d → ℤ) × (Fin d → ℤ))
    [Fintype (pairCells d D.ambient L' i)]
    [Fintype ((j : Fin r) → cellIndex d (D.slot j) D.ambient)]
    (G : ∀ k, DcCells D L' i k → Mat d) {b : ℝ} (hb : 3 / 4 ≤ b) (S : Fin r → Fin d → ℝ)
    (hS : ∀ k α, 1 / 8 ≤ S k α)
    (Θ : pairCells d D.ambient L' i → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      (Fin r → Mat d) × Mat d → Fin r → Mat d) {AΘ LΘ : ℝ} (hA0 : 0 ≤ AΘ) (hL0 : 0 ≤ LΘ)
    (hA : ∀ x t p, √(∑ j, matInner (Θ x t p j) (Θ x t p j)) ≤ AΘ)
    (hL : ∀ x t U A A', √(∑ j, matInner (Θ x t (U, A) j - Θ x t (U, A') j)
        (Θ x t (U, A) j - Θ x t (U, A') j)) ≤
      LΘ * √(∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A')) :
    (∀ A, matrixOperatorNorm (dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i G b) Θ A) ≤
      6 * K * AΘ * dcWeight D i G S) ∧
    ∀ A A', matrixOperatorNorm (dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i G b) Θ A -
        dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i G b) Θ A') ≤
      6 * K * LΘ * matrixOperatorNorm (A - A') * dcWeight D i G S := by
  classical
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ hb0 (by norm_num)]; linarith
  have hw : ∀ t : (j : Fin r) → cellIndex d (D.slot j) D.ambient, 0 ≤ (D.law t).toReal :=
    fun t ↦ ENNReal.toReal_nonneg
  have hne (k : Fin r) : Nonempty (DcCells D L' i k) :=
    ⟨(pairCellOffsetEquiv _).symm ⟨0, recurrence_zero_mem_cellIndex d _ _⟩⟩
  have hfin (k : Fin r) : Finite (DcCells D L' i k) := finite_pairCells _
  let η : ∀ k, Fin d → DcCells D L' i k → ℝ := fun k α y ↦
    vecNorm (matVecMul (matTranspose (G k y)) (Pi.single α 1))
  let g : ∀ k, Fin d → DcCells D L' i k → ℝ := fun k α y ↦ S k α + η k α y ^ 2
  have hg0 : ∀ k α y, 0 ≤ g k α y := fun k α y ↦ by
    have := hS k α; positivity
  have hV : dcWeight D i G S = ∑ k, ∑ α, cellAvg _ (g k α) := by
    unfold dcWeight
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have := hne k; have := hfin k
    exact (dc_cellAvg_add_const (S k α) _).symm
  have hV0 : 0 ≤ dcWeight D i G S := by
    rw [hV]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ dc_cellAvg_nonneg (hg0 k α)
  let Γ : pairCells d D.ambient L' i → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ :=
    fun x t ↦ ∑ k, ∑ α, g k α (dcCellEquiv (D.slot_le k) ha i (x, t k))
  have hΓ : (Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ * ∑ x, ∑ t, (D.law t).toReal * Γ x t ≤
      K * dcWeight D i G S := by
    rw [hV]
    simp only [Γ]
    rw [dc_sum_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ ↦ dc_marginal D hK k ha i (g k α) (hg0 k α)
  have hU (k : Fin r) (x : pairCells d D.ambient L' i)
      (t : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
      ‖dcU D ha i G b k x t‖ = b⁻¹ * ‖G k (dcCellEquiv (D.slot_le k) ha i (x, t k))‖ := by
    simp only [dcU]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb0.le)]
  have hnorm1 : ∀ x t, ∑ k, ‖dcU D ha i G b k x t‖ ≤ 16 / 3 * Γ x t := by
    intro x t
    simp only [Γ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hU]
    calc b⁻¹ * ‖G k (dcCellEquiv (D.slot_le k) ha i (x, t k))‖
        ≤ 4 / 3 * ∑ α, η k α (dcCellEquiv (D.slot_le k) ha i (x, t k)) :=
          mul_le_mul hbi (dc_frobenius_le_sum _) (norm_nonneg _) (by norm_num)
      _ ≤ ∑ α, 16 / 3 * g k α (dcCellEquiv (D.slot_le k) ha i (x, t k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have := hS k α
          change 4 / 3 * η k α _ ≤ 16 / 3 * (S k α + η k α _ ^ 2)
          nlinarith [sq_nonneg (η k α (dcCellEquiv (D.slot_le k) ha i (x, t k)) - 1 / 8)]
  have hnorm2 : ∀ x t, ∑ k, ‖dcU D ha i G b k x t‖ ^ 2 ≤ 16 / 3 * Γ x t := by
    intro x t
    simp only [Γ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hU, mul_pow]
    have hG2 : ‖G k (dcCellEquiv (D.slot_le k) ha i (x, t k))‖ ^ 2 =
        ∑ α, η k α (dcCellEquiv (D.slot_le k) ha i (x, t k)) ^ 2 := by
      rw [← dc_matInner_self, bkrem_matInner_self_eq_sum]
    rw [hG2]
    have hb2 : b⁻¹ ^ 2 ≤ 16 / 9 := by
      have := mul_le_mul hbi hbi (inv_nonneg.2 hb0.le) (by norm_num)
      nlinarith
    refine (mul_le_mul_of_nonneg_right hb2 (Finset.sum_nonneg fun α _ ↦ sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have := hS k α
    change 16 / 9 * η k α _ ^ 2 ≤ 16 / 3 * (S k α + η k α _ ^ 2)
    nlinarith [sq_nonneg (η k α (dcCellEquiv (D.slot_le k) ha i (x, t k)))]
  have havg : ∀ (f : pairCells d D.ambient L' i → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → ℝ),
      (∀ x t, f x t ≤ 16 / 3 * Γ x t) →
      (Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ * ∑ x, ∑ t, (D.law t).toReal * f x t ≤
        16 / 3 * K * dcWeight D i G S := by
    intro f hf
    calc _ ≤ (Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ *
          ∑ x, ∑ t, (D.law t).toReal * (16 / 3 * Γ x t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hf x t) (hw t)) (by positivity)
      _ = 16 / 3 * ((Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ *
          ∑ x, ∑ t, (D.law t).toReal * Γ x t) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ 16 / 3 * (K * dcWeight D i G S) := mul_le_mul_of_nonneg_left hΓ (by norm_num)
      _ = _ := by ring
  have hKV : 0 ≤ K * dcWeight D i G S := mul_nonneg hK0 hV0
  refine ⟨fun A ↦ ?_, fun A A' ↦ ?_⟩
  · refine (dc_opNorm_le _).trans ((dcPsi_norm_le hw (dcU D ha i G b) hA A).trans ?_)
    have := havg (fun x t ↦ ∑ k, ‖dcU D ha i G b k x t‖) hnorm1
    nlinarith [mul_nonneg hA0 hKV]
  · refine (dc_opNorm_le _).trans ((dcPsi_sub_norm_le hw (dcU D ha i G b) hL A A').trans ?_)
    have := havg (fun x t ↦ ∑ k, ‖dcU D ha i G b k x t‖ ^ 2) hnorm2
    have h0 := mul_nonneg hL0 (matrixOperatorNorm_nonneg (A - A'))
    nlinarith [mul_nonneg h0 hKV]

end IntermittentField
