module

public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.Frozen.Defs.cubeCells
import IntermittentField.Exponents.Dimension.Kernel
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Frozen.cubeCells_measurableSet

/-! # Infinite Riesz energies from the second moments of the cell masses (Proposition 3.2)

Source: `sections/05-dimension.tex:76-78`. Points of one cell of scale `-N` are at distance at most `√d 3^{-N}`,
so the energy of order `α` is at least `d^{-α/2} 3^{αN} ∑_Q μ(Q)²`. If `∑_Q μ(Q)² ≥ 3^{-βN}` for large `N`, with
`β < α`, the energy is infinite. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- The energy of order `α > 0` is at least `(√d 3^n)^{-α} ∑_Q μ(Q)²`, the sum over the cells of scale `n`. -/
private theorem mul_sum_sq_le_energy (μ : Measure (Vec d)) (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ n) ^ (-α) * ∑ Q ∈ cubeCells z k n h, μ Q ^ 2 ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂μ ∂μ := by
  set c := ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ n) ^ (-α)
  have hm := cubeCells_measurableSet (d := d) z k n h
  have hcell : ∀ Q ∈ cubeCells z k n h, c * μ Q ^ 2 ≤
      ∫⁻ x in Q, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂μ ∂μ := by
    intro Q hQ
    have hin : ∀ x ∈ Q, c * μ Q ≤ ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂μ := by
      intro x hx
      refine le_trans ?_ (setLIntegral_le_lintegral Q _)
      rw [← setLIntegral_const]
      refine setLIntegral_mono' (hm Q hQ) fun y hy ↦ ?_
      obtain ⟨w, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
      simp only [c, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hα.le
      refine (Dimension.vecNorm_le_sqrt_mul_norm (x - y)).trans ?_
      gcongr
      rw [← dist_eq_norm]
      exact Cells.closure_cube_subset_closedBall (subset_closure hy) (subset_closure hx)
    calc c * μ Q ^ 2 = ∫⁻ _ in Q, c * μ Q ∂μ := by rw [setLIntegral_const, sq, mul_assoc]
      _ ≤ _ := setLIntegral_mono' (hm Q hQ) hin
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hcell).trans ?_
  have hU := lintegral_biUnion_finset (μ := μ) (Cells.pairwiseDisjoint_cubeCells z k n h) hm
    fun x ↦ ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂μ
  simp only [id] at hU
  exact hU ▸ setLIntegral_le_lintegral _ _

/-- **Infinite Riesz energy.** If `∑_Q μ(Q)² ≥ 3^{-βN}` over the cells of scale `-N` of a lattice cube, for all large
`N`, the energy of the finite measure `μ` of every order `α > β` is infinite. -/
theorem lintegral_riesz_eq_top [NeZero d] (μ : Measure (Vec d)) [IsFiniteMeasure μ] (z : Fin d → ℤ) (k : ℤ) {α β : ℝ}
    (hβ : β < α) (hsum : ∀ᶠ N : ℕ in atTop, ∀ h : -(N : ℤ) ≤ k,
      ENNReal.ofReal ((3 : ℝ) ^ (-(β * N))) ≤ ∑ Q ∈ cubeCells z k (-(N : ℤ)) h, μ Q ^ 2) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂μ ∂μ = ⊤ := by
  have hk : ∀ᶠ N : ℕ in atTop, -(N : ℤ) ≤ k :=
    (eventually_ge_atTop k.natAbs).mono fun N hN ↦ by omega
  -- a real number bounding `c 3^{ηN}` for every large `N`, `η > 0`, does not exist
  have key {η c : ℝ} (hη : 0 < η) (hc : 0 < c) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
      (hle : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (c * (3 : ℝ) ^ (η * N)) ≤ J) : False := by
    have ht : Tendsto (fun N : ℕ ↦ c * (3 : ℝ) ^ (η * N)) atTop atTop :=
      ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hη)).const_mul_atTop hc
    obtain ⟨N, h1, h2⟩ := (hle.and (ht.eventually_gt_atTop J.toReal)).exists
    exact h2.not_ge ((ENNReal.ofReal_le_iff_le_toReal hJ).1 h1)
  rcases le_or_gt α 0 with hα | hα
  · refine (key (neg_pos.2 (hβ.trans_le hα)) one_pos (J := μ Set.univ ^ 2)
      (ENNReal.pow_ne_top (measure_ne_top _ _)) ?_).elim
    filter_upwards [hsum, hk] with N h1 h2
    rw [one_mul, neg_mul]
    refine (h1 h2).trans ((Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ zero_le).trans ?_)
    gcongr
    have hU := measure_biUnion_finset (μ := μ) (Cells.pairwiseDisjoint_cubeCells z k _ h2)
      (cubeCells_measurableSet z k _ h2)
    simp only [id] at hU
    exact hU ▸ measure_mono (Set.subset_univ _)
  · by_contra hJ
    have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
    refine key (sub_pos.2 hβ) (Real.rpow_pos_of_pos hd (-α)) hJ ?_
    filter_upwards [hsum, hk] with N h1 h2
    refine le_trans ?_ ((mul_le_mul_right (h1 h2) _).trans (mul_sum_sq_le_energy μ z k _ h2 hα))
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow hd.le (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring

end ScalarMultifractal.Dimension.Lower
