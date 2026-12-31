module

public import IntermittentField.Second.Frac.Comparison
public import IntermittentField.Signed.Dual.VecMulVec
import IntermittentField.Inviscid.Negative.Cells

/-!
# Restriction of `ℝ^d` tests to `D`, and duality `(H^{1/4}(D))^* → H^{-1/4}(ℝ^d)`

`sections/10-second.tex:11`. A column of a matrix test function `Φ` has
`‖Φ e_j‖_{W^{1/4,2}(D)} ≤ K ‖Φ‖_{H^{1/4}}` (`sofrac_restrict`). Hence a bound of `∫_D f·ψ` against all
`ψ ∈ W^{1/4,2}(D)` bounds the dual norm `‖𝟙_D f‖_{H^{-1/4}(ℝ^d)}` (`sofrac_dual_le`), tested with `Φ e` for
every unit vector `e`, as in the statement of `secondVariation_rate`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity MatrixChaos
open scoped ENNReal Matrix

variable {d : ℕ}

/-- **Restriction of a test to `D`.** There is `K = K(d)` such that the `j`-th column `Φ e_j` of
every matrix test function `Φ`, restricted to the unit cube `D`, is in `L²(D)` with finite Gagliardo
seminorm and `‖Φ e_j‖_{W^{1/4,2}(D)} ≤ K ‖Φ‖_{H^{1/4}}`. -/
theorem sofrac_restrict (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Φ : Fin d → Fin d → TestFunction
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (j : Fin d),
      MemVectorL2 (cube (0 : Vec d) 0) (fun x i ↦ Φ i j (WithLp.toLp 2 x)) ∧
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x i ↦ Φ i j (WithLp.toLp 2 x)) ≠ ⊤ ∧
      fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x i ↦ Φ i j (WithLp.toLp 2 x)) ≤
        K * Real.sqrt (sobolevNormSq (1 / 4) Φ).toReal := by
  obtain ⟨K, hK, H⟩ := sofrac_fullNorm_le (d := d) (s := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨K * Real.sqrt d + 1, by positivity, fun Φ j => ?_⟩
  have h i := sgdual_hasSobolevNormLE_testNorm (s := 1 / 4) (by norm_num) Φ i j
  obtain ⟨H1, H2⟩ := H _ _ h
  refine ⟨sofrac_memVectorL2 h, H1, H2.trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sqrt_mul (Nat.cast_nonneg _)]
  nlinarith [Real.sqrt_nonneg (sobolevNormSq (1 / 4) Φ).toReal]

/-- The pairing of `𝟙_D f` with the `j`-th column of a matrix test function is `∫_D f·ψ`. -/
private theorem sofrac_pairing_col (f : Vec d → Vec d)
    (ψ : Vec d → Vec d)  (Φ : Fin d → TestFunction
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hψ : ∀ x i, ψ x i = Φ i (WithLp.toLp 2 x)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
        (fun i ↦ Φ i x) =
      volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (f x) (ψ x) := by
  have e1 := (PiLp.volume_preserving_ofLp (Fin d)).integral_comp sofrac_measurableEmbedding_ofLp
    (fun y : Vec d ↦ (cube (0 : Vec d) 0).indicator f y ⬝ᵥ ψ y)
  have e2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
      (fun i ↦ Φ i x)) = fun x ↦ (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
      ψ (WithLp.ofLp x) := by
    funext x
    have : ψ (WithLp.ofLp x) = fun i ↦ Φ i x := funext fun i ↦ by rw [hψ, WithLp.toLp_ofLp]
    rw [this]
  rw [e2, e1, volumeAverage, sofrac_volume_cube, ← integral_indicator ivneg_measurableSet_cube]
  simp only [ENNReal.toReal_one, inv_one, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ cube (0 : Vec d) 0
  · simp [Set.indicator_of_mem hy, vecDot, dotProduct]
  · simp [Set.indicator_of_notMem hy, vecDot, dotProduct]

/-- **Duality.** If `|⨍_D f·ψ| ≤ B ‖ψ‖_{W^{1/4,2}(D)}` for every `ψ ∈ W^{1/4,2}(D)` then the dual norm
`‖𝟙_D f‖_{H^{-1/4}(ℝ^d)}`, tested with `Φ e` for a unit vector `e` (the embedding `· eᵀ`), is at
most `K B`, with `K = K(d)`. -/
theorem sofrac_dual_le (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Vec d → Vec d) (e : Vec d), e ⬝ᵥ e = 1 → ∀ B : ℝ, 0 ≤ B →
      (∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
        |volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (f x) (ψ x)| ≤
          B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) →
      sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ≤
        ENNReal.ofReal (K * B) := by
  obtain ⟨K, hK, H⟩ := sofrac_restrict d
  refine ⟨K, hK, fun f e he B hB hdual => ?_⟩
  set ℓ : (Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ :=
    fun ψ ↦ ∫ x : EuclideanSpace ℝ (Fin d), (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
      (fun i ↦ ψ i x) with hℓdef
  have hℓ : ∀ (c : ℝ) ψ, ℓ (c • ψ) = c * ℓ ψ := fun c ψ => by
    have hsm : ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
        (x : EuclideanSpace ℝ (Fin d)), (c • φ) x = c * φ x := fun _ _ => rfl
    simp only [hℓdef, Pi.smul_apply, hsm]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j₀⟩ : Nonempty (Fin d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [dotProduct] at he
  have hrw : (fun Φ : Fin d → Fin d → TestFunction
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) =
      fun Φ ↦ ℓ (fun i ↦ ∑ k, e k • Φ i k) := by
    funext Φ
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dotProduct, Matrix.mulVec, testMatrix, Matrix.of_apply, sgdual_testFun_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hn : ∑ k, e k ^ 2 = 1 := by simpa [dotProduct, sq] using he
  rw [hrw, sgdual_vecMulVec (1 / 4) ℓ hℓ e j₀, hn, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
  refine iSup₂_le fun Φ hΦ => ?_
  obtain ⟨hL2, hfin, hnorm⟩ := H Φ j₀
  have hpair := sofrac_pairing_col f (fun x i ↦ Φ i j₀ (WithLp.toLp 2 x)) (fun i ↦ Φ i j₀)
    (fun _ _ => rfl)
  show ‖ℓ (fun i ↦ Φ i j₀)‖ₑ ≤ _
  rw [hℓdef]
  simp only
  rw [hpair, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ((hdual _ hL2 hfin).trans ?_)
  have hs : Real.sqrt (sobolevNormSq (1 / 4) Φ).toReal ≤ 1 := by
    rw [Real.sqrt_le_one]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hΦ
  calc B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x i ↦ Φ i j₀ (WithLp.toLp 2 x))
      ≤ B * (K * Real.sqrt (sobolevNormSq (1 / 4) Φ).toReal) := mul_le_mul_of_nonneg_left hnorm hB
    _ ≤ B * (K * 1) := by gcongr
    _ = K * B := by ring

end IntermittentField
