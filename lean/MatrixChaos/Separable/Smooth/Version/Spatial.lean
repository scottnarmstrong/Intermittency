module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Separable.Smooth.Version.MomentBounds
import MatrixChaos.Separable.Smooth.Version.BlockLimits
import MatrixChaos.Separable.Smooth.Version.Identification
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Brownian.Det.Basic

/-! # The spatially smooth version of separable chaos

All the coordinate jets share a full-measure event at each time. The
determinant identity holds across space on another full-measure event.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal ContDiff Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def coordinateWord {d : ℕ} : (n : ℕ) → (Fin n → Fin d) → List (Fin d) → List (Fin d)
  | 0, _, μ => μ
  | n + 1, a, μ => coordinateWord n (Fin.init a) (a (Fin.last n) :: μ)

private theorem iteratedFDeriv_eq_spatialJet {d : ℕ} {Y : List (Fin d) → Space d → ℝ}
    (hs : ∀ μ, ContDiff ℝ ∞ (Y μ))
    (hd : ∀ μ x i, fderiv ℝ (Y μ) x (EuclideanSpace.single i 1) = Y (i :: μ) x)
    (n : ℕ) (a : Fin n → Fin d) (μ : List (Fin d)) (x : Space d) :
    iteratedFDeriv ℝ n (Y μ) x (fun j => EuclideanSpace.single (a j) 1) = Y (coordinateWord n a μ) x := by
  induction n generalizing μ with
  | zero => exact iteratedFDeriv_zero_apply _
  | succ n ih =>
    rw [iteratedFDeriv_spatial_succ (hs μ),
      show (fun y => fderiv ℝ (Y μ) y (EuclideanSpace.single (a (Fin.last n)) 1)) =
        Y (a (Fin.last n) :: μ) from funext fun y => hd μ y _]
    exact ih (Fin.init a) (a (Fin.last n) :: μ)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Spatial smoothness, the almost sure deterministic determinant, and the forward
derivative moment bounds of the separable chaos. -/
theorem exists_sepChaos_spatialSmooth (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsJointVersion hX β E ∧
      (∀ t w i j, ContDiff ℝ ∞ fun x => E t w x i j) ∧
      (∀ t, ∀ᵐ w ∂P, ∀ x, (E t w x).det = Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)) ∧
      ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∀ T : ℝ≥0, ∀ i j, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ≤ T, ∀ x,
        eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => E t w y i j) x‖) (ENNReal.ofReal q) P ≤ C := by
  classical
  obtain ⟨Y, hYm, hYzero, hYmom, hYinc, hYdiff⟩ := exists_sepChaos_blockJets hk₀ hX β
  let I := List (Fin d) × Fin d × Fin d
  let next (e : Fin d) (p : I) : I := (e :: p.1, p.2)
  let q₀ : ℝ := d + 2
  have hq₀ : 2 ≤ q₀ := by dsimp [q₀]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hq₀d : (d : ℝ) < q₀ := by dsimp [q₀]; linarith
  have hZ (t : ℝ≥0) : ∃ Z : I → Space d → Ω → ℝ,
      (∀ p, Measurable (Function.uncurry fun w x => Z p x w)) ∧
      (∀ p x, Z p x =ᵐ[P] fun w => Y p.1 t x w p.2.1 p.2.2) ∧
      (∀ p w, ContDiff ℝ ∞ fun x => Z p x w) ∧
      ∀ p w x e, fderiv ℝ (fun y => Z p y w) x (EuclideanSpace.single e 1) = Z (next e p) x w := by
    refine exists_spatialSmoothJets next (fun p x w => Y p.1 t x w p.2.1 p.2.2)
      (fun p x => hYm p.1 t x p.2.1 p.2.2) (q := q₀) (by linarith) hq₀d ?_ ?_ ?_
    · intro p
      obtain ⟨C, hC, h⟩ := hYinc p.1 q₀ hq₀ t
      exact ⟨C, hC, fun x v => h t le_rfl x v p.2.1 p.2.2⟩
    · intro p
      obtain ⟨C, hC, h⟩ := hYinc p.1 2 le_rfl t
      refine ⟨C, hC, fun x v => ?_⟩
      simpa only [Real.rpow_two, sq_abs] using (h t le_rfl x v p.2.1 p.2.2).2
    · intro p e
      obtain ⟨C, hC, h⟩ := hYdiff p.1 e t
      exact ⟨C, hC, fun x r hr hr' => (h t le_rfl x r hr hr' p.2.1 p.2.2).2⟩
  choose Z hZm hZa hZs hZd using hZ
  let E (t : ℝ≥0) (w : Ω) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
    of fun i j => Z t ([], i, j) x w
  have hEm (t : ℝ≥0) : Measurable (Function.uncurry (E t)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hZm t ([], i, j)
  have hEa (t : ℝ≥0) (x : Space d) : (fun w => E t w x) =ᵐ[P] sepChaos hX β t x := by
    have he (i j : Fin d) := (hZa t ([], i, j) x).trans (hYzero t x i j)
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with w hw
    exact Matrix.ext hw
  refine ⟨E, ⟨hEm, hEa⟩, fun t w i j => hZs t ([], i, j) w, ?_, ?_⟩
  · intro t
    let D : ℝ := Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)
    obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense (Space d)
    let : Countable s := hs.to_subtype
    have hd' (x : Space d) : ∀ᵐ w ∂P, det (E t w x) = D := by
      obtain ⟨hG, hl⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne
        (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hX β x
      have h := Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1
      filter_upwards [hEa t x, h] with w he hdet
      rw [congrArg Matrix.det he, hl t]
      exact hdet
    filter_upwards [ae_all_iff.2 fun x : s => hd' x] with w hw
    have he : Continuous (E t w) := continuous_matrix fun i j => (hZs t ([], i, j) w).continuous
    exact fun x => (Set.EqOn.closure (fun y hy => hw ⟨y, hy⟩)
      he.matrix_det continuous_const) (hsd x)
  · intro n q hq T i j
    let p : ℝ := max 2 q
    have hp : 2 ≤ p := le_max_left _ _
    have hqp : q ≤ p := le_max_right _ _
    have hZb (μ : List (Fin d)) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ≤ T, ∀ x,
        eLpNorm (fun w => |Z t (μ, i, j) x w|) (ENNReal.ofReal q) P ≤ C := by
      obtain ⟨C, hC, hb⟩ := hYmom μ p hp T
      refine ⟨ENNReal.ofReal C ^ (1 / p), ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top, fun t ht x => ?_⟩
      obtain ⟨hi, hI⟩ := hb t ht x i j
      refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp)).trans ?_
      rw [eLpNorm_congr_ae ((hZa t (μ, i, j) x).mono fun w hw => congrArg abs hw)]
      exact eLpNorm_le_of_spatial_rpow_bound (by linarith)
        (by simpa only [Real.norm_eq_abs] using (hYm μ t x i j).aestronglyMeasurable.norm)
        (by simpa only [Real.norm_eq_abs, abs_abs] using hi)
        (by simpa only [Real.norm_eq_abs, abs_abs] using hI)
    choose C hC hbound using fun a : Fin n → Fin d => hZb (coordinateWord n a [])
    refine ⟨∑ a, C a, ENNReal.sum_lt_top.mpr fun a _ => hC a, fun t ht x => ?_⟩
    refine (eLpNorm_le_spatial_finsetSum (P := P) (s := Finset.univ)
      (f := fun w => ‖iteratedFDeriv ℝ n (fun y => E t w y i j) x‖)
      (g := fun a w => |Z t (coordinateWord n a [], i, j) x w|)
      (p := ENNReal.ofReal q) (by simpa using ENNReal.ofReal_le_ofReal hq)
      (measurable_norm_iteratedFDeriv_spatial (hZm t ([], i, j))
        (hZs t ([], i, j)) n x).aestronglyMeasurable ?_).trans
      (Finset.sum_le_sum fun a _ => hbound a t ht x)
    intro w
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_spatialMultilinear_le_sum _).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [E, Matrix.of_apply]
    rw [iteratedFDeriv_eq_spatialJet (Y := fun μ y => Z t (μ, i, j) y w)
      (fun μ => hZs t (μ, i, j) w) (fun μ y e => hZd t (μ, i, j) w y e) n a [] x]

end MatrixChaos.Smooth
