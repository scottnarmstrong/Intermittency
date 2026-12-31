module

public import AZCondensed.Fresh.AppShell.Average
public import AZCondensed.Defs.Interface.FreshTensorAt
import AZCondensed.Fresh.ShellSums.Independent
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Fresh.AppShell.NormMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Data.Int.Interval

/-! Independent-sum estimate and diffusivity normalization for fresh-field averages. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem shell_tensor_average_neg (z : Vec d) (m : ℤ) (j : ShellField d)
    {U : Set (Vec d)} (hUQ : U ⊆ cube z m) :
    volumeAverageMat U (oneShellTensor z m (ShellField.negate j)) =
      -volumeAverageMat U (oneShellTensor z m j) := by
  ext i l
  let D := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single l 1)))
  have he : (fun y ↦ oneShellTensor z m (ShellField.negate j) y i l) =ᵐ[volume.restrict U]
      fun y ↦ -oneShellTensor z m j y i l := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUQ (Lp.coeFn_neg D)] with y hy
    simp only [one_shell_tensor_entry, one_shell_solution_negate, map_neg, D] at *
    rw [hy, Pi.neg_apply, Pi.neg_apply]
  change (volume U).toReal⁻¹ * (∫ y in U, oneShellTensor z m (ShellField.negate j) y i l) =
    -((volume U).toReal⁻¹ * (∫ y in U, oneShellTensor z m j y i l))
  rw [integral_congr_ae he, integral_neg, mul_neg]

private theorem shell_tensor_average_sum (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (w : ℤ → ShellField d) {U : Set (Vec d)} (hUQ : U ⊆ cube z m)
    (he : freshTensor M z m g w =ᵐ[volume.restrict (cube z m)]
      fun y ↦ (sigmaBar M (m - g))⁻¹ • ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (w k) y) :
    volumeAverageMat U (freshTensor M z m g w) =
      (sigmaBar M (m - g))⁻¹ • ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m,
        volumeAverageMat U (oneShellTensor z m (w k)) := by
  ext i l
  let s := Finset.Ioc (m - (g : ℤ)) m
  let a := (sigmaBar M (m - g))⁻¹
  let Q := cube z m
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  have hi (k : ℤ) : IntegrableOn (fun y ↦ oneShellTensor z m (w k) y i l) U := by
    have H := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution z m (w k) (Pi.single l 1)))))
    have hiQ : IntegrableOn (fun y ↦ oneShellTensor z m (w k) y i l) Q := H.integrable one_le_two
    exact hiQ.mono_set hUQ
  have hf : (fun y ↦ freshTensor M z m g w y i l) =ᵐ[volume.restrict U]
      fun y ↦ a * ∑ k ∈ s, oneShellTensor z m (w k) y i l := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUQ he] with y hy
    simpa only [s, a, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using congrFun (congrFun hy i) l
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [volumeAverageMat, volumeAverage]
  rw [integral_congr_ae hf, integral_const_mul, integral_finsetSum _ (fun k _ ↦ hi k), mul_left_comm,
    Finset.mul_sum]

private theorem fresh_shell_sum_scale (γ : ℝ) (hγ : 0 ≤ γ) (m : ℤ) (g : ℕ) :
    Real.sqrt (∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, (3 : ℝ) ^ (2 * γ * k)) ≤
      Real.sqrt g * (3 : ℝ) ^ (γ * (m : ℝ)) := by
  have hsum : ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, (3 : ℝ) ^ (2 * γ * k) ≤
      (g : ℝ) * (3 : ℝ) ^ (2 * γ * (m : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (3 : ℝ) ^ (2 * γ * (m : ℝ))) fun k hk ↦ ?_).trans_eq ?_
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Ioc.1 hk).2) (by positivity))
    · simp [Int.card_Ioc]
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg g), Real.sqrt_eq_rpow ((3 : ℝ) ^ (2 * γ * (m : ℝ))),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2
  ring

/-- Equation (4.20). The spatial average of the fresh field has the independent-shell moment bound
and its normalized form, conditional on the finite-shell representation. -/
theorem eLpNorm_average_fresh_tensor_le_of_inputs
    (fresh_tensor_eq_sum_one_shell_tensor :
      ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
        (fun x ↦ (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
      Continuous (freshTensorAt M z m g ω) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
      (∀ x : cube z m, freshTensorAt M z m g ω x =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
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
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, 1, 1 / 4, one_pos, one_pos, by norm_num, le_rfl,
      fun γ hγ hγ₀ M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨_, _, hσ⟩ := sigmaBar_approximation d hd
  obtain ⟨_, γ₀, _, hγ₀, hγ₀4, hσ⟩ := hσ cstar hcstar.1 hcstar.2
  obtain ⟨A, hA, havg⟩ := one_shell_tensor_volume_average_moment (d := d)
  obtain ⟨K, hK, hsum⟩ := AZCondensed.Fresh.ShellSums.exists_integral_matrixOperatorNorm_sum_rpow_le d
  let C := K * A
  let N := (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ))
  have hN : 0 < N := mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _)
  refine ⟨C, C * N, γ₀, mul_pos hK hA, mul_pos (mul_pos hK hA) hN, hγ₀, hγ₀4, ?_⟩
  intro γ hγ hγ₀ M hM hR z m g U hU hUQ hv hx q hq L B
  classical
  let μ := M.P.toMeasure
  let S := Finset.Ioc L m
  let I := {k : ℤ // k ∈ S}
  let σ := (sigmaBar M L)⁻¹
  have hσ₀ : 0 < σ := inv_pos.2 (Annealed.sigmaBar_characterization M L).1
  let F (j : ShellField d) := volumeAverageMat U (oneShellTensor z m j)
  let X (k : I) (w : ℤ → ShellField d) := F (w k.1)
  let Y (w : ℤ → ShellField d) := ∑ k : I, X k w
  let b (k : I) := A * (3 : ℝ) ^ (γ * (k.1 : ℝ))
  have hXm (k : I) (r : ℝ) (hr : 1 ≤ r) := havg γ cstar M hM hR z m k.1 (Finset.mem_Ioc.1 k.2).2 U hU hUQ hv hx r hr
  have hF : Measurable F := (havg γ cstar M hM hR z m m le_rfl U hU hUQ hv hx 1 le_rfl).1
  have hind : iIndepFun X μ := (M.shellPrefix.independent.precomp (g := Subtype.val) Subtype.val_injective).comp
    (fun _ : I ↦ F) (fun _ ↦ hF)
  have hsym (k : I) : IdentDistrib (X k) (fun w ↦ -X k w) μ μ := by
    have hm : Measurable (X k) := hF.comp (ShellField.measurable_shellCoordinate k.1)
    have he : X k ∘ ShellField.negateSequence = fun w ↦ -X k w := funext fun w ↦
      shell_tensor_average_neg z m (w k.1) hUQ
    have hn : Measurable (fun w : ℤ → ShellField d ↦ -X k w) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro l
      exact ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hm)).neg
    refine ⟨hm.aemeasurable, hn.aemeasurable, ?_⟩
    rw [← he, ← Measure.map_map hm ShellField.measurable_negateSequence,
      show Measure.map ShellField.negateSequence μ = μ from congrArg ProbabilityMeasure.toMeasure M.J3.negation]
  have hrpow (k : I) (r : ℝ) (hr : 1 ≤ r) :
      Integrable (fun w ↦ matrixOperatorNorm (X k w) ^ r) μ ∧
        (∫ w, matrixOperatorNorm (X k w) ^ r ∂μ) ^ (1 / r) ≤ b k * Real.sqrt r := by
    have he := (hXm k r hr).2
    have hm : AEStronglyMeasurable (fun w ↦ matrixOperatorNorm (X k w)) μ :=
      (ShellField.continuous_matrixOperatorNorm.measurable.comp
        (hF.comp (ShellField.measurable_shellCoordinate k.1))).aestronglyMeasurable
    have hi : MemLp (fun w ↦ matrixOperatorNorm (X k w)) (ENNReal.ofReal r) μ :=
      he.trans_lt ENNReal.ofReal_lt_top
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hp : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    refine ⟨?_, ?_⟩
    · simpa only [ENNReal.toReal_ofReal hr0.le, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] using
        hi.integrable_norm_rpow hp ENNReal.ofReal_ne_top
    · have hLp : lpNorm (fun w ↦ matrixOperatorNorm (X k w)) (ENNReal.ofReal r) μ ≤
          A * Real.sqrt r * (3 : ℝ) ^ (γ * (k.1 : ℝ)) := by
        rw [← ofReal_lpNorm hi] at he
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he
      rw [lpNorm_eq_integral_norm_rpow_toReal hp ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hr0.le,
        ← one_div] at hLp
      simpa only [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), b, mul_right_comm A] using hLp
  obtain ⟨hYi, hYb⟩ := hsum X b hind hsym hrpow q hq
  have hYm : Measurable Y := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    simp only [Y, Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ (measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp (hF.comp (ShellField.measurable_shellCoordinate k.1)))
  have hYnorm : AEStronglyMeasurable (fun w ↦ matrixOperatorNorm (Y w)) μ :=
    (ShellField.continuous_matrixOperatorNorm.measurable.comp hYm).aestronglyMeasurable
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hYlip : MemLp (fun w ↦ matrixOperatorNorm (Y w)) (ENNReal.ofReal q) μ :=
    (integrable_norm_rpow_iff hYnorm hp ENNReal.ofReal_ne_top).1 (by
      simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] using hYi)
  have hYlp : eLpNorm (fun w ↦ matrixOperatorNorm (Y w)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (K * Real.sqrt q * Real.sqrt (∑ k : I, b k ^ 2)) := by
    rw [← ofReal_lpNorm hYlip, lpNorm_eq_integral_norm_rpow_toReal hp ENNReal.ofReal_ne_top hYnorm,
      ENNReal.toReal_ofReal hq0.le, ← one_div]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Y, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] using hYb)
  have hEq (w : ℤ → ShellField d) : volumeAverageMat U (freshTensor M z m g w) = σ • Y w := by
    rw [shell_tensor_average_sum M z m g w hUQ (fresh_tensor_eq_sum_one_shell_tensor M z m g w).1]
    exact congrArg (σ • ·) (Finset.sum_coe_sort S (fun k : ℤ ↦ F (w k))).symm
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := inferInstanceAs
    (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hEq]
    exact ((continuous_const_smul σ : Continuous (fun A : Mat d ↦ σ • A)).measurable.comp hYm).aestronglyMeasurable
  · simp_rw [hEq, shell_matrix_operator_smul, abs_of_pos hσ₀]
    change eLpNorm (σ • (fun w ↦ matrixOperatorNorm (Y w))) (ENNReal.ofReal q) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hσ₀.le]
    refine (mul_le_mul_right hYlp _).trans_eq ?_
    have hb : ∑ k : I, b k ^ 2 = A ^ 2 * ∑ k ∈ S, (3 : ℝ) ^ (2 * γ * k) := by
      rw [← Finset.sum_coe_sort S (fun k : ℤ ↦ (3 : ℝ) ^ (2 * γ * k)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have he : ((3 : ℝ) ^ (γ * (k.1 : ℝ))) ^ (2 : ℕ) = (3 : ℝ) ^ (2 * γ * k.1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num only [Nat.cast_ofNat]
        congr 1
        ring
      rw [show b k = _ from rfl, mul_pow, he]
    rw [← ENNReal.ofReal_mul hσ₀.le, hb, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le]
    congr 1
    dsimp only [B, C, σ, S]
    ring
  · have hS := fresh_shell_sum_scale γ hγ.le m g
    have hσL : σ * (3 : ℝ) ^ (γ * (L : ℝ)) ≤ N * Real.sqrt γ := (hσ γ hγ hγ₀ M hM hR L).2.2
    have hm : (3 : ℝ) ^ (γ * (m : ℝ)) = (3 : ℝ) ^ (γ * (L : ℝ)) * (3 : ℝ) ^ (γ * (g : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      dsimp only [L]
      push_cast
      ring
    dsimp only [B]
    calc
      _ ≤ C * Real.sqrt q * σ * (Real.sqrt g * (3 : ℝ) ^ (γ * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hS (by dsimp [C]; positivity)
      _ = C * Real.sqrt q * Real.sqrt g * (3 : ℝ) ^ (γ * (g : ℝ)) *
          (σ * (3 : ℝ) ^ (γ * (L : ℝ))) := by rw [hm]; ring
      _ ≤ C * Real.sqrt q * Real.sqrt g * (3 : ℝ) ^ (γ * (g : ℝ)) * (N * Real.sqrt γ) :=
        mul_le_mul_of_nonneg_left hσL (by dsimp [C]; positivity)
      _ = _ := by rw [Real.sqrt_mul (mul_nonneg (zero_le_one.trans hq) hγ.le),
        Real.sqrt_mul (zero_le_one.trans hq)]; ring

end AZCondensed
