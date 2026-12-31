module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frob
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.matrixIntegral_leftBrownian
import MatrixChaos.Frozen.matrixIntegral_sepChaos_mul_transpose
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.symTracelessPart_skewPart_spec
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.Mart.Moments

/-! # The covariance of `E_u(x) - Id` paired with fixed matrices

For `𝖢 = Ĉ`, the two-point formula (e.sep.twopoint) shows that
`E[(A : (E_u(x) - Id)) (B : (E_u(y) - Id))]` is `d⁻¹ (e^{γ K_u(x - y)} - 1) A : B` up to the term
with `S_B`, which is bounded by the product of the entrywise `ℓ¹` norms of `A` and `B`.

Source: *Matrix multiplicative chaos*, `sections/10-pf-noise.tex:27`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {hY : IsSepNoise P Y (1 / 2) (1 / 2) k₀}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem noiseVar_ne_zero : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := by
  norm_num

/-- `E[E_u(x)] = Id`, entrywise, for a jointly measurable version. -/
private theorem noiseVar_mean (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hV : IsJointVersion hY β V)
    (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∫ ω, V u ω x i j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  obtain ⟨hG, hE⟩ := sepChaos_eq_leftBrownian hd (by norm_num) (by norm_num) noiseVar_ne_zero
    (hk.satisfiesK1 hd) (hk.apply_zero hd) hY β x
  have h := (matrixIntegral_leftBrownian hd (by norm_num) (by norm_num) noiseVar_ne_zero hG β
    u).2.1
  refine Eq.trans (integral_congr_ae ?_) (congrFun (congrFun h i) j)
  filter_upwards [hV.2 u x] with ω hω
  rw [hω, hE]

/-- The covariance of two entries of `E_u(x) - Id` and `E_u(y) - Id`. -/
private theorem noiseVar_entry (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hV : IsJointVersion hY β V)
    (u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    ∫ ω, (V u ω x - 1) i j * (V u ω y - 1) k l ∂P =
      (if j = l then if i = k then (Real.exp (β ^ 2 * kernelK k₀ u (x - y) 0) - 1) / d else 0
        else 0) +
      (Real.exp (β ^ 2 * muS d (1 / 2) (1 / 2) * kernelK k₀ u (x - y) 0) - 1) *
        symTracelessPart (Matrix.single j l (1 : ℝ)) i k := by
  have hK : kernelK k₀ u x y = kernelK k₀ u (x - y) 0 := by simp only [kernelK, sub_zero]
  have hx := fun i j => Separable.sepMart_memLp_entry hV u x i j
  have hy := fun i j => Separable.sepMart_memLp_entry hV u y i j
  have hxy : Integrable (fun ω => V u ω x i j * V u ω y k l) P := (hx i j).integrable_mul (hy k l)
  have h2 := (matrixIntegral_sepChaos_mul_transpose hd (by norm_num) (by norm_num)
    noiseVar_ne_zero (hk.satisfiesK1 hd) (hk.apply_zero hd) hY β u x y (Matrix.single j l 1)).2
  have htwo : ∫ ω, V u ω x i j * V u ω y k l ∂P =
      ∫ ω, (sepChaos hY β u x ω * Matrix.single j l (1 : ℝ) *
        (sepChaos hY β u y ω)ᵀ : Matrix (Fin d) (Fin d) ℝ) i k ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hV.2 u x, hV.2 u y] with ω h1 h3
    rw [← h1, ← h3, Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply]
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne (hbj := hb), zero_mul]
    · simp
  have h3 := congrFun (congrFun h2 i) k
  simp only [matrixIntegral, of_apply] at h3
  rw [← htwo, hK] at h3
  have hdec := congrFun (congrFun
    (symTracelessPart_skewPart_spec hd (Matrix.single j l (1 : ℝ))).1.1 i) k
  have hI : muI (1 / 2) (1 / 2) = 1 := by norm_num [muI]
  have hΩ : muOmega d (1 / 2) (1 / 2) = 0 := by simp [muOmega]
  have htr : (Matrix.single j l (1 : ℝ)).trace = if j = l then 1 else 0 := by
    split_ifs with h
    · rw [h, Matrix.trace_single_eq_same]
    · exact Matrix.trace_single_eq_of_ne _ _ _ h
  have hsingle : Matrix.single j l (1 : ℝ) i k =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
    simp only [Matrix.single_apply, one_apply, mul_ite, mul_one, mul_zero, ite_and,
      eq_comm (a := j), eq_comm (a := l)]
    split_ifs <;> rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hI, hΩ, htr, mul_one, mul_zero,
    zero_mul, Real.exp_zero, one_mul] at h3 hdec
  have hexpand : ∫ ω, (V u ω x - 1) i j * (V u ω y - 1) k l ∂P =
      ∫ ω, V u ω x i j * V u ω y k l ∂P -
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
    have ha := (hx i j).integrable one_le_two
    have hb := (hy k l).integrable one_le_two
    have e : (fun ω => (V u ω x - 1) i j * (V u ω y - 1) k l) = fun ω =>
        V u ω x i j * V u ω y k l - V u ω x i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l -
          (1 : Matrix (Fin d) (Fin d) ℝ) i j * V u ω y k l +
          (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
      funext ω
      simp only [Matrix.sub_apply]
      ring
    rw [e, integral_add ((hxy.sub' (ha.mul_const _)).sub' (hb.const_mul _)) (integrable_const _),
      integral_sub (hxy.sub' (ha.mul_const _)) (hb.const_mul _),
      integral_sub hxy (ha.mul_const _), integral_mul_const, integral_const_mul,
      noiseVar_mean hd hk hV u x i j, noiseVar_mean hd hk hV u y k l, integral_const,
      probReal_univ, one_smul]
    ring
  rw [hexpand, h3, ← hsingle]
  rw [hdec, Matrix.one_apply]
  split_ifs <;> ring

private theorem noiseVar_abs_symTraceless_le (hd : 2 ≤ d) (i j k l : Fin d) :
    |symTracelessPart (Matrix.single j l (1 : ℝ)) i k| ≤ 1 := by
  have h01 : ∀ a b : Fin d, 0 ≤ Matrix.single j l (1 : ℝ) a b ∧
      Matrix.single j l (1 : ℝ) a b ≤ 1 := fun a b => by
    rw [Matrix.single_apply]
    split_ifs <;> norm_num
  have hc0 : 0 ≤ (Matrix.single j l (1 : ℝ)).trace / d * (1 : Matrix (Fin d) (Fin d) ℝ) i k ∧
      (Matrix.single j l (1 : ℝ)).trace / d * (1 : Matrix (Fin d) (Fin d) ℝ) i k ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have htr : 0 ≤ (Matrix.single j l (1 : ℝ)).trace ∧ (Matrix.single j l (1 : ℝ)).trace ≤ 1 := by
      by_cases h : j = l
      · rw [h, Matrix.trace_single_eq_same]
        norm_num
      · rw [Matrix.trace_single_eq_of_ne _ _ _ h]
        norm_num
    have hq : (Matrix.single j l (1 : ℝ)).trace / d ≤ 1 :=
      (div_le_one (zero_lt_one.trans_le hd1)).2 (htr.2.trans hd1)
    have hq0 : 0 ≤ (Matrix.single j l (1 : ℝ)).trace / d := div_nonneg htr.1 (Nat.cast_nonneg d)
    rw [Matrix.one_apply]
    split_ifs
    · rw [mul_one]
      exact ⟨hq0, hq⟩
    · simp
  rw [symTracelessPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, smul_eq_mul, abs_le]
  constructor <;> linarith [(h01 i k).1, (h01 i k).2, (h01 k i).1, (h01 k i).2, hc0.1, hc0.2]

/-- `E[(A : (E_u(x) - Id)) (B : (E_u(y) - Id))]` differs from
`d⁻¹ (e^{γ K_u(x - y)} - 1) A : B` by at most the product of the `ℓ¹` norms of `A` and `B`. -/
theorem noiseVar_cov (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hV : IsJointVersion hY β V)
    (u : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (A B : Matrix (Fin d) (Fin d) ℝ) :
    |∫ ω, frob A (V u ω x - 1) * frob B (V u ω y - 1) ∂P -
        (Real.exp (β ^ 2 * kernelK k₀ u (x - y) 0) - 1) / d * frob A B| ≤
      (∑ i, ∑ j, |A i j|) * ∑ k, ∑ l, |B k l| := by
  set κ := kernelK k₀ u (x - y) 0 with hκ
  set S := fun i j k l : Fin d => symTracelessPart (Matrix.single j l (1 : ℝ)) i k with hS
  have hm : ∀ z : EuclideanSpace ℝ (Fin d), ∀ i j,
      MemLp (fun ω => (V u ω z - 1) i j) 2 P := fun z i j =>
    (Separable.sepMart_memLp_entry hV u z i j).sub
      (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
  have hint : ∀ i j k l, Integrable
      (fun ω => A i j * B k l * ((V u ω x - 1) i j * (V u ω y - 1) k l)) P := fun i j k l =>
    ((hm x i j).integrable_mul (hm y k l)).const_mul _
  have hsum : ∫ ω, frob A (V u ω x - 1) * frob B (V u ω y - 1) ∂P =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * ∫ ω, (V u ω x - 1) i j * (V u ω y - 1) k l ∂P := by
    have e : ∀ ω, frob A (V u ω x - 1) * frob B (V u ω y - 1) =
        ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * ((V u ω x - 1) i j * (V u ω y - 1) k l) := by
      intro ω
      simp only [frob_eq_sum_entries, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint i j k l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hint i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint i j k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint i j k l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  have hmain : ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l *
      (if j = l then if i = k then (Real.exp (β ^ 2 * κ) - 1) / d else 0 else 0) =
      (Real.exp (β ^ 2 * κ) - 1) / d * frob A B := by
    rw [frob_eq_sum_entries, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hrem : ∫ ω, frob A (V u ω x - 1) * frob B (V u ω y - 1) ∂P -
      (Real.exp (β ^ 2 * κ) - 1) / d * frob A B =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l *
        ((Real.exp (β ^ 2 * muS d (1 / 2) (1 / 2) * κ) - 1) * S i j k l) := by
    rw [hsum, ← hmain]
    simp only [noiseVar_entry hd hk hV u x y, ← hκ, mul_add, Finset.sum_add_distrib, hS]
    ring
  have hexp : |Real.exp (β ^ 2 * muS d (1 / 2) (1 / 2) * κ) - 1| ≤ 1 := by
    have hμ : muS d (1 / 2) (1 / 2) ≤ 0 := by
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : (0 : ℝ) < d - 1 := by linarith
      have h3 : (0 : ℝ) < d + 2 := by linarith
      rw [muS, sub_nonpos, div_le_div_iff₀ (mul_pos h1 h3) h1]
      nlinarith
    have hκ0 : 0 ≤ κ := intervalIntegral.integral_nonneg u.coe_nonneg fun _ _ =>
      Kernel.k2_nonneg hk _
    have hle : Real.exp (β ^ 2 * muS d (1 / 2) (1 / 2) * κ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hμ) hκ0)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact sub_le_self _ (Real.exp_pos _).le
  rw [hrem, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  rw [abs_mul]
  exact (mul_le_mul hexp (noiseVar_abs_symTraceless_le hd i j k l) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

end MatrixChaos.Noise
