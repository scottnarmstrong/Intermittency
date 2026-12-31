module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Tensor.Algebra.Contract

/-! # Moments of the dyadic Euler limits of matrix Brownian motion

For any `L²` limit `L` of the dyadic Euler products of `β G` on `[0, T]`, where `G` is a Brownian
motion on `sl(d)` with covariance `𝖢`: `E L = Id`, `E[L Lᵗ] = e^{β²c(𝖢)T} Id` and
`E|L|_F^q ≤ d^{q/2} e^{q(q-1)β²c(𝖢)T/2}` for `q ≥ 2` (`sections/06-pf-brownian.tex:12`). The
transpose of `𝐅_T` is such a limit for the driver `Gᵗ` (`sections/01-statements.tex:94`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Mean and second moment of a dyadic Euler limit: `E L = Id` and
`E[L Lᵗ] = e^{β²c(𝖢)T} Id`. -/
theorem IsSlBrownian.matrixIntegral_dyadicLimit (hG : IsSlBrownian P G σS2 σΩ2) (hd : 2 ≤ d)
    (β : ℝ) (T : ℝ≥0)
    (hL : TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L) :
    (∀ i j, Integrable (fun ω => L ω i j) P) ∧ matrixIntegral P L = 1 ∧
      (∀ i j, Integrable (fun ω => (L ω * (L ω)ᵀ) i j) P) ∧
      matrixIntegral P (fun ω => L ω * (L ω)ᵀ) =
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  -- the dyadic uniform partitions, replaced by `[0]` on the degenerate interval
  let π : ℕ → List ℝ≥0 := fun n => if T = 0 then [0] else uniformPartition T (2 ^ n)
  have hπ : ∀ n, IsPartition T (π n) := fun n => by
    by_cases hT : T = 0
    · simp only [π, hT]
      exact ⟨rfl, rfl, by simp⟩
    · simp only [π, ite_eq_right hT]
      exact isPartition_uniformPartition (pos_iff_ne_zero.2 hT) (by positivity)
  have hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) := by
    by_cases hT : T = 0
    · simp [π, hT]
    · simpa only [π, ite_eq_right hT] using EulerL2.tendsto_mesh_uniformPartition
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)) T
  have hL' : TendstoInL2 P (fun n => eulerProd (fun t ω => β • G t ω) (π n)) atTop L := by
    have e : ∀ n, eulerProd (fun t ω => β • G t ω) (π n) = eulerProduct G β T (2 ^ n) := by
      intro n
      rw [eulerProduct_eq_eulerProd]
      by_cases hT : T = 0
      · funext ω
        simp [π, hT]
      · simp only [π, ite_eq_right hT]
    simpa only [e] using hL
  have h₁ := (hG.isEulerDriver β T).matrixIntegral_limit (.of_forall hπ) hL'
  have h₂ := hG.matrixIntegral_limit_mul_transpose hd β (.of_forall hπ) hmesh hL'
  exact ⟨h₁.1, h₁.2.1, h₂⟩

/-- `E|ΔB Z|_F² = β²c(𝖢)(b - a)|Z|_F²` for the increment `ΔB` of `β G` over `[a, b]` and a
deterministic matrix `Z`. -/
theorem IsSlBrownian.integral_frobNorm_sq_increment_mul (hG : IsSlBrownian P G σS2 σΩ2)
    (hd : 2 ≤ d) (β : ℝ) {a b : ℝ≥0} (hab : a ≤ b) (Z : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, frobNorm ((β • G b ω - β • G a ω) * Z) ^ 2 ∂P =
      β ^ 2 * tensorC σS2 σΩ2 * ((b : ℝ) - a) * frobNorm Z ^ 2 := by
  have h := hG.isEulerDriver β b
  let D : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => β • G b ω - β • G a ω
  have hD : ∀ i k, MemLp (fun ω => D ω i k) 2 P := fun i k =>
    h.memLp_increment hab le_rfl i k ENNReal.ofNat_ne_top
  have hcov : ∀ i k l, ∫ ω, D ω i k * D ω i l ∂P =
      ((b : ℝ) - a) * (β ^ 2 * isoTensor d σS2 σΩ2 i k i l) := fun i k l => by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      h.integral_increment_mul hab le_rfl i k i l
  have hint : ∀ i j k l, Integrable (fun ω => D ω i k * D ω i l * (Z k j * Z l j)) P :=
    fun i j k l => ((hD i k).integrable_mul (hD i l)).mul_const _
  have hexp : ∀ ω, frobNorm (D ω * Z) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, D ω i k * D ω i l * (Z k j * Z l j) := fun ω => by
    rw [frobNorm_sq_eq_sum_entries]
    simp only [Matrix.mul_apply, pow_two, Finset.sum_mul_sum, mul_mul_mul_comm]
  have hrow : ∀ j, ∫ ω, ∑ i, ∑ k, ∑ l, D ω i k * D ω i l * (Z k j * Z l j) ∂P =
      β ^ 2 * tensorC σS2 σΩ2 * ((b : ℝ) - a) * ∑ k, Z k j ^ 2 := fun j => by
    calc _ = ∑ i, ∑ k, ∑ l,
          ((b : ℝ) - a) * (β ^ 2 * isoTensor d σS2 σΩ2 i k i l) * (Z k j * Z l j) := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            integrable_finsetSum _ fun l _ => hint i j k l]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint i j k l]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum _ fun l _ => hint i j k l]
          exact Finset.sum_congr rfl fun l _ => by rw [integral_mul_const, hcov]
      _ = ∑ k, ∑ l, (((b : ℝ) - a) * β ^ 2 * (Z k j * Z l j)) *
            ∑ i, isoTensor d σS2 σΩ2 i k i l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          simp only [Tensor.sum_isoTensor_ijil hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  change ∫ ω, frobNorm (D ω * Z) ^ 2 ∂P = _
  simp_rw [hexp]
  have hswap : ∀ ω, ∑ i, ∑ j, ∑ k, ∑ l, D ω i k * D ω i l * (Z k j * Z l j) =
      ∑ j, ∑ i, ∑ k, ∑ l, D ω i k * D ω i l * (Z k j * Z l j) := fun ω => Finset.sum_comm
  simp_rw [hswap]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint i j k l]
  simp_rw [hrow]
  rw [← Finset.mul_sum, frobNorm_sq_eq_sum_entries Z, Finset.sum_comm]

/-- Higher moments of a dyadic Euler limit:
`E|L|_F^q ≤ d^{q/2} e^{q(q-1)β²c(𝖢)T/2}` for `q ≥ 2`. -/
theorem IsSlBrownian.integral_frobNorm_rpow_dyadicLimit_le (hG : IsSlBrownian P G σS2 σΩ2)
    (hd : 2 ≤ d) (β : ℝ) (T : ℝ≥0) {q : ℝ} (hq : 2 ≤ q)
    (hL : TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L) :
    Integrable (fun ω => frobNorm (L ω) ^ q) P ∧
      ∫ ω, frobNorm (L ω) ^ q ∂P ≤
        (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * (β ^ 2 * tensorC σS2 σΩ2) * T) := by
  have hκ : 0 ≤ β ^ 2 * tensorC σS2 σΩ2 := by
    have h := hG.integral_frobNorm_sq_increment_mul hd β (zero_le : (0 : ℝ≥0) ≤ 1) 1
    rw [frobNorm_one_eq, Real.sq_sqrt (Nat.cast_nonneg d), NNReal.coe_one, NNReal.coe_zero,
      sub_zero, mul_one] at h
    exact nonneg_of_mul_nonneg_left (h ▸ integral_nonneg fun _ => sq_nonneg _)
      (by exact_mod_cast (zero_lt_two.trans_le hd))
  refine (hG.isEulerDriver β T).integral_frobNorm_rpow_limit_le hq hκ
    (fun a b hab _ Z => (hG.integral_frobNorm_sq_increment_mul hd β hab Z).le) ?_
  simpa only [eulerProduct_eq_eulerProd] using hL

/-- The transpose of `𝐅_T` is the `L²` limit of the dyadic Euler products of the transposed
driver `Gᵗ`, with coupling `1`. -/
theorem tendstoInL2_eulerProduct_transpose_brownianSL [IsProbabilityMeasure P]
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => eulerProduct (fun t ω => (G t ω)ᵀ) 1 T (2 ^ n)) atTop
      (fun ω => (brownianSL hG T ω)ᵀ) := by
  have h := (brownianSL_spec hG T).1
  refine ⟨fun i j => h.1 j i, fun i j => (h.2 j i).congr fun n => ?_⟩
  refine congrArg (fun f => eLpNorm f 2 P) (funext fun ω => ?_)
  simp only [← transpose_eulerProductRight, Matrix.transpose_apply]

end MatrixChaos
