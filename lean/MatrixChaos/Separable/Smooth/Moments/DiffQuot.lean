module

public import MatrixChaos.Separable.Smooth.Drivers.Block
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Separable.Smooth.Moments.Support
import MatrixChaos.Separable.Smooth.Moments.Difference
import MatrixChaos.Separable.Smooth.Moments.EulerTaylor
import MatrixChaos.Separable.Smooth.Drivers.Increments
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The uniform difference-quotient error at the Euler limit -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Smooth

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem taylor_normalize {q h : ℝ} (hh : h ≠ 0) {U V Z : Matrix (Fin n) (Fin n) ℝ} :
    frobNorm (h⁻¹ • (V - U) - Z) ^ q = |h| ^ (-q) * frobNorm (V - U - h • Z) ^ q := by
  have he : h⁻¹ • (V - U) - Z = h⁻¹ • (V - U - h • Z) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [he, frobNorm_smul_eq, Real.mul_rpow (abs_nonneg _) (frobNorm_nonneg _), abs_inv,
    Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]

private theorem lowerBlock_euler_tendstoInL2 {B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ≥0} {L : Ω → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    (hL : TendstoInL2 P (fun m : ℕ => eulerProd (blockDriver B B')
      (uniformPartition t (2 ^ m))) atTop L) :
    TendstoInL2 P (fun m : ℕ => eulerProdDeriv B B' (uniformPartition t (2 ^ m))) atTop
      (fun ω => Matrix.of fun i j => L ω (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j))) := by
  refine ⟨fun i j => hL.1 _ _, fun i j => ?_⟩
  have he (m : ℕ) (ω : Ω) :
      eulerProd (blockDriver B B') (uniformPartition t (2 ^ m)) ω
          (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) =
        eulerProdDeriv B B' (uniformPartition t (2 ^ m)) ω i j := by
    rw [eulerProd_block_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁]
  simpa only [he, Matrix.of_apply] using hL.2 (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j))

section

variable (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hm : ∀ μ t x, Measurable fun ω => Xd μ t ω x)
    (hc : ∀ μ ω x, Continuous fun t => Xd μ t ω x)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (hder : ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
        h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
      (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x))
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (e : Fin d)

include hk₀ hm hc hg hcen hcov hder in
/-- The spatial difference quotient of the dyadic Euler limit approximates the lower-left
block of the differentiated driver limit, with a uniform order-`|h|^q` moment error. -/
theorem integral_frobNorm_rpow_blockLimit_diffQuot_sub_le {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t ≤ T →
      ∀ (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
        (h : ℝ), h ≠ 0 → |h| ≤ 1 →
      ∀ (Y Yh : Ω → Matrix (Fin n) (Fin n) ℝ)
        (L : Ω → Matrix (Fin (n + n)) (Fin (n + n)) ℝ),
      TendstoInL2 P (fun m : ℕ => eulerProd (derivDriver Xd c μ k l x)
        (uniformPartition t (2 ^ m))) atTop Y →
      TendstoInL2 P (fun m : ℕ => eulerProd (derivDriver Xd c μ k l
        (Matrix.of fun i j => x i j + h • EuclideanSpace.single e 1))
        (uniformPartition t (2 ^ m))) atTop Yh →
      TendstoInL2 P (fun m : ℕ => eulerProd
        (blockDriver (derivDriver Xd c μ k l x)
          (derivDriver Xd c (Matrix.of fun i j => μ i j + Pi.single e 1) k l x))
        (uniformPartition t (2 ^ m))) atTop L →
      Integrable (fun ω => frobNorm (h⁻¹ • (Yh ω - Y ω) -
        Matrix.of (fun i j => L ω (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)))) ^ q) P ∧
      (∫ ω, frobNorm (h⁻¹ • (Yh ω - Y ω) -
        Matrix.of (fun i j => L ω (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)))) ^ q ∂P) ≤
        C * |h| ^ q := by
  classical
  have := hg.isProbabilityMeasure
  have hq0 : 0 < q := by linarith
  let μ' := Matrix.of fun i j => μ i j + Pi.single e 1
  obtain ⟨C₀, hB⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov c μ k l T
  obtain ⟨C₁, hB'⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov c μ' k l T
  obtain ⟨C₂, hblk⟩ := isEulerDriver_block hk₀ hm hc hg hcen hcov c μ k l e T
  obtain ⟨J, hJ, hdiff⟩ :=
    integral_frobNorm_rpow_eulerProd_spatial_sub_le hk₀ hm hc hg hcen hcov hder c μ k l hq T
  choose D hD hvar using fun p : Fin n × Fin n =>
    exists_integral_derivFields_space_sub_sq_le hk₀ hg hcov hder (μ p.1 p.2) e T
  let K := (∑ p : Fin n × Fin n, c p.1 p.2 ^ 2 * D p) + max (max C₀ C₁) 0
  have hsK : 0 ≤ ∑ p : Fin n × Fin n, c p.1 p.2 ^ 2 * D p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (hD p)
  have hK : 0 ≤ K := add_nonneg hsK (le_max_right _ _)
  have hK₀ : C₀ ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_left hsK))
  have hK₁ : C₁ ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_left hsK))
  obtain ⟨C, hC, hTaylor⟩ := integral_frobNorm_rpow_eulerProd_taylor_le (P := P) (n := n) hq T K J hK hJ
  refine ⟨C, hC, fun t ht x h hh _ Y Yh L hY hYh hL => ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := h • EuclideanSpace.single e 1
  let xh := Matrix.of fun i j => x i j + v
  let μs : Fin 3 → Matrix (Fin n) (Fin n) (Fin d → ℕ) := fun a => if a = 2 then μ' else μ
  let xs : Fin 3 → Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)) := fun a =>
    if a = 1 then xh else x
  let B := fun a : Fin 3 => derivDriver Xd c (μs a) k l (xs a)
  let Sig := fun a : Fin 3 => derivDriverDensity k₀ σS2 σΩ2 c (μs a) k l (xs a)
  have hBs (a) : IsEulerDriver P T K (B a) (Sig a) := by
    fin_cases a
    · exact { hB x with sig_bound := fun s hs i j i' j' =>
        ((hB x).sig_bound s hs i j i' j').trans hK₀ }
    · exact { hB xh with sig_bound := fun s hs i j i' j' =>
        ((hB xh).sig_bound s hs i j i' j').trans hK₀ }
    · exact { hB' x with sig_bound := fun s hs i j i' j' =>
        ((hB' x).sig_bound s hs i j i' j').trans hK₁ }
  obtain ⟨hg', hind⟩ := gaussian_indepIncrements_derivDrivers hg hcen hcov c μs k l xs
  have hR (s u : ℝ≥0) (hsu : s ≤ u) (hu : u ≤ T) (i j : Fin n) :
      (∫ ω, (((B 1 u ω - B 1 s ω) - (B 0 u ω - B 0 s ω) -
        h • (B 2 u ω - B 2 s ω)) i j) ^ 2 ∂P) ≤ K * h ^ 4 * (u - s) := by
    have he (ω : Ω) : (((B 1 u ω - B 1 s ω) - (B 0 u ω - B 0 s ω) -
        h • (B 2 u ω - B 2 s ω)) i j) ^ 2 =
        c i j ^ 2 * (((Xd (μ i j) u ω (x i j + v) (k i j) (l i j) -
          Xd (μ i j) s ω (x i j + v) (k i j) (l i j)) -
        (Xd (μ i j) u ω (x i j) (k i j) (l i j) -
          Xd (μ i j) s ω (x i j) (k i j) (l i j))) -
        h * (Xd (μ i j + Pi.single e 1) u ω (x i j) (k i j) (l i j) -
          Xd (μ i j + Pi.single e 1) s ω (x i j) (k i j) (l i j))) ^ 2 := by
      simp only [B, μs, xs, xh, μ', derivDriver, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      norm_num
      ring
    simp_rw [he, integral_const_mul]
    calc
      _ ≤ c i j ^ 2 * (D (i, j) * h ^ 4 * ((u : ℝ) - s)) :=
        mul_le_mul_of_nonneg_left ((hvar (i, j) s u hsu hu (x i j) h (k i j) (l i j)).2)
          (sq_nonneg _)
      _ = (c i j ^ 2 * D (i, j)) * (h ^ 4 * ((u : ℝ) - s)) := by ring
      _ ≤ K * (h ^ 4 * ((u : ℝ) - s)) :=
        mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (f := fun p : Fin n × Fin n => c p.1 p.2 ^ 2 * D p)
            (fun p _ => mul_nonneg (sq_nonneg _) (hD p))
            (Finset.mem_univ (i, j))).trans (le_add_of_nonneg_right (le_max_right _ _)))
          (mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu)))
      _ = _ := by ring
  let π := fun m : ℕ => uniformPartition t (2 ^ m)
  have hπ (m) : (π m).Pairwise (· ≤ ·) ∧ ∀ s ∈ π m, s ≤ T := by
    by_cases hz : t = 0
    · simp [π, uniformPartition, hz]
    · have hp := isPartition_uniformPartition (pos_iff_ne_zero.mpr hz) (pow_pos (by decide : 0 < (2 : ℕ)) m)
      exact ⟨hp.2.2.imp fun H => le_of_lt H, fun _ hs => (hp.le_of_mem hs).trans ht⟩
  let A (a : Fin 3) (m : ℕ) : Ω → Matrix (Fin n) (Fin n) ℝ :=
    if a = 2 then eulerProdDeriv (B 0) (B 2) (π m) else eulerProd (B a) (π m)
  let Y' (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    L ω (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j))
  let Z (a : Fin 3) : Ω → Matrix (Fin n) (Fin n) ℝ :=
    if a = 2 then Y' else if a = 1 then Yh else Y
  have hZ (a) : TendstoInL2 P (A a) atTop (Z a) := by
    fin_cases a
    · exact hY
    · exact hYh
    · exact lowerBlock_euler_tendstoInL2 hL
  let F : (Fin 3 → Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ :=
    fun f => h⁻¹ • (f 1 - f 0) - f 2
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hf (a : Fin 3) : Continuous fun f : Fin 3 → Fin n → Fin n → ℝ => f a i j :=
      (continuous_apply (A := fun _ : Fin n => ℝ) j).comp
        ((continuous_apply (A := fun _ : Fin n => Fin n → ℝ) i).comp
          (continuous_apply (A := fun _ : Fin 3 => Fin n → Fin n → ℝ) a))
    exact ((hf 1).sub (hf 0) |>.const_mul h⁻¹).sub (hf 2)
  obtain ⟨Sig', hblk'⟩ := hblk x
  have hApprox (m) :
      Integrable (fun ω => frobNorm (F (fun a => A a m ω)) ^ q) P ∧
        (∫ ω, frobNorm (F (fun a => A a m ω)) ^ q ∂P) ≤ C * |h| ^ q := by
    have hpre (r) : (∫ ω, frobNorm (eulerProd (B 1) ((π m).take r) ω -
        eulerProd (B 0) ((π m).take r) ω) ^ q ∂P) ≤ J * |h| ^ q := by
      have hv : ‖v‖ = |h| := by simp [v, norm_smul, Real.norm_eq_abs]
      rw [← hv]
      exact (hdiff x v _ (hπ m).1.take
        (fun s hs => (hπ m).2 s (List.mem_of_mem_take hs))).2
    obtain ⟨hi, hb⟩ :=
      hTaylor B Sig h (π m) C₂ Sig' hBs hblk' hg' hind (hπ m).1 (hπ m).2 hR hpre
    have he (ω : Ω) : frobNorm (F (fun a => A a m ω)) ^ q =
        |h| ^ (-q) * frobNorm (eulerProd (B 1) (π m) ω - eulerProd (B 0) (π m) ω -
          h • eulerProdDeriv (B 0) (B 2) (π m) ω) ^ q := taylor_normalize hh
    simp_rw [he]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add (abs_pos.mpr hh), show -q + 2 * q = q by ring]
  change Integrable (fun ω => frobNorm (F (fun a => Z a ω)) ^ q) P ∧
    (∫ ω, frobNorm (F (fun a => Z a ω)) ^ q ∂P) ≤ C * |h| ^ q
  exact integral_frobNorm_rpow_of_eulerLimits hZ hF hq0.le
    (fun m => (hApprox m).1) (fun m => (hApprox m).2)

end

end MatrixChaos.Smooth
