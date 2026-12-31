module

public import MatrixChaos.Separable.Smooth.Drivers.Block
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Separable.Smooth.Moments.Support
import MatrixChaos.Separable.Smooth.Drivers.Increments
import MatrixChaos.Common.EulerInhom.Coupled
import MatrixChaos.Common.Euler.Moments.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Spatial moment bounds for coupled Euler limits -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Smooth

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

section

variable (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (hder : ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
        h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
      (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x))

private theorem integral_sq_eq_toLp_norm_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ^ 2 ∂P = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun ω h => ?_)
  simp only [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem norm_space_sub_le_of_coordinate {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin d) → E) (x v : EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (hstep : ∀ z (e : Fin d),
      ‖f (z + v e • EuclideanSpace.single e 1) - f z‖ ≤ M) :
    ‖f (x + v) - f x‖ ≤ (d : ℝ) * M := by
  classical
  let w (e : Fin d) : EuclideanSpace ℝ (Fin d) := v e • EuclideanSpace.single e 1
  have hsum (S : Finset (Fin d)) : ‖f (x + ∑ e ∈ S, w e) - f x‖ ≤ S.card * M := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      rw [Finset.sum_insert he, add_left_comm x, Finset.card_insert_of_notMem he, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm ((S.card : ℝ) * M)]
      let y : EuclideanSpace ℝ (Fin d) := x + ∑ e ∈ S, w e
      change ‖f (w e + y) - f x‖ ≤ M + (S.card : ℝ) * M
      rw [add_comm (w e) y]
      calc
        _ = ‖(f (y + w e) - f y) + (f y - f x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f (y + w e) - f y‖ + ‖f y - f x‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hstep y e) ih
  have hv : ∑ e, w e = v := by
    ext e
    simp [w, Pi.single_apply]
  simpa only [hv, Finset.card_univ, Fintype.card_fin] using hsum Finset.univ

include hk₀ hg hcov hder in
private theorem integral_increment_space_sub_sq_le (μ : Fin d → ℕ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x v i j,
      ∫ ω, ((Xd μ t ω (x + v) i j - Xd μ s ω (x + v) i j) -
        (Xd μ t ω x i j - Xd μ s ω x i j)) ^ 2 ∂P ≤ C * ‖v‖ ^ 2 * (t - s) := by
  classical
  choose C hC h using fun e => exists_integral_derivFields_space_sub_sq_le hk₀ hg hcov hder μ e T
  let K := ∑ e, C e
  have hK : 0 ≤ K := Finset.sum_nonneg fun e _ => hC e
  refine ⟨(d : ℝ) ^ 2 * K, by positivity, fun s t hst ht x v i j => ?_⟩
  let X (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) := Xd μ t ω z i j - Xd μ s ω z i j
  have hX (z) : MemLp (X z) 2 P :=
    (memLp_derivFields hg _ _ _ _ _).sub (memLp_derivFields hg _ _ _ _ _)
  let f (z) := (hX z).toLp (X z)
  have heq (y z) : ‖f y - f z‖ ^ 2 = ∫ ω, (X y ω - X z ω) ^ 2 ∂P := by
    dsimp only [f]
    rw [← MemLp.toLp_sub, integral_sq_eq_toLp_norm_sq]
    rfl
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  let w (e : Fin d) : EuclideanSpace ℝ (Fin d) :=
    v e • EuclideanSpace.single e 1
  let M := Real.sqrt (K * ((t : ℝ) - s)) * ‖v‖
  have hstep (z) (e : Fin d) : ‖f (z + w e) - f z‖ ≤ M := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [heq, mul_pow, Real.sq_sqrt (mul_nonneg hK hts)]
    calc
      _ ≤ C e * (v e) ^ 2 * (t - s) := (h e s t hst ht z (v e) i j).1
      _ ≤ K * ‖v‖ ^ 2 * (t - s) := by
        apply mul_le_mul_of_nonneg_right _ hts
        have hv₂ : (v e) ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← sq_abs (v e)]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v e) 2
        exact mul_le_mul (Finset.single_le_sum (fun e _ => hC e) (Finset.mem_univ e))
          hv₂ (sq_nonneg _) hK
      _ = _ := by ring
  have hb := norm_space_sub_le_of_coordinate f x v M hstep
  calc
    _ = ‖f (x + v) - f x‖ ^ 2 := (heq _ _).symm
    _ ≤ ((d : ℝ) * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by dsimp [M]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK hts)]; ring

end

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
    (k l : Matrix (Fin n) (Fin n) (Fin d))

include hk₀ hm hc hg hcen hcov hder in
/-- Uniform spatial Lipschitz bound for Euler products of derivative-field drivers
on a common time grid. -/
theorem integral_frobNorm_rpow_eulerProd_spatial_sub_le {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
        (v : EuclideanSpace ℝ (Fin d)) (π : List ℝ≥0),
      π.Pairwise (· ≤ ·) → (∀ t ∈ π, t ≤ T) →
      Integrable (fun ω => frobNorm
        (eulerProd (derivDriver Xd c μ k l (Matrix.of fun i j => x i j + v)) π ω -
          eulerProd (derivDriver Xd c μ k l x) π ω) ^ q) P ∧
      (∫ ω, frobNorm (eulerProd (derivDriver Xd c μ k l (Matrix.of fun i j => x i j + v)) π ω -
        eulerProd (derivDriver Xd c μ k l x) π ω) ^ q ∂P) ≤ C * ‖v‖ ^ q := by
  classical
  obtain ⟨C₀, hB⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov c μ k l T
  obtain ⟨C, hbound⟩ := integral_frobNorm_rpow_eulerProd_sub_le (d := n) hq C₀ T
  choose Cv hCv hv using fun p : Fin n × Fin n =>
    integral_increment_space_sub_sq_le hk₀ hg hcov hder (μ p.1 p.2) T
  let K := ∑ p : Fin n × Fin n, (c p.1 p.2) ^ 2 * Cv p
  have hK : 0 ≤ K := Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (hCv p)
  refine ⟨max C 0 * (Real.sqrt K) ^ q, by positivity, fun x v π hπ hmπ => ?_⟩
  let xv := Matrix.of fun i j => x i j + v
  let B := derivDriver Xd c μ k l x
  let Bv := derivDriver Xd c μ k l xv
  let X : Bool → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun a => derivDriver Xd c μ k l (if a then xv else x)
  obtain ⟨hg', hi'⟩ := gaussian_indepIncrements_derivDrivers hg hcen hcov c (fun _ => μ) k l
    (fun a : Bool => if a then xv else x)
  let J := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => Fin n → Fin n → ℝ) true).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => Fin n → Fin n → ℝ) false)
  have hgauss : IsGaussianProcess (fun s : Set.Iic T => fun ω => (Bv s ω, B s ω)) P :=
    (hg'.comp_left (fun _ => J)).comp_right Subtype.val
  have hind : HasIndepIncrements (fun s : Set.Iic T => fun ω => (Bv s ω, B s ω)) P := by
    intro m s hs
    have hmJ : Measurable J := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
    exact (hi'.map' (f := J) hmJ) m (fun a => (s a : ℝ≥0)) hs
  have hvar (s : ℝ≥0) (hs : s ≤ T) (i j : Fin n) :
      ∫ ω, (Bv s ω - B s ω) i j ^ 2 ∂P ≤ (Real.sqrt K * ‖v‖) ^ 2 * s := by
    have he : (∫ ω, (Bv s ω - B s ω) i j ^ 2 ∂P) =
        c i j ^ 2 * ∫ ω, ((Xd (μ i j) s ω (x i j + v) (k i j) (l i j) -
                Xd (μ i j) 0 ω (x i j + v) (k i j) (l i j)) -
              (Xd (μ i j) s ω (x i j) (k i j) (l i j) -
                Xd (μ i j) 0 ω (x i j) (k i j) (l i j))) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hB x).zero, (hB xv).zero] with ω h0 hv0
      have ha := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h0
      have hb := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hv0
      simp only [derivDriver, Matrix.of_apply, xv, Matrix.zero_apply] at ha hb
      simp only [B, Bv, derivDriver, xv, Matrix.sub_apply, Matrix.of_apply]
      rw [← mul_pow]
      congr 1
      simp only [mul_sub, ha, hb, sub_zero]
    rw [he, mul_pow, Real.sq_sqrt hK]
    calc
      _ ≤ c i j ^ 2 * (Cv (i, j) * ‖v‖ ^ 2 * (s : ℝ)) := by
        simpa only [NNReal.coe_zero, sub_zero] using
          mul_le_mul_of_nonneg_left (hv (i, j) 0 s zero_le hs (x i j) v (k i j) (l i j)) (sq_nonneg _)
      _ = (c i j ^ 2 * Cv (i, j)) * (‖v‖ ^ 2 * s) := by ring
      _ ≤ K * (‖v‖ ^ 2 * s) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun p _ => mul_nonneg (sq_nonneg (c p.1 p.2)) (hCv p))
          (Finset.mem_univ (i, j))) (by positivity)
      _ = _ := by ring
  have := hg.isProbabilityMeasure
  have hq0 : 0 ≤ q := by linarith
  have hi (i j) : MemLp (fun ω => (eulerProd Bv π ω - eulerProd B π ω) i j) (ENNReal.ofReal q) P :=
    ((hB xv).memLp_eulerProd hmπ i j ENNReal.ofReal_ne_top).sub
      ((hB x).memLp_eulerProd hmπ i j ENNReal.ofReal_ne_top)
  refine ⟨integrable_frobNorm_rpow_of_entries hq (.of_eval fun i => .of_eval fun j =>
    (hi i j).aemeasurable) (fun i j => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0] using (hi i j).integrable_norm_rpow'
  · refine (hbound P Bv B _ _ π (Real.sqrt K * ‖v‖) (hB xv) (hB x)
      hgauss hind hvar hπ hmπ).trans ?_
    rw [abs_of_nonneg (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

include hk₀ hm hc hg hcen hcov hder in
/-- Uniform spatial Lipschitz moments of the dyadic Euler limits of derivative-field drivers.
The same displacement is applied to the spatial point of each matrix entry. -/
theorem integral_frobNorm_rpow_blockLimit_sub_le {q : ℝ} (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t ≤ T →
      ∀ (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
        (v : EuclideanSpace ℝ (Fin d)) (Y Yv : Ω → Matrix (Fin n) (Fin n) ℝ),
      TendstoInL2 P (fun m : ℕ => eulerProd (derivDriver Xd c μ k l x)
        (uniformPartition t (2 ^ m))) atTop Y →
      TendstoInL2 P (fun m : ℕ => eulerProd (derivDriver Xd c μ k l (Matrix.of fun i j => x i j + v))
        (uniformPartition t (2 ^ m))) atTop Yv →
      Integrable (fun ω => frobNorm (Yv ω - Y ω) ^ q) P ∧
        (∫ ω, frobNorm (Yv ω - Y ω) ^ q ∂P) ≤ C * ‖v‖ ^ q := by
  have := hg.isProbabilityMeasure
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    integral_frobNorm_rpow_eulerProd_spatial_sub_le hk₀ hm hc hg hcen hcov hder c μ k l hq T
  refine ⟨C, hC, fun t ht x v Y Yv hY hYv => ?_⟩
  let xv := Matrix.of fun i j => x i j + v
  let X : Bool → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun a => derivDriver Xd c μ k l (if a then xv else x)
  let π := fun m : ℕ => uniformPartition t (2 ^ m)
  have hπ (m) : (π m).Pairwise (· ≤ ·) ∧ ∀ s ∈ π m, s ≤ T := by
    by_cases hz : t = 0
    · simp [π, uniformPartition, hz]
    · have hp := isPartition_uniformPartition (pos_iff_ne_zero.mpr hz) (pow_pos (by decide : 0 < (2 : ℕ)) m)
      exact ⟨hp.2.2.imp fun h => le_of_lt h, fun _ hs => (hp.le_of_mem hs).trans ht⟩
  let F : (Bool → Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ :=
    fun f => f true - f false
  let U := fun a m => eulerProd (X a) (π m)
  let L : Bool → Ω → Matrix (Fin n) (Fin n) ℝ := fun a => if a then Yv else Y
  have hL (a) : TendstoInL2 P (U a) atTop (L a) := by
    cases a
    · exact hY
    · exact hYv
  apply integral_frobNorm_rpow_of_eulerLimits hL
    (F := F) (by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hentry (b : Bool) : Continuous fun f : Bool → Fin n → Fin n → ℝ => f b i j :=
        (continuous_apply (A := fun _ : Fin n => ℝ) j).comp
          ((continuous_apply (A := fun _ : Fin n => Fin n → ℝ) i).comp
            (continuous_apply (A := fun _ : Bool => Fin n → Fin n → ℝ) b))
      exact (hentry true).sub (hentry false)) hq0.le
    (fun m => (hbound x v (π m) (hπ m).1 (hπ m).2).1)
    (fun m => (hbound x v (π m) (hπ m).1 (hπ m).2).2)

end

end MatrixChaos.Smooth
