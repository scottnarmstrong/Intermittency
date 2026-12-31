module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Fresh.Vector.Expansion
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistribIndep

/-!
# Moments of a perturbed vector

AZ, Lemma 6.3 (`l.fr.vector`, `sections/06-fresh.tex`, lines 125–135):

> There exists `C(d) < ∞` such that the following holds. Let `p ≥ 2`, let `ζ ∈ ℝ^d` be a unit
> vector, and let `Z_1, …, Z_g` be independent random vectors in `ℝ^d` such that `Z_k` has the law
> of `-Z_k` and `‖|Z_k|‖_{ψ₂} ≤ ε_k`, where `ε² := ε_1² + ⋯ + ε_g²` satisfies `p²ε² ≤ 1`. Let
> `ϑ := ∑_{k=1}^g (p/2 E[|Z_k|²] + p(p-2)/2 E[(ζ·Z_k)²])`.
> Then `|E[|ζ + Z_1 + ⋯ + Z_g|^p] - e^ϑ| ≤ C (p²ε³ + p⁴ ∑_{k=1}^g ε_k⁴)`.

The proof is AZ's (lines 137–160). The Taylor expansions are applied to the even part
`(|w + z|^p + |w - z|^p) / 2`, which suffices by symmetry; see `AnomalousScaling.Fresh.Vector.Pointwise`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian AnomalousScaling.Fresh.Vector

/-- **AZ, Lemma 6.3** (`l.fr.vector`), extended to orders at least one as in *The multifractal structure*. The
constant depends only on `d`; here `√(∑ k, ε k ^ 2)` is AZ's `ε`. -/
theorem abs_integral_vecNorm_add_sum_rpow_sub_exp_le_of_one_le (d : ℕ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ℝ), 1 ≤ p → ∀ ζ : Vec d, vecNorm ζ = 1 →
      ∀ (g : ℕ) (Z : Fin g → Ω → Vec d) (ε : Fin g → ℝ), iIndepFun Z μ →
      (∀ k, IdentDistrib (Z k) (fun ω => -Z k ω) μ μ) →
      (∀ k, psi2Norm (fun ω => vecNorm (Z k ω)) μ ≤ ENNReal.ofReal (ε k)) →
      p ^ 2 * ∑ k, ε k ^ 2 ≤ 1 →
      Integrable (fun ω => vecNorm (ζ + ∑ k, Z k ω) ^ p) μ ∧
        |(∫ ω, vecNorm (ζ + ∑ k, Z k ω) ^ p ∂μ)
            - Real.exp (∑ k, (p / 2 * ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ
              + p * (p - 2) / 2 * ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ))|
          ≤ C * (p ^ 2 * √(∑ k, ε k ^ 2) ^ 3 + p ^ 4 * ∑ k, ε k ^ 4) := by
  set K : ℝ := 7 * d + 1 with hK
  set A : ℝ := 2 * Real.exp (2 * K ^ 2) with hA
  set B : ℝ := Real.exp 4 with hB
  set C1 : ℝ := A * (3072000 + 16 * B + 336 * K) with hC1
  set C2 : ℝ := 12800000 * K ^ 4 + 4096 * B with hC2
  refine ⟨B * C1 + C2, fun {Ω} _ μ _ p hp ζ hζ g Z ε₀ hind hsym hψ₀ hsmall => ?_⟩
  -- the bounds `ε_k` may be taken nonnegative
  obtain ⟨ε, hε, hψ, h2, h4⟩ : ∃ ε : Fin g → ℝ, (∀ k, 0 ≤ ε k) ∧
      (∀ k, psi2Norm (fun ω => vecNorm (Z k ω)) μ ≤ ENNReal.ofReal (ε k)) ∧
      (∀ k, ε₀ k ^ 2 = ε k ^ 2) ∧ ∀ k, ε₀ k ^ 4 = ε k ^ 4 :=
    ⟨fun k => |ε₀ k|, fun k => abs_nonneg _,
      fun k => (hψ₀ k).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)),
      fun k => (sq_abs _).symm, fun k => ((show Even 4 by decide).pow_abs _).symm⟩
  simp only [h2, h4] at hsmall ⊢
  clear h2 h4 hψ₀ ε₀
  set η := √(∑ k, ε k ^ 2) with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη2 : η ^ 2 = ∑ k, ε k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hη2] at hsmall
  have hp0 : 0 ≤ p := by linarith
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hK0 : 0 ≤ K := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hA1 : 1 ≤ A := by
    have : 1 ≤ Real.exp (2 * K ^ 2) := Real.one_le_exp (by positivity)
    linarith
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hεη k : ε k ≤ η := by
    refine (pow_le_pow_iff_left₀ (hε k) hη0 two_ne_zero).1 ?_
    rw [hη2]
    exact Finset.single_le_sum (f := fun k => ε k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  -- measurability
  have hm k : AEMeasurable (Z k) μ := (hsym k).aemeasurable_fst
  have hmS (s : Finset (Fin g)) : AEMeasurable (fun ω => ∑ k ∈ s, Z k ω) μ :=
    Finset.aemeasurable_fun_sum s fun k _ => hm k
  have mN : Measurable (vecNorm : Vec d → ℝ) := continuous_euclideanVecNorm.measurable
  have mD : Measurable (vecDot ζ) := by unfold vecDot; fun_prop
  have mf : Measurable fun y : Vec d => vecNorm (ζ + y) ^ p :=
    (mN.comp (measurable_const_add ζ)).pow_const p
  -- sub-Gaussian norms of the sums
  have hψS (s : Finset (Fin g)) :
      psi2Norm (fun ω => vecNorm (∑ k ∈ s, Z k ω)) μ ≤ ENNReal.ofReal (7 * d * η) :=
    psi2Norm_vecNorm_sum_le hind hsym hε hψ s
  have h7K : 7 * d * η ≤ K * η := by gcongr; linarith
  have hψSK (s : Finset (Fin g)) :
      psi2Norm (fun ω => vecNorm (∑ k ∈ s, Z k ω)) μ ≤ ENNReal.ofReal (K * η) :=
    (hψS s).trans (ENNReal.ofReal_le_ofReal h7K)
  -- `e.fr.expmom`
  have hexp (S : Ω → ℝ) (hS : AEMeasurable S μ) (hS0 : ∀ ω, 0 ≤ S ω)
      (hSψ : psi2Norm S μ ≤ ENNReal.ofReal (K * η)) (t : ℝ) (ht : t ^ 2 ≤ 4 * p ^ 2) :
      Integrable (fun ω => Real.exp (t * S ω)) μ ∧ ∫ ω, Real.exp (t * S ω) ∂μ ≤ A := by
    have h := integral_exp_mul_le_of_psi2Norm hS hS0 (mul_nonneg hK0 hη0) hSψ t
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hA]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h1 : t ^ 2 * η ^ 2 ≤ 4 := by
      have := mul_le_mul_of_nonneg_right ht (sq_nonneg η)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg K)
    rw [mul_pow]
    linarith
  -- second moments of one vector
  have hZ2 k : Integrable (fun ω => vecNorm (Z k ω) ^ 2) μ ∧
      ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ ≤ 8 * ε k ^ 2 := by
    have h := integral_pow_le_of_psi2Norm (mN.comp_aemeasurable (hm k))
      (fun ω => vecNorm_nonneg _) (hε k) (hψ k) two_ne_zero
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have hD2 (y : Vec d) : vecDot ζ y ^ 2 ≤ vecNorm y ^ 2 := by
    have h := abs_vecDot_le_vecNorm_mul_vecNorm ζ y
    rw [hζ, one_mul] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hZD k : Integrable (fun ω => vecDot ζ (Z k ω) ^ 2) μ :=
    (hZ2 k).1.mono' ((mD.comp_aemeasurable (hm k)).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hD2 _))
  -- the exponents `ϑ_k`
  set θ : Vec d → ℝ := fun z => p / 2 * vecNorm z ^ 2 + p * (p - 2) / 2 * vecDot ζ z ^ 2
    with hθ
  set ϑ : Fin g → ℝ := fun k => p / 2 * ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ
    + p * (p - 2) / 2 * ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ with hϑ
  have hθi k : Integrable (fun ω => θ (Z k ω)) μ :=
    ((hZ2 k).1.const_mul _).add ((hZD k).const_mul _)
  have hθint k : ∫ ω, θ (Z k ω) ∂μ = ϑ k := by
    rw [hθ, integral_add ((hZ2 k).1.const_mul _) ((hZD k).const_mul _), integral_const_mul,
      integral_const_mul]
  have hpq : 0 ≤ p * (p - 1) / 2 := by
    exact div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp)) zero_le_two
  have hvar (k : Fin g) : ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ ≤
      ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ :=
    integral_mono (hZD k) (hZ2 k).1 fun ω => hD2 _
  have hϑ0 k : 0 ≤ ϑ k := by
    have h := mul_le_mul_of_nonneg_left (hvar k) (show 0 ≤ p / 2 by positivity)
    have h' := mul_nonneg hpq (integral_nonneg (μ := μ) fun ω => sq_nonneg (vecDot ζ (Z k ω)))
    simp only [hϑ]
    linarith only [h, h']
  have hϑle k : ϑ k ≤ 4 * p ^ 2 * ε k ^ 2 := by
    have hV : 0 ≤ ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_left ((hvar k).trans (hZ2 k).2) hpq
    have h' := mul_le_mul_of_nonneg_left (hZ2 k).2 (show 0 ≤ p / 2 by positivity)
    have h'' := mul_nonneg hp0 hV
    simp only [hϑ]
    linarith only [h, h', h'']
  have hϑsum (s : Finset (Fin g)) : ∑ k ∈ s, ϑ k ≤ 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun k _ _ => hϑ0 k).trans ((Finset.sum_le_sum fun k _ => hϑle k).trans ?_)
    rw [← Finset.mul_sum, ← hη2]
    linarith
  have hexpB (x : ℝ) (hx : x ≤ 4) : Real.exp x ≤ B := Real.exp_le_exp.2 hx
  have htaylor (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 4) : |Real.exp x - 1 - x| ≤ x ^ 2 * B := by
    have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      linarith
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h2 := mul_le_mul_of_nonneg_left h1 hx0
    have h3 := mul_le_mul_of_nonneg_left (hexpB x hx) (sq_nonneg x)
    linarith
  -- integrability of `f` along the sums
  have hfi (W : Ω → Vec d) (S : Ω → ℝ) (hW : AEMeasurable W μ)
      (hS : Integrable (fun ω => Real.exp (p * S ω)) μ) (hWS : ∀ ω, vecNorm (W ω) ≤ S ω) :
      Integrable (fun ω => vecNorm (ζ + W ω) ^ p) μ := by
    refine hS.mono' (mf.comp_aemeasurable hW).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)]
    exact (vecNorm_rpow_le_exp hp0 hζ _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hWS ω) hp0))
  have hpp : p ^ 2 ≤ 4 * p ^ 2 := by linarith [sq_nonneg p]
  have hexpS (s : Finset (Fin g)) := hexp (fun ω => vecNorm (∑ k ∈ s, Z k ω))
    (mN.comp_aemeasurable (hmS s)) (fun _ => vecNorm_nonneg _) (hψSK s)
  have hfS (s : Finset (Fin g)) :
      Integrable (fun ω => vecNorm (ζ + ∑ k ∈ s, Z k ω) ^ p) μ :=
    hfi _ _ (hmS s) (hexpS s p hpp).1 fun _ => le_rfl
  refine ⟨hfS Finset.univ, ?_⟩
  change |_ - Real.exp (∑ k, ϑ k)| ≤ _
  have hsum4 : 0 ≤ ∑ k, ε k ^ 4 := Finset.sum_nonneg fun k _ => pow_nonneg (hε k) 4
  have hR1 : 0 ≤ p ^ 2 * η ^ 3 := by positivity
  have hR2 : 0 ≤ p ^ 4 * ∑ k, ε k ^ 4 := mul_nonneg (by positivity) hsum4
  rcases le_or_gt 4 p with hp4 | hp4
  · -- one vector at a time
    set err : Fin g → ℝ := fun k => C1 * (p ^ 4 * ε k ^ 4 + p ^ 2 * ε k ^ 2 * η) with herr
    have herr0 k : 0 ≤ err k := by
      have : 0 ≤ ε k := hε k
      positivity
    have step (j : Fin g) (s : Finset (Fin g)) (hj : j ∉ s) :
        |(∫ ω, vecNorm (ζ + ((∑ k ∈ s, Z k ω) + Z j ω)) ^ p ∂μ)
            - Real.exp (ϑ j) * ∫ ω, vecNorm (ζ + ∑ k ∈ s, Z k ω) ^ p ∂μ| ≤ err j := by
      set Y : Ω → Vec d := fun ω => ∑ k ∈ s, Z k ω with hY
      set X : Ω → Vec d := Z j with hX
      have mY : AEMeasurable Y μ := hmS s
      have mX : AEMeasurable X μ := hm j
      have mNY : AEMeasurable (fun ω => vecNorm (Y ω)) μ := mN.comp_aemeasurable mY
      have mNX : AEMeasurable (fun ω => vecNorm (X ω)) μ := mN.comp_aemeasurable mX
      have hYX : IndepFun Y X μ := by
        have := hind.indepFun_finsetSum_of_notMem₀ hm hj
        rwa [Finset.sum_fn] at this
      set S : Ω → ℝ := fun ω => vecNorm (Y ω) + vecNorm (X ω) with hS
      have hSψ : psi2Norm S μ ≤ ENNReal.ofReal (K * η) := by
        refine (psi2Norm_add_le mNY.aestronglyMeasurable).trans ?_
        refine (add_le_add (hψS s) ((hψ j).trans (ENNReal.ofReal_le_ofReal (hεη j)))).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) hη0, hK]
        congr 1
        ring
      have hexpSX := hexp S (mNY.add mNX)
        (fun _ => add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) hSψ
      have hfY := hfS s
      have hNneg (x : Vec d) : vecNorm (-x) = vecNorm x := norm_neg (WithLp.toLp 2 x)
      have hNadd (x y : Vec d) : vecNorm (x + y) ≤ vecNorm x + vecNorm y :=
        norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      have hf1 : Integrable (fun ω => vecNorm (ζ + (Y ω + X ω)) ^ p) μ :=
        hfi _ S (mY.add mX) (hexpSX p hpp).1 fun ω => hNadd _ _
      have hf2 : Integrable (fun ω => vecNorm (ζ + (Y ω + -X ω)) ^ p) μ :=
        hfi _ S (mY.add mX.neg) (hexpSX p hpp).1 fun ω =>
          (hNadd _ _).trans_eq (by rw [hNneg])
      -- symmetry
      have hswap : ∫ ω, vecNorm (ζ + (Y ω + X ω)) ^ p ∂μ
          = ∫ ω, vecNorm (ζ + (Y ω + -X ω)) ^ p ∂μ :=
        (((IdentDistrib.refl mY).prodMk (hsym j) hYX
          (hYX.comp measurable_id measurable_neg)).comp
            (mf.comp (measurable_fst.add measurable_snd))).integral_eq
      -- independence
      have mθ : Measurable θ := ((mN.pow_const 2).const_mul _).add ((mD.pow_const 2).const_mul _)
      have hind1 : IndepFun (fun ω => θ (X ω)) (fun ω => vecNorm (ζ + Y ω) ^ p) μ :=
        hYX.symm.comp mθ mf
      have hθf : Integrable (fun ω => θ (X ω) * vecNorm (ζ + Y ω) ^ p) μ :=
        hind1.integrable_mul (hθi j) hfY
      have hθfint : ∫ ω, θ (X ω) * vecNorm (ζ + Y ω) ^ p ∂μ
          = ϑ j * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ := by
        rw [hind1.integral_fun_mul_eq_mul_integral (hθi j).1 hfY.1, hθint]
      -- the fourth-order remainder
      have hX8 := integral_pow_le_of_psi2Norm mNX (fun _ => vecNorm_nonneg _) (hε j) (hψ j)
        (n := 8) (by norm_num)
      have hX8' : ∫ ω, (vecNorm (X ω) ^ 4) ^ 2 ∂μ ≤ (1024 * ε j ^ 4) ^ 2 := by
        simp only [← pow_mul]
        refine hX8.2.trans_eq ?_
        have h8 : √((8 : ℕ) : ℝ) ^ 8 = 4096 := by
          rw [show 8 = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
          norm_num
        rw [mul_pow, mul_pow, h8]
        ring
      have hsq (x : ℝ) : Real.exp (p * x) ^ 2 = Real.exp (2 * p * x) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
      have h2p : (2 * p) ^ 2 ≤ 4 * p ^ 2 := le_of_eq (by ring)
      have hAA : A ≤ A ^ 2 := le_self_pow₀ hA1 two_ne_zero
      have R1 := integrable_mul_and_integral_mul_le (μ := μ)
        (F := fun ω => Real.exp (p * S ω)) (G := fun ω => vecNorm (X ω) ^ 4)
        (A := A) (B := 1024 * ε j ^ 4)
        ((mNY.add mNX).const_mul p).exp (mNX.pow_const 4) (fun _ => (Real.exp_pos _).le)
        (fun _ => pow_nonneg (vecNorm_nonneg _) 4)
        (by simpa only [hsq] using (hexpSX _ h2p).1)
        (by simpa only [← pow_mul] using hX8.1) hA0 (by positivity)
        (by simpa only [hsq] using (hexpSX _ h2p).2.trans hAA) hX8'
      -- the error of the second-order term
      have hY2 := integral_pow_le_of_psi2Norm mNY (fun _ => vecNorm_nonneg _)
        (mul_nonneg hK0 hη0) (hψSK s) two_ne_zero
      have hY2' : ∫ ω, vecNorm (Y ω) ^ 2 ∂μ ≤ (3 * K * η) ^ 2 := by
        refine hY2.2.trans ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        push_cast
        linarith [sq_nonneg (K * η)]
      have R2 := integrable_mul_and_integral_mul_le (μ := μ)
        (F := fun ω => vecNorm (Y ω)) (G := fun ω => Real.exp (p * vecNorm (Y ω)))
        (A := 3 * K * η) (B := A) mNY (mNY.const_mul p).exp (fun _ => vecNorm_nonneg _)
        (fun _ => (Real.exp_pos _).le) hY2.1
        (by simpa only [hsq] using (hexpS s _ h2p).1) (by positivity) hA0 hY2'
        (by simpa only [hsq] using (hexpS s _ h2p).2.trans hAA)
      have hind2 : IndepFun (fun ω => vecNorm (X ω) ^ 2)
          (fun ω => vecNorm (Y ω) * Real.exp (p * vecNorm (Y ω))) μ :=
        hYX.symm.comp (mN.pow_const 2) (mN.mul (mN.const_mul p).exp)
      have R3i : Integrable (fun ω => vecNorm (X ω) ^ 2
          * (vecNorm (Y ω) * Real.exp (p * vecNorm (Y ω)))) μ :=
        hind2.integrable_mul (hZ2 j).1 R2.1
      have R3 : ∫ ω, vecNorm (X ω) ^ 2 * (vecNorm (Y ω) * Real.exp (p * vecNorm (Y ω))) ∂μ
          ≤ 8 * ε j ^ 2 * (3 * K * η * A) := by
        rw [hind2.integral_fun_mul_eq_mul_integral (hZ2 j).1.1 R2.1.1]
        exact mul_le_mul (hZ2 j).2 R2.2
          (integral_nonneg fun ω => mul_nonneg (vecNorm_nonneg _) (Real.exp_pos _).le)
          (by positivity)
      -- the expansion
      have hmain : |(∫ ω, vecNorm (ζ + (Y ω + X ω)) ^ p ∂μ)
            - (1 + ϑ j) * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ|
          ≤ 3000 * p ^ 4 * (A * (1024 * ε j ^ 4))
            + 14 * p ^ 2 * (8 * ε j ^ 2 * (3 * K * η * A)) := by
        have heven : Integrable (fun ω => (vecNorm (ζ + (Y ω + X ω)) ^ p
            + vecNorm (ζ + (Y ω + -X ω)) ^ p) / 2) μ := (hf1.add hf2).div_const 2
        have hone : Integrable (fun ω => vecNorm (ζ + Y ω) ^ p
            + θ (X ω) * vecNorm (ζ + Y ω) ^ p) μ := hfY.add hθf
        have heq : (∫ ω, vecNorm (ζ + (Y ω + X ω)) ^ p ∂μ)
              - (1 + ϑ j) * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ
            = ∫ ω, ((vecNorm (ζ + (Y ω + X ω)) ^ p + vecNorm (ζ + (Y ω + -X ω)) ^ p) / 2
              - (vecNorm (ζ + Y ω) ^ p + θ (X ω) * vecNorm (ζ + Y ω) ^ p)) ∂μ := by
          rw [integral_sub heven hone, integral_div, integral_add hf1 hf2,
            integral_add hfY hθf, hθfint, ← hswap]
          ring
        rw [heq, ← Real.norm_eq_abs]
        have hb1 := R1.1.const_mul (3000 * p ^ 4)
        have hb2 := R3i.const_mul (14 * p ^ 2)
        refine (norm_integral_le_of_norm_le (hb1.add hb2) (.of_forall fun ω => ?_)).trans ?_
        · refine le_of_eq_of_le (congrArg _ ?_) (abs_even_sub_le_high hp4 hζ (Y ω) (X ω))
          simp only [hθ]
          ring
        · rw [integral_add' hb1 hb2, integral_const_mul, integral_const_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left R1.2 (by positivity))
            (mul_le_mul_of_nonneg_left R3 (by positivity))
      -- replace `1 + ϑ_j` by `e^{ϑ_j}`
      have hfY0 : 0 ≤ ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ :=
        integral_nonneg fun _ => Real.rpow_nonneg (vecNorm_nonneg _) _
      have hfYA : ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ ≤ A :=
        (integral_mono hfY (hexpS s p hpp).1 fun ω => vecNorm_rpow_le_exp hp0 hζ _).trans
          (hexpS s p hpp).2
      have hϑ4 : ϑ j ≤ 4 := by simpa using hϑsum {j}
      have hrest : |(1 + ϑ j) - Real.exp (ϑ j)| * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ
          ≤ 16 * p ^ 4 * ε j ^ 4 * B * A := by
        refine mul_le_mul ?_ hfYA hfY0 (by have := hε j; positivity)
        rw [abs_sub_comm, ← sub_sub]
        refine (htaylor _ (hϑ0 j) hϑ4).trans (mul_le_mul_of_nonneg_right ?_ hB0)
        exact (pow_le_pow_left₀ (hϑ0 j) (hϑle j) 2).trans_eq (by ring)
      have htri := abs_sub_le (∫ ω, vecNorm (ζ + (Y ω + X ω)) ^ p ∂μ)
        ((1 + ϑ j) * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ)
        (Real.exp (ϑ j) * ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ)
      rw [← sub_mul, abs_mul, abs_of_nonneg hfY0] at htri
      refine htri.trans ((add_le_add hmain hrest).trans ?_)
      have hextra : 0 ≤ A * (p ^ 4 * ε j ^ 4) * (336 * K)
          + A * (p ^ 2 * ε j ^ 2 * η) * (3072000 + 16 * B) := by
        have := hε j
        positivity
      simp only [herr, hC1]
      linear_combination hextra
    -- the sum telescopes
    have tele (s : Finset (Fin g)) :
        |(∫ ω, vecNorm (ζ + ∑ k ∈ s, Z k ω) ^ p ∂μ) - Real.exp (∑ k ∈ s, ϑ k)|
          ≤ Real.exp (∑ k ∈ s, ϑ k) * ∑ k ∈ s, err k := by
      induction s using Finset.induction_on with
      | empty => simp [hζ]
      | insert j s hj ih =>
        have h1 := step j s hj
        simp only [Finset.sum_insert hj, add_comm (Z j _), Real.exp_add]
        set F := ∫ ω, vecNorm (ζ + ((∑ k ∈ s, Z k ω) + Z j ω)) ^ p ∂μ
        set G := ∫ ω, vecNorm (ζ + ∑ k ∈ s, Z k ω) ^ p ∂μ
        have h2 := abs_sub_le F (Real.exp (ϑ j) * G)
          (Real.exp (ϑ j) * Real.exp (∑ k ∈ s, ϑ k))
        rw [← mul_sub, abs_mul, Real.abs_exp] at h2
        have h3 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (ϑ j)).le
        have h4 : 1 ≤ Real.exp (ϑ j) * Real.exp (∑ k ∈ s, ϑ k) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (add_nonneg (hϑ0 j) (Finset.sum_nonneg fun k _ => hϑ0 k))
        have h5 := le_mul_of_one_le_left (herr0 j) h4
        linarith
    have htot : ∑ k, err k = C1 * (p ^ 2 * η ^ 3 + p ^ 4 * ∑ k, ε k ^ 4) := by
      simp only [herr]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, ← hη2]
      ring
    refine (tele Finset.univ).trans ?_
    refine (mul_le_mul (hexpB _ (hϑsum _)) htot.le (Finset.sum_nonneg fun k _ => herr0 k)
      hB0).trans ?_
    have := mul_nonneg hC20 (add_nonneg hR1 hR2)
    linear_combination this
  · -- expansion at the origin
    set Y : Ω → Vec d := fun ω => ∑ k, Z k ω with hY
    have mY : AEMeasurable Y μ := hmS Finset.univ
    have mNY : AEMeasurable (fun ω => vecNorm (Y ω)) μ := mN.comp_aemeasurable mY
    have hfY : Integrable (fun ω => vecNorm (ζ + Y ω) ^ p) μ := hfS Finset.univ
    have hfY' : Integrable (fun ω => vecNorm (ζ + -Y ω) ^ p) μ :=
      hfi _ _ mY.neg (hexpS Finset.univ p hpp).1 fun ω => (norm_neg (WithLp.toLp 2 (Y ω))).le
    have hswap : ∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ = ∫ ω, vecNorm (ζ + -Y ω) ^ p ∂μ :=
      ((identDistrib_sum_neg_of_iIndepFun hind hsym Finset.univ).comp mf).integral_eq
    -- second moments add
    have hadd (L : Vec d → ℝ) (mL : Measurable L) (hodd : ∀ x, L (-x) = -L x)
        (hL : ∀ x : Fin g → Vec d, L (∑ k, x k) = ∑ k, L (x k))
        (hL2 : ∀ k, Integrable (fun ω => L (Z k ω) ^ 2) μ) :
        Integrable (fun ω => L (Y ω) ^ 2) μ ∧
          ∫ ω, L (Y ω) ^ 2 ∂μ = ∑ k, ∫ ω, L (Z k ω) ^ 2 ∂μ := by
      have hmem k : MemLp (fun ω => L (Z k ω)) 2 μ :=
        (memLp_two_iff_integrable_sq (mL.comp_aemeasurable (hm k)).aestronglyMeasurable).2
          (hL2 k)
      have h0 k : ∫ ω, L (Z k ω) ∂μ = 0 := by
        have h : ∫ ω, L (Z k ω) ∂μ = ∫ ω, L (-Z k ω) ∂μ := ((hsym k).comp mL).integral_eq
        simp only [hodd, integral_neg] at h
        linarith
      have hLY : (fun ω => L (Y ω)) = fun ω => ∑ k, L (Z k ω) := funext fun ω => hL _
      simp only [congrFun hLY]
      exact ⟨(memLp_finsetSum Finset.univ fun k _ => hmem k).integrable_sq,
        integral_sq_sum_of_iIndepFun (hind.comp (fun _ => L) fun _ => mL) _ hmem h0⟩
    have hDY := hadd (vecDot ζ) mD
      (fun x => by simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib])
      (fun x => by
        simp only [vecDot, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm) hZD
    have hcoordi (k : Fin g) (i : Fin d) : Integrable (fun ω => Z k ω i ^ 2) μ := by
      refine (hZ2 k).1.mono'
        (((measurable_pi_apply i).comp_aemeasurable (hm k)).pow_const 2).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (PiLp.norm_apply_le (WithLp.toLp 2 (Z k ω)) i) 2
    have hcoordY (i : Fin d) := hadd (fun x => x i) (measurable_pi_apply i) (fun _ => rfl)
      (fun x => Finset.sum_apply i _ _) fun k => hcoordi k i
    have hnorm (x : Vec d) : vecNorm x ^ 2 = ∑ i, x i ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq]
      simp only [vecNormSq, vecDot, pow_two]
    have hNY : Integrable (fun ω => vecNorm (Y ω) ^ 2) μ := by
      simp only [hnorm]
      exact integrable_finsetSum _ fun i _ => (hcoordY i).1
    have hNYint : ∫ ω, vecNorm (Y ω) ^ 2 ∂μ = ∑ k, ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ := by
      simp only [hnorm]
      rw [integral_finsetSum _ fun i _ => (hcoordY i).1,
        Finset.sum_congr rfl fun i _ => (hcoordY i).2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ =>
        (integral_finsetSum _ fun i _ => hcoordi k i).symm
    have hθY : Integrable (fun ω => θ (Y ω)) μ :=
      (hNY.const_mul _).add (hDY.1.const_mul _)
    have hθYint : ∫ ω, θ (Y ω) ∂μ = ∑ k, ϑ k := by
      rw [hθ, integral_add (hNY.const_mul _) (hDY.1.const_mul _), integral_const_mul,
        integral_const_mul, hNYint, hDY.2, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    -- the expansion
    have hY4 := integral_pow_le_of_psi2Norm mNY (fun _ => vecNorm_nonneg _)
      (mul_nonneg hK0 hη0) (hψSK Finset.univ) (n := 4) (by norm_num)
    have hY4' : ∫ ω, vecNorm (Y ω) ^ 4 ∂μ ≤ 256 * K ^ 4 * η ^ 4 := by
      refine hY4.2.trans_eq ?_
      have h4' : √((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4']
      ring
    have hmain : |(∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ) - 1 - ∑ k, ϑ k|
        ≤ 50000 * (256 * K ^ 4 * η ^ 4) := by
      have heven : Integrable (fun ω => (vecNorm (ζ + Y ω) ^ p
          + vecNorm (ζ + -Y ω) ^ p) / 2) μ := (hfY.add hfY').div_const 2
      have hone : Integrable (fun ω => 1 + θ (Y ω)) μ := (integrable_const _).add hθY
      have heq : (∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ) - 1 - ∑ k, ϑ k
          = ∫ ω, ((vecNorm (ζ + Y ω) ^ p + vecNorm (ζ + -Y ω) ^ p) / 2
              - (1 + θ (Y ω))) ∂μ := by
        rw [integral_sub heven hone, integral_div, integral_add hfY hfY',
          integral_add (integrable_const _) hθY, hθYint, ← hswap, integral_const,
          probReal_univ, one_smul]
        ring
      rw [heq, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hY4.1.const_mul 50000)
        (.of_forall fun ω => ?_)).trans ?_
      · rw [Real.norm_eq_abs, ← sub_sub]
        exact abs_even_sub_le_low_of_one_le hp hp4.le hζ (Y ω)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hY4' (by norm_num)
    have hϑη : ∑ k, ϑ k ≤ 64 * η ^ 2 := by
      refine (Finset.sum_le_sum fun k _ => hϑle k).trans ?_
      rw [← Finset.mul_sum, ← hη2]
      have : p ^ 2 ≤ 16 := (pow_le_pow_left₀ hp0 hp4.le 2).trans_eq (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg η)
    have hrest : |Real.exp (∑ k, ϑ k) - 1 - ∑ k, ϑ k| ≤ 4096 * η ^ 4 * B := by
      have h0 : 0 ≤ ∑ k, ϑ k := Finset.sum_nonneg fun k _ => hϑ0 k
      refine (htaylor _ h0 (hϑsum _)).trans (mul_le_mul_of_nonneg_right ?_ hB0)
      exact (pow_le_pow_left₀ h0 hϑη 2).trans_eq (by ring)
    have hη4 : η ^ 4 ≤ p ^ 2 * η ^ 3 := by
      have h1 : η ≤ p ^ 2 := by
        have : η ≤ 1 := by
          refine (pow_le_pow_iff_left₀ hη0 zero_le_one two_ne_zero).1 ?_
          have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (show 1 ≤ p by linarith))
            (sq_nonneg η)
          linarith
        exact this.trans (one_le_pow₀ (by linarith))
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hη0 3)
      linear_combination this
    have htri := abs_sub ((∫ ω, vecNorm (ζ + Y ω) ^ p ∂μ) - 1 - ∑ k, ϑ k)
      (Real.exp (∑ k, ϑ k) - 1 - ∑ k, ϑ k)
    rw [show ∀ a b c : ℝ, a - 1 - c - (b - 1 - c) = a - b from fun _ _ _ => by ring] at htri
    refine htri.trans ((add_le_add hmain hrest).trans ?_)
    have h1 : C2 * η ^ 4 ≤ C2 * (p ^ 2 * η ^ 3 + p ^ 4 * ∑ k, ε k ^ 4) :=
      mul_le_mul_of_nonneg_left (hη4.trans (le_add_of_nonneg_right hR2)) hC20
    have h2 := mul_nonneg (mul_nonneg hB0 hC10) (add_nonneg hR1 hR2)
    rw [hC2] at h1 ⊢
    linear_combination h1 + h2

theorem abs_integral_vecNorm_add_sum_rpow_sub_exp_le (d : ℕ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ℝ), 2 ≤ p → ∀ ζ : Vec d, vecNorm ζ = 1 →
      ∀ (g : ℕ) (Z : Fin g → Ω → Vec d) (ε : Fin g → ℝ), iIndepFun Z μ →
      (∀ k, IdentDistrib (Z k) (fun ω => -Z k ω) μ μ) →
      (∀ k, psi2Norm (fun ω => vecNorm (Z k ω)) μ ≤ ENNReal.ofReal (ε k)) →
      p ^ 2 * ∑ k, ε k ^ 2 ≤ 1 →
      Integrable (fun ω => vecNorm (ζ + ∑ k, Z k ω) ^ p) μ ∧
        |(∫ ω, vecNorm (ζ + ∑ k, Z k ω) ^ p ∂μ)
            - Real.exp (∑ k, (p / 2 * ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ
              + p * (p - 2) / 2 * ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ))|
          ≤ C * (p ^ 2 * √(∑ k, ε k ^ 2) ^ 3 + p ^ 4 * ∑ k, ε k ^ 4) := by
  obtain ⟨C, hC⟩ := abs_integral_vecNorm_add_sum_rpow_sub_exp_le_of_one_le d
  exact ⟨C, fun {Ω} _ μ _ p hp => hC μ p (by linarith)⟩

end AnomalousScaling.Fresh
