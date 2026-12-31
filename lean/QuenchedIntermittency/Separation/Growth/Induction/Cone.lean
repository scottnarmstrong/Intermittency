module

public import QuenchedIntermittency.Separation.DirField.Strain
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The strain cone and downward induction

The algebraic induction of Proposition 10.3, Step 4
(`08-separation.tex:117–119`).
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

private theorem qigrowB_transverse_le {d : ℕ} [NeZero d] (v : Vec d) :
    vecNorm (v - v 0 • basisVec 0) ≤ vecNorm v := by
  apply le_of_sq_le_sq _ (vecNorm_nonneg _)
  rw [vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
  unfold vecNormSq vecDot
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    simpa [basisVec] using mul_self_nonneg (v 0)
  · simp [basisVec, hi]

/-- A perturbation of size at most `z a / 16` of the strain map preserves the
cone about the first coordinate and amplifies that coordinate by at least
`1 + 15 z / 16`, where `z = λ_G η`. -/
theorem qigrowB_cone_step {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cG η : ℝ}
    {ξ ξ' : Vec d} (ha : 0 < ξ 0)
    (hcone : vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4) :
    let z := qidirB_lambdaG d cG * η
    0 ≤ z → z ≤ 1 →
    vecNorm (ξ' - (ξ + η • matVecMul (qidirB_strain d cG) ξ)) ≤ z * ξ 0 / 16 →
    (1 + 15 / 16 * z) * ξ 0 ≤ ξ' 0 ∧
      vecNorm (ξ' - ξ' 0 • basisVec 0) ≤ ξ' 0 / 4 := by
  intro z hz hz₁ herr
  let v := ξ' - (ξ + η • matVecMul (qidirB_strain d cG) ξ)
  let p := z / ((d : ℝ) - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ p := div_nonneg hz (by linarith)
  have hpz : p ≤ z := div_le_self hz (by linarith)
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr (hpz.trans hz₁)
  have hv : ∀ i, v i =
      ξ' i - (ξ i + (if i = 0 then z else -p) * ξ i) := by
    intro i
    simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, qidirB_strain]
    change _ - (_ + η * (Matrix.mulVec (Matrix.diagonal _) ξ) i) = _
    rw [Matrix.mulVec_diagonal]
    split_ifs with hi <;> dsimp only [p, z] <;> ring
  have hlong : (1 + 15 / 16 * z) * ξ 0 ≤ ξ' 0 := by
    have h := (compare_abs_le_vecNorm v 0).trans herr
    rw [hv, ite_eq_left rfl, abs_le] at h
    linarith only [h.1]
  refine ⟨hlong, ?_⟩
  have htrans : ξ' - ξ' 0 • basisVec 0 =
      (1 - p) • (ξ - ξ 0 • basisVec 0) + (v - v 0 • basisVec 0) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [basisVec]
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, hi,
        Pi.single_eq_of_ne hi, ite_false, mul_zero, sub_zero, hv]
      ring
  rw [htrans]
  calc
    _ ≤ (1 - p) * vecNorm (ξ - ξ 0 • basisVec 0) + vecNorm (v - v 0 • basisVec 0) := by
      have h := chain_vecNorm_add_le ((1 - p) • (ξ - ξ 0 • basisVec 0)) (v - v 0 • basisVec 0)
      rw [chain_vecNorm_smul, abs_of_nonneg hp₁] at h
      exact h
    _ ≤ (1 - p) * (ξ 0 / 4) + z * ξ 0 / 16 :=
      add_le_add (mul_le_mul_of_nonneg_left hcone hp₁) ((qigrowB_transverse_le v).trans herr)
    _ ≤ ξ' 0 / 4 := by nlinarith only [hlong, mul_nonneg hp ha.le, mul_nonneg hz ha.le]

private theorem qigrowB_exp_le_gain {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    Real.exp (z / 4) ≤ 1 + 15 / 16 * z := by
  have hb : 0 < 1 + 15 / 16 * z := by linarith
  apply (Real.le_log_iff_exp_le hb).1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hlog
  have h : (1 + 15 / 16 * z)⁻¹ ≤ 1 - z / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hb]
    nlinarith only [hz, mul_nonneg hz (sub_nonneg.mpr hz₁)]
  linarith only [hlog, h]

/-- With the two errors of (e.sep.step) and the top error of Step 4, every
observation retains the cone and relative excess. The first slope is at
least `(9/10) exp(c_l x_K S/4)`. Indices run downward from `S` to `0`. -/
theorem qigrowB_induction {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cG X cₗ C₀ R : ℝ}
    (hX : 0 ≤ X) (hX₁ : X ≤ 1 / 10) (hcₗ : 0 < cₗ) (hC₀ : 1 ≤ C₀)
    {g : ℤ} (hg : C₀ * (3 : ℝ) ^ (-((g : ℝ) / 4)) ≤ 1 / 4)
    (S : ℕ) (ξ : ℕ → Vec d) (E η : ℕ → ℝ)
    (hE : ∀ j ≤ S, 0 ≤ E j)
    (hη : ∀ j < S, cₗ * X ≤ qidirB_lambdaG d cG * η (j + 1) ∧
      qidirB_lambdaG d cG * η (j + 1) ≤ 1)
    (htop : vecNorm (ξ S - basisVec 0) + E S ≤ R * X) :
    let δ := min 1 (cₗ / (32 * C₀))
    let ε := min (δ / 8) (cₗ / 32)
    let a (j : ℕ) := ξ j 0
    let dj (j : ℕ) := E j / a j
    R ≤ ε →
    (∀ j < S, 0 < a (j + 1) → vecNorm (ξ (j + 1) - a (j + 1) • basisVec 0) ≤ a (j + 1) / 4 →
      dj (j + 1) ≤ X →
      vecNorm (ξ j - (ξ (j + 1) + η (j + 1) • matVecMul (qidirB_strain d cG) (ξ (j + 1)))) ≤
        (C₀ * dj (j + 1) + R * X) * a (j + 1) ∧
      E j ≤ (C₀ * (3 : ℝ) ^ (-((g : ℝ) / 4)) * dj (j + 1) + R * X) * a (j + 1)) →
    (∀ j ≤ S, (9 / 10 : ℝ) * Real.exp (cₗ * X * (S - j : ℕ) / 4) ≤ a j ∧
      0 < a j ∧ vecNorm (ξ j - a j • basisVec 0) ≤ a j / 4 ∧ dj j ≤ δ * X) := by
  intro δ ε a dj hR hstep
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hδ₀ : 0 < δ := lt_min one_pos (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hε₁ : ε ≤ δ / 8 := min_le_left ..
  have hε₂ : ε ≤ cₗ / 32 := min_le_right ..
  have hδC : C₀ * δ ≤ cₗ / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * C₀)).mp (min_le_right 1 (cₗ / (32 * C₀)))
    linarith only [h]
  have hRX : R * X ≤ ε * X := mul_le_mul_of_nonneg_right hR hX
  have hRX₁ : R * X ≤ 1 / 10 := hRX.trans
    ((mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith only [hε₁, hδ₁]) hX).trans
      ((one_mul X).le.trans hX₁))
  intro j hj
  refine Nat.decreasingInduction ?_ ?_ hj
  · intro j hj ih
    obtain ⟨hgain, ha, hcone, hdj⟩ := ih
    obtain ⟨hz, hz₁⟩ := hη j hj
    let z := qidirB_lambdaG d cG * η (j + 1)
    have hz₀ : 0 ≤ z := (mul_nonneg hcₗ.le hX).trans hz
    obtain ⟨hξ, hEx⟩ := hstep j hj ha hcone
      (hdj.trans (mul_le_of_le_one_left hX hδ₁))
    have herr : (C₀ * dj (j + 1) + R * X) * a (j + 1) ≤ z * a (j + 1) / 16 := by
      have hh := mul_le_mul_of_nonneg_left hdj hC.le
      have hδX := mul_le_mul_of_nonneg_right hδC hX
      have hεX := mul_le_mul_of_nonneg_right hε₂ hX
      calc
        _ ≤ (z / 16) * a (j + 1) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hh, hδX, hεX, hRX, hz]) ha.le
        _ = _ := by ring
    obtain ⟨ham, hconem⟩ := qigrowB_cone_step hd ha hcone hz₀ hz₁ (hξ.trans herr)
    have hm : a (j + 1) ≤ a j :=
      (le_mul_of_one_le_left ha.le (by linarith only [hz₀])).trans ham
    have hm₀ := ha.trans_le hm
    have hc : Real.exp (cₗ * X / 4) ≤ 1 + 15 / 16 * z :=
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz (by norm_num))).trans
        (qigrowB_exp_le_gain hz₀ hz₁)
    refine ⟨?_, hm₀, hconem, (div_le_iff₀ hm₀).2 ?_⟩
    · calc
        _ = Real.exp (cₗ * X / 4) * ((9 / 10) * Real.exp (cₗ * X * (S - (j + 1) : ℕ) / 4)) := by
          have he : (S - j : ℕ) = S - (j + 1) + 1 := by omega
          rw [he, Nat.cast_add, Nat.cast_one, mul_add, add_div, mul_one, Real.exp_add]
          ring
        _ ≤ (1 + 15 / 16 * z) * a (j + 1) := mul_le_mul hc hgain (by positivity) (by linarith only [hz₀])
        _ ≤ _ := ham
    · have hq : 0 ≤ C₀ * (3 : ℝ) ^ (-((g : ℝ) / 4)) := by positivity
      have hsmall : C₀ * (3 : ℝ) ^ (-((g : ℝ) / 4)) * dj (j + 1) + R * X ≤ δ * X := by
        have h1 := mul_le_mul hdj hg hq (mul_nonneg hδ₀.le hX)
        have h2 := mul_le_mul_of_nonneg_right hε₁ hX
        nlinarith only [h1, h2, hRX, mul_nonneg hδ₀.le hX]
      exact hEx.trans ((mul_le_mul_of_nonneg_right hsmall ha.le).trans
        (mul_le_mul_of_nonneg_left hm (mul_nonneg hδ₀.le hX)))
  ·
    have hξ := (le_add_of_nonneg_right (hE S le_rfl) :
      vecNorm (ξ S - basisVec 0) ≤ _).trans htop
    have hcoord := (compare_abs_le_vecNorm (ξ S - basisVec 0) 0).trans hξ
    have hcoord' : |a S - 1| ≤ R * X := by simpa [a, basisVec] using hcoord
    have ha : (9 / 10 : ℝ) ≤ a S := by linarith only [(abs_le.mp hcoord').1, hRX₁]
    have ha₀ : 0 < a S := (by norm_num : (0 : ℝ) < 9 / 10).trans_le ha
    have ht : ξ S - a S • basisVec 0 =
        (ξ S - basisVec 0) - (ξ S - basisVec 0 : Vec d) 0 • basisVec 0 := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
      rw [show (basisVec (0 : Fin d)) 0 = 1 by simp [basisVec]]
      ring
    have hcone : vecNorm (ξ S - a S • basisVec 0) ≤ a S / 4 := by
      rw [ht]
      have h := (qigrowB_transverse_le (ξ S - basisVec 0)).trans hξ
      linarith only [h, hRX₁, ha]
    have hES : E S ≤ R * X :=
      (le_add_of_nonneg_left (vecNorm_nonneg _)).trans htop
    refine ⟨?_, ha₀, hcone, (div_le_iff₀ ha₀).2 ?_⟩
    · simpa only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one] using ha
    · have hδX := mul_le_mul_of_nonneg_right hε₁ hX
      have h := mul_le_mul_of_nonneg_left ha (mul_nonneg hδ₀.le hX)
      linarith only [hES, hRX, hδX, h, mul_nonneg hδ₀.le hX]

end QuenchedIntermittency.Separation
