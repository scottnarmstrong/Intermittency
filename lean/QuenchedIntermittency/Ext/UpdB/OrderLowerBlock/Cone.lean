module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.TiltedMatrix
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Separation.Growth.Induction.Cone

/-! # The cone and the induction over the tilted blocks

Section 11, Step 6f (`12-order.tex:347–351`): the deterministic part. A step which follows the map
`Id + η 𝐃^{(K)}` up to a small relative error keeps the cone about the first coordinate direction
and multiplies the first coordinate by almost `1 + z`, with `z = η c*^{1/2} Λ_r'(K)`. The downward
induction gives `a_0 ≥ (9/10) exp((1 - ε') X S)`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ} [NeZero d]

/-- One step of the induction. A perturbation of relative size `κ z ≤ z/16` of the map
`Id + η 𝐃^{(K)}` keeps the cone `|ξ - (ξ·e₁) e₁| ≤ (ξ·e₁)/4` and multiplies the first coordinate by
at least `1 + (1 - κ) z`, where `z = η c*^{1/2} v` and `v = Λ_r'(K)`. -/
theorem tilted_cone_step (hd : 2 ≤ d) {cstar v η κ : ℝ} (hκ : κ ≤ 1 / 16) {ξ ξ' : Vec d}
    (ha : 0 < ξ 0) (hcone : vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4)
    (hz : 0 ≤ η * (Real.sqrt cstar * v)) (hz₁ : η * (Real.sqrt cstar * v) ≤ 1)
    (herr : vecNorm (ξ' - (ξ + η • matVecMul (tiltedStrainMatrix d cstar v) ξ)) ≤
      κ * (η * (Real.sqrt cstar * v)) * ξ 0) :
    (1 + (1 - κ) * (η * (Real.sqrt cstar * v))) * ξ 0 ≤ ξ' 0 ∧
      vecNorm (ξ' - ξ' 0 • basisVec 0) ≤ ξ' 0 / 4 := by
  set z := η * (Real.sqrt cstar * v) with hzdef
  have hl : 0 < qidirB_lambdaG d 1 := by
    unfold qidirB_lambdaG
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    positivity
  -- the two strain matrices are multiples of the same diagonal matrix
  have hmat : (z / qidirB_lambdaG d 1) • matVecMul (qidirB_strain d 1) ξ =
      η • matVecMul (tiltedStrainMatrix d cstar v) ξ := by
    ext i
    change z / _ * (Matrix.mulVec (Matrix.diagonal _) ξ) i =
      η * (Matrix.mulVec (Matrix.diagonal _) ξ) i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, hzdef]
    field_simp
  have hz' : qidirB_lambdaG d 1 * (z / qidirB_lambdaG d 1) = z := mul_div_cancel₀ _ hl.ne'
  have hcs := qigrowB_cone_step (cG := 1) (η := z / qidirB_lambdaG d 1) hd (ξ' := ξ') ha hcone
  simp only [hz', hmat] at hcs
  refine ⟨?_, (hcs hz hz₁ (herr.trans ?_)).2⟩
  · have h := (compare_abs_le_vecNorm _ 0).trans herr
    have h0 : (ξ' - (ξ + η • matVecMul (tiltedStrainMatrix d cstar v) ξ)) 0 =
        ξ' 0 - (ξ 0 + z * ξ 0) := by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tiltedStrainMatrix]
      change _ - (_ + η * (Matrix.mulVec (Matrix.diagonal _) ξ) 0) = _
      rw [Matrix.mulVec_diagonal, ite_eq_left rfl, hzdef]
      ring
    rw [h0, abs_le] at h
    linarith only [h.1]
  · have := mul_le_mul_of_nonneg_right hκ (mul_nonneg hz ha.le)
    linarith only [this]

/-- `exp((1 - ε) X) ≤ 1 + (1 - ε/2) X` for `0 ≤ X ≤ ε/2` and `ε ≤ 1`. -/
theorem exp_one_sub_mul_le {ε X : ℝ} (hε : ε ≤ 1) (hX : 0 ≤ X) (hXε : X ≤ ε / 2) :
    Real.exp ((1 - ε) * X) ≤ 1 + (1 - ε / 2) * X := by
  have hε0 : 0 ≤ ε := by linarith only [hX, hXε]
  set t := (1 - ε) * X with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith only [hε]) hX
  have htX : t ≤ X := mul_le_of_le_one_left hX (by linarith only [hε0])
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t)
    (by rw [abs_of_nonneg ht0]; linarith only [htX, hXε, hε]))).2
  have h1 : t ^ 2 ≤ X * (ε / 2) := by
    rw [sq]
    exact mul_le_mul htX (htX.trans hXε) ht0 hX
  linarith only [h, h1, ht]

/-- The induction over the blocks. `ξ j` and `E j` are the slope and the excess at the `j`-th
observation scale, `X = c_K x_*`, `η j` are the amplitudes and `v = Λ_r'(K)`. If the steps are those
of (e.ord6.step), with constant `C₉`, decay factor `q = 3^{-g/4}` and error `R = ℛ x_*`, and the top
satisfies the bound of Step 6d, then every observation is in the cone, has relative excess at most
`δ_ind X`, and `a_j ≥ (9/10) exp((1 - ε') X (S - j))`. -/
theorem tilted_block_induction (hd : 2 ≤ d) {cstar v ε' X C₉ q δ R : ℝ}
    (hε : 0 < ε') (hε₁ : ε' ≤ 1 / 4) (hX : 0 < X) (hXε : X ≤ ε' / 2) (hC : 0 ≤ C₉)
    (hq : 0 ≤ q) (hqC : C₉ * q ≤ 1 / 4) (hδ : 0 < δ) (hδC : C₉ * δ ≤ ε' / 16)
    (hRδ : R ≤ δ * X / 8) (hRε : R ≤ ε' * X / 8)
    (S : ℕ) (ξ : ℕ → Vec d) (E η : ℕ → ℝ)
    (hη : ∀ j < S, (1 - ε' / 8) * X ≤ η (j + 1) * (Real.sqrt cstar * v) ∧
      η (j + 1) * (Real.sqrt cstar * v) ≤ 1)
    (hE : 0 ≤ E S) (htop : vecNorm (ξ S - basisVec 0) + E S ≤ min (1 / 10) (δ * X / 2))
    (hstep : ∀ j < S, 0 < ξ (j + 1) 0 →
      vecNorm (ξ (j + 1) - ξ (j + 1) 0 • basisVec 0) ≤ ξ (j + 1) 0 / 4 →
      E (j + 1) ≤ δ * X * ξ (j + 1) 0 →
      vecNorm (ξ j - (ξ (j + 1) + η (j + 1) • matVecMul (tiltedStrainMatrix d cstar v) (ξ (j + 1))))
          ≤ C₉ * E (j + 1) + R * ξ (j + 1) 0 ∧
        E j ≤ C₉ * q * E (j + 1) + R * ξ (j + 1) 0) :
    ∀ j ≤ S, (9 / 10 : ℝ) * Real.exp ((1 - ε') * X * (S - j : ℕ)) ≤ ξ j 0 ∧ 0 < ξ j 0 ∧
      vecNorm (ξ j - ξ j 0 • basisVec 0) ≤ ξ j 0 / 4 ∧ E j ≤ δ * X * ξ j 0 := by
  have hδX : 0 < δ * X := mul_pos hδ hX
  intro j hj
  refine Nat.decreasingInduction ?_ ?_ hj
  · intro j hj ⟨hgain, ha, hcone, hEj⟩
    obtain ⟨hzl, hz₁⟩ := hη j hj
    set z := η (j + 1) * (Real.sqrt cstar * v) with hz
    have hXz : 3 / 4 * X ≤ z :=
      (mul_le_mul_of_nonneg_right (by linarith only [hε₁]) hX.le).trans hzl
    have hz₀ : 0 ≤ z := le_trans (by positivity) hXz
    obtain ⟨hξ, hEx⟩ := hstep j hj ha hcone hEj
    have herr : C₉ * E (j + 1) + R * ξ (j + 1) 0 ≤ ε' / 4 * z * ξ (j + 1) 0 := by
      have h1 := mul_le_mul_of_nonneg_left hEj hC
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδC hX.le) ha.le
      have h3 := mul_le_mul_of_nonneg_right hRε ha.le
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXz ha.le) hε.le
      linarith only [h1, h2, h3, h4]
    obtain ⟨ham, hconem⟩ := tilted_cone_step hd (κ := ε' / 4) (by linarith only [hε₁]) ha hcone
      hz₀ hz₁ (hξ.trans herr)
    have hfac : Real.exp ((1 - ε') * X) ≤ 1 + (1 - ε' / 4) * z := by
      refine (exp_one_sub_mul_le (by linarith only [hε₁]) hX.le hXε).trans ?_
      have h1 := mul_le_mul_of_nonneg_left hzl (by linarith only [hε₁] : 0 ≤ 1 - ε' / 4)
      have h2 : 0 ≤ ε' * X * (1 / 8 + ε' / 32) := by positivity
      linarith only [h1, h2]
    have hm : ξ (j + 1) 0 ≤ ξ j 0 := by
      have h1 : 0 ≤ (1 - ε' / 4) * z * ξ (j + 1) 0 :=
        mul_nonneg (mul_nonneg (by linarith only [hε₁]) hz₀) ha.le
      linarith only [ham, h1]
    refine ⟨?_, ha.trans_le hm, hconem, ?_⟩
    · calc
        _ = Real.exp ((1 - ε') * X) *
            (9 / 10 * Real.exp ((1 - ε') * X * (S - (j + 1) : ℕ))) := by
          rw [show (S - j : ℕ) = S - (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add,
            mul_one, Real.exp_add]
          ring
        _ ≤ (1 + (1 - ε' / 4) * z) * ξ (j + 1) 0 :=
          mul_le_mul hfac hgain (by positivity) ((Real.exp_pos _).le.trans hfac)
        _ ≤ _ := ham
    · have h1 := mul_le_mul_of_nonneg_left hEj (mul_nonneg hC hq)
      have h2 := mul_le_mul_of_nonneg_right hqC (mul_pos hδX ha).le
      have h3 := mul_le_mul_of_nonneg_right hRδ ha.le
      have h4 := mul_le_mul_of_nonneg_left hm hδX.le
      have h5 := mul_pos hδX ha
      linarith only [hEx, h1, h2, h3, h4, h5]
  · have hs := htop.trans (min_le_left _ _)
    have hs' := htop.trans (min_le_right _ _)
    have hn := vecNorm_nonneg (ξ S - basisVec 0)
    have hc := compare_abs_le_vecNorm (ξ S - basisVec 0) 0
    have h0 : (ξ S - basisVec 0 : Vec d) 0 = ξ S 0 - 1 := by
      rw [Pi.sub_apply, basisVec, Pi.single_eq_same]
    rw [h0, abs_le] at hc
    have ha : (9 / 10 : ℝ) ≤ ξ S 0 := by linarith only [hc.1, hs, hE]
    have ha₀ : 0 < ξ S 0 := by linarith only [ha]
    refine ⟨?_, ha₀, ?_, ?_⟩
    · simpa only [Nat.sub_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using ha
    · have h1 : vecNorm (ξ S - ξ S 0 • basisVec 0) ≤
          vecNorm (ξ S - basisVec 0) + |ξ S 0 - 1| := by
        have he : ξ S - ξ S 0 • basisVec 0 =
            (ξ S - basisVec 0) + (1 - ξ S 0) • basisVec 0 := by
          rw [sub_smul, one_smul]; abel
        rw [he]
        refine (chain_vecNorm_add_le _ _).trans (add_le_add_right (le_of_eq ?_) _)
        have hb : vecNorm (basisVec (0 : Fin d)) = 1 := by
          apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
          rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
        rw [chain_vecNorm_smul, hb, mul_one, abs_sub_comm]
      have h2 : |ξ S 0 - 1| ≤ vecNorm (ξ S - basisVec 0) := abs_le.2 hc
      linarith only [h1, h2, hs, hE, ha]
    · have h1 := mul_le_mul_of_nonneg_left ha hδX.le
      linarith only [hs', hn, h1, hδX]

end QuenchedIntermittency.OrderLowerBlock
