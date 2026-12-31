module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Constants.Order.Arithmetic
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Block.Defect12.Setup
import AnomalousScaling.Fresh.Fresh.Concentration
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Sampling
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# The reduction of Lemma `l.blk.defect` to the moments of `w`, `r_i`, `χ_V` and `φ_V`

AZ `sections/10-block.tex`. Step 1 (`10:66-72`): by (e.blk.identity), the moments of
`|(Q_{V,y} - I - T_y)ξ|` for the coordinate vectors `ξ` bound those of `|D_y|`. Step 4
(`10:183-187`): (e.blk.moments) gives `‖𝒮‖_{L^q} ≤ C √(qγ)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Block

/-- **Step 1** (`10:66-72`): if `‖(Q_{V,y} - I - T_y)e_j‖_{L^q} ≤ B √(qγ)` for `q ∈ [2,16p]`,
then `‖|D_y|‖_{L^q} ≤ C (B + 1) √(qγ)` for `q ∈ [1,16p]`, where
`D_y = Q_{V,y} - Q_{y+□_{L₀}}(I + T_y)`, `L₀ = n + 2` and `V = 3^n z + □_{L₀+g}`. -/
theorem blk_exists_defect_reduction_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * Real.sqrt γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z z' : Fin d → ℤ) (hl : n + 2 ≤ n + 2 + (g : ℤ))
      (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
      (hD : MeasurableSet (cube (latticePt n z' : Vec d) n) ∧
        cube (latticePt n z' : Vec d) n ⊆ cube (latticePt n z) (n + 2 + (g : ℤ)) ∧
        0 < volume (cube (latticePt n z' : Vec d) n)) (B : ℝ), 0 ≤ B →
      let Q : (ℤ → ShellField d) → Mat d := cellMatrix M.nu_pos hl hz
      let T : (ℤ → ShellField d) → Mat d :=
        freshMatrix M (latticePt n z) (n + 2 + (g : ℤ)) g (cube (latticePt n z') n) hD
      let Qc : (ℤ → ShellField d) → Mat d := innerMatrix M.nu_pos (n + 2) (latticePt n z')
      (∀ j : Fin d, ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ vecNorm (matVecMul (Q ω - 1 - T ω) (basisVec j))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (B * Real.sqrt (q * γ))) →
      ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (C * (B + 1) * Real.sqrt (q * γ)) := by
  obtain ⟨Cs, δs, hCs, hδs, hshell⟩ :=
    Fresh.exists_freshMatrix_shell_ratio d (B := 1) hcstar
  obtain ⟨δ, hδ, hδmax, hsmall⟩ :=
    blk_exists_range_smallness_of_sqrt_bound d κ hκ J₀ 1 1 one_pos one_pos
  obtain ⟨Ci, γi, hCi, hγi, hinner⟩ := Fresh.inner_norm_moment d cstar hcstar
  let Cf : ℝ := (d : ℝ) ^ 2 * Real.sqrt 48 * Cs
  set K : ℝ := (d : ℝ) ^ 2 + Ci + 16 * Ci * Cf with hK
  have hCi0 : 0 ≤ Ci := zero_le_one.trans hCi
  have hCf0 : 0 ≤ Cf := by dsimp only [Cf]; positivity
  have hK0 : 0 < K := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    rw [hK]
    positivity
  refine ⟨Real.sqrt 2 * K, min δ (min δs γi), mul_pos (Real.sqrt_pos.2 two_pos) hK0,
    lt_min hδ (lt_min hδs hγi.1), (min_le_left _ _).trans hδmax, ?_⟩
  intro γ p hγ hγle hp hpsγ M hM hrot n g hg hgh z z' hl hz hD B hB Q T Qc hv
  have hpγg : p * γ * g ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (hsmall γ p hγ (hγle.trans (min_le_left _ _)) hpsγ g hgh).1
    nlinarith only [Nat.cast_nonneg (α := ℝ) g, sq_nonneg (g : ℝ)]
  have hγg : γ * g ≤ 1 := by
    exact (le_mul_of_one_le_left (show 0 ≤ γ * g by positivity) hp).trans
      (by rwa [← mul_assoc])
  have hfr : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (T ω)) M.P.toMeasure ≤
      ENNReal.ofReal (Cf * Real.sqrt (γ * g)) := by
    refine (Fresh.psi2Norm_freshMatrix_le_of_shells M hM _ _ g _ hD
      (show 0 ≤ Cs * Real.sqrt γ by positivity) fun k hk ↦ ?_).trans_eq ?_
    · exact (hshell γ hγ (hγle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        M hM _ g hγg k hk).2 _ _ hD.1 hD.2.1 hD.2.2
    · congr 1
      dsimp only [Cf]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48), Real.sqrt_mul hγ.le]
      ring
  have hTm : AEMeasurable T M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ g _ hD).1
  have hQm : Measurable fun ω ↦ (Q ω : Fin d → Fin d → ℝ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos hl hz i j
  have hQcm : Measurable fun ω ↦ (Qc ω : Fin d → Fin d → ℝ) :=
    AnomalousScaling.Fresh.measurable_innerMatrix M.nu_pos (n + 2) (latticePt n z')
  have htm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (T ω)) M.P.toMeasure :=
    blk_aestronglyMeasurable_norm hTm
  have ham : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (Qc ω - 1)) M.P.toMeasure :=
    blk_aestronglyMeasurable_norm (A := fun ω ↦ Qc ω - 1)
      (hQcm.sub_const (1 : Mat d)).aemeasurable
  have hDm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω)))
      M.P.toMeasure :=
    blk_aestronglyMeasurable_norm (blk_aemeasurable_pair (fun A B ↦ A - B)
      (continuous_fst.sub continuous_snd) hQm.aemeasurable
      (blk_aemeasurable_pair (fun A B ↦ A * (1 + B))
        (continuous_fst.matrix_mul (continuous_const.add continuous_snd)) hQcm.aemeasurable hTm))
  -- the bound for `q ≥ 2`
  have hmain : ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
      eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
        M.P.toMeasure ≤ ENNReal.ofReal (K * (B + 1) * Real.sqrt (q * γ)) := by
    intro q hq hqp
    have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by linarith only [hq])
    set a : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (Qc ω - 1) with ha
    set t : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (T ω) with ht
    set v : Fin d → (ℤ → ShellField d) → ℝ :=
      fun j ω ↦ vecNorm (matVecMul (Q ω - 1 - T ω) (basisVec j)) with hvdef
    have hpt : ∀ ω, matrixOperatorNorm (Q ω - Qc ω * (1 + T ω)) ≤
        (d : ℝ) * (∑ j, v j ω) + (a ω + a ω * t ω) := by
      intro ω
      set X := Q ω - 1 - T ω with hX
      set Y := (Qc ω - 1) * (1 + T ω) with hY
      have hD' : Q ω - Qc ω * (1 + T ω) - X = (-1 : ℝ) • Y := by
        rw [hX, hY, neg_one_smul, sub_mul, one_mul, mul_add, mul_one]
        abel
      have h1 := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
        (Q ω - Qc ω * (1 + T ω)) X
      rw [hD', blk_matrixOperatorNorm_smul, abs_neg, abs_one, one_mul] at h1
      have h2 : matrixOperatorNorm X ≤ (d : ℝ) * ∑ j, v j ω := by
        refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry
          X).trans ?_
        have hentry : ∀ i j, |X i j| ≤ v j ω := by
          intro i j
          have h : matVecMul X (basisVec j) i = X i j := by
            simp only [matVecMul, basisVec_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← h]
          refine (sq_le_sq₀ (abs_nonneg _) (vecNorm_nonneg _)).1 ?_
          rw [sq_abs, vecNorm_sq_eq_vecNormSq, sq]
          exact Finset.single_le_sum
            (f := fun k ↦ matVecMul X (basisVec j) k * matVecMul X (basisVec j) k)
            (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : matrixOperatorNorm Y ≤ a ω + a ω * t ω := by
        have hY' : Y = (Qc ω - 1) + (Qc ω - 1) * T ω := by rw [hY, mul_add, mul_one]
        have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub Y (Qc ω - 1)
        rw [show Y - (Qc ω - 1) = (Qc ω - 1) * T ω by rw [hY']; abel] at h
        exact h.trans (add_le_add le_rfl (matrixOperatorNorm_mul_le _ _))
      linarith only [h1, h2, h3]
    have hsq0 : 0 ≤ Real.sqrt (q * γ) := Real.sqrt_nonneg _
    have hin : ∀ r : ℝ, 1 ≤ r → eLpNorm a (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (Ci * Real.sqrt (r * γ)) := fun r hr' ↦
      ((hinner γ M hM hrot (hγle.trans ((min_le_right _ _).trans (min_le_right _ _)))).2 (n + 2) (latticePt n z')).2 r hr'
    have h2q : (1 : ℝ) ≤ 2 * q := by linarith only [hq]
    have htq : eLpNorm t (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt (2 * q) * (Cf * Real.sqrt (γ * g))) := by
      have hne : ENNReal.ofReal (2 * q) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        linarith only [h2q]
      rw [eLpNorm_eq_eLpNorm' hne ENNReal.ofReal_ne_top htm,
        ENNReal.toReal_ofReal (by linarith only [h2q]),
        ENNReal.ofReal_mul (p := 2 * Real.sqrt (2 * q)) (by positivity)]
      exact (AnomalousScaling.SubGaussian.eLpNorm'_le_psi2Norm h2q).trans (mul_le_mul_right hfr _)
    have hqγg : q * γ * g ≤ 16 := by
      calc q * γ * g ≤ (16 * p) * γ * g := by gcongr
        _ = 16 * (p * γ * g) := by ring
        _ ≤ 16 := by linarith only [hpγg]
    have hat : eLpNorm (fun ω ↦ a ω * t ω) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (16 * Ci * Cf * Real.sqrt (q * γ)) := by
      have : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
          (ENNReal.ofReal q) := by
        refine ⟨?_⟩
        rw [← ENNReal.ofReal_inv_of_pos (by linarith only [h2q]),
          ← ENNReal.ofReal_inv_of_pos (by linarith only [hq]),
          ← ENNReal.ofReal_add (inv_nonneg.2 (by linarith only [h2q]))
            (inv_nonneg.2 (by linarith only [h2q]))]
        congr 1
        have : q ≠ 0 := by linarith only [hq]
        field_simp
        norm_num
      have hH := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * q))
        (q := ENNReal.ofReal (2 * q)) (r := ENNReal.ofReal q) (μ := M.P.toMeasure)
        (f := t) (φ := a) ham htm
      refine hH.trans ((mul_le_mul' (hin _ h2q) htq).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg hCi0 (Real.sqrt_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq0 : 0 ≤ q := by linarith only [hq]
      have hroot : Real.sqrt (2 * q * γ) * (Real.sqrt (2 * q) * Real.sqrt (γ * g)) =
          2 * Real.sqrt (q * γ) * Real.sqrt (q * γ * g) := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * q),
          ← Real.sqrt_mul (by positivity : 0 ≤ 2 * q * γ),
          show 2 * q * γ * (2 * q * (γ * g)) = 4 * (q * γ * (q * γ * g)) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
          Real.sqrt_mul (by positivity : 0 ≤ q * γ), ← mul_assoc]
      calc Ci * Real.sqrt (2 * q * γ) * (2 * Real.sqrt (2 * q) * (Cf * Real.sqrt (γ * g)))
          = 2 * Ci * Cf * (Real.sqrt (2 * q * γ) *
              (Real.sqrt (2 * q) * Real.sqrt (γ * g))) := by ring
        _ = 4 * Ci * Cf * Real.sqrt (q * γ * g) * Real.sqrt (q * γ) := by rw [hroot]; ring
        _ ≤ 16 * Ci * Cf * Real.sqrt (q * γ) :=
          by
            have hsqrt : Real.sqrt (q * γ * g) ≤ 4 :=
              (Real.sqrt_le_left (by norm_num)).2 (hqγg.trans_eq (by norm_num))
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4 * Ci * Cf by positivity)) hsq0).trans_eq
                (by ring)
    have hsum : eLpNorm (fun ω ↦ (d : ℝ) * ∑ j, v j ω) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal ((d : ℝ) ^ 2 * B * Real.sqrt (q * γ)) := by
      have h1 : eLpNorm (∑ j, v j) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal ((d : ℝ) * (B * Real.sqrt (q * γ))) := by
        refine (eLpNorm_sum_le hq1).trans ((Finset.sum_le_sum fun j _ ↦ hv j q hq hqp).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have h2 : (fun ω ↦ (d : ℝ) * ∑ j, v j ω) = (d : ℝ) • ∑ j, v j := by
        funext ω
        rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [h2, eLpNorm_const_smul, Real.enorm_natCast]
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact congrArg _ (by ring)
    have hmono := eLpNorm_mono_real (p := ENNReal.ofReal q) hDm
      (g := fun ω ↦ (d : ℝ) * (∑ j, v j ω) + (a ω + a ω * t ω)) fun ω ↦ by
        rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
        exact hpt ω
    refine hmono.trans ?_
    refine (eLpNorm_add_le (f := fun ω ↦ (d : ℝ) * ∑ j, v j ω)
      (g := fun ω ↦ a ω + a ω * t ω) hq1).trans ?_
    refine (add_le_add hsum ((eLpNorm_add_le (f := a) (g := fun ω ↦ a ω * t ω) hq1).trans
      (add_le_add (hin q (by linarith only [hq])) hat))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (Ci + 16 * Ci * Cf) * B * Real.sqrt (q * γ) := by positivity
    have h2 : 0 ≤ (d : ℝ) ^ 2 * Real.sqrt (q * γ) := by positivity
    rw [hK]
    nlinarith only [h1, h2]
  intro q hq hqp
  have hKB : 0 ≤ K * (B + 1) := mul_nonneg hK0.le (by linarith only [hB])
  have h2p : (2 : ℝ) ≤ 16 * p := by linarith only [hp]
  rcases le_or_gt 2 q with h2 | h2
  · refine (hmain q h2 hqp).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [mul_assoc]
    exact le_mul_of_one_le_left hKB (Real.one_le_sqrt.2 one_le_two)
  · refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h2.le)).trans
      ((hmain 2 le_rfl h2p).trans (ENNReal.ofReal_le_ofReal ?_))
    have h3 : Real.sqrt (2 * γ) ≤ Real.sqrt 2 * Real.sqrt (q * γ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hγ.le hq) zero_le_two)
    exact (mul_le_mul_of_nonneg_left h3 hKB).trans_eq (by ring)

theorem blk_exists_defect_reduction (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z z' : Fin d → ℤ) (hl : n + 2 ≤ n + 2 + (g : ℤ))
      (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
      (hD : MeasurableSet (cube (latticePt n z' : Vec d) n) ∧
        cube (latticePt n z' : Vec d) n ⊆ cube (latticePt n z) (n + 2 + (g : ℤ)) ∧
        0 < volume (cube (latticePt n z' : Vec d) n)) (B : ℝ), 0 ≤ B →
      let Q : (ℤ → ShellField d) → Mat d := cellMatrix M.nu_pos hl hz
      let T : (ℤ → ShellField d) → Mat d :=
        freshMatrix M (latticePt n z) (n + 2 + (g : ℤ)) g (cube (latticePt n z') n) hD
      let Qc : (ℤ → ShellField d) → Mat d := innerMatrix M.nu_pos (n + 2) (latticePt n z')
      (∀ j : Fin d, ∀ q : ℝ, 2 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ vecNorm (matVecMul (Q ω - 1 - T ω) (basisVec j))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (B * Real.sqrt (q * γ))) →
      ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (C * (B + 1) * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ :=
    blk_exists_defect_reduction_of_sqrt_bound d hd cstar hcstar.1 κ hκ.1 J₀
  refine ⟨C, 1, hC, one_pos, le_rfl, fun c hc hc1 ↦
    ⟨γ₀, hγ₀, hγ₀max, fun γ p hr ↦ ?_⟩⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ.1 hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 (one_le_two.trans hr.2.2.1) hpsγ

/-- **Step 4** (`10:183-187`): (e.blk.moments) implies `‖χ_V + φ_V + ∑ r_i‖_{L^q} ≤ C √(qγ)`.
Here `m = n + 2 + g`, the sum is over `r_{n+1}, …, r_{m-1}`, `r_{n+1}` has the weight
`υ_{-1} = 1`, and `r_{n+2+t}` the weight `υ_t = (1+t)e^{-t/K} + √γ`. -/
theorem blk_exists_sum_moments_of_sqrt_bound (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) (A K : ℝ) (hA : 0 ≤ A)
    (hK : 0 < K) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → p * Real.sqrt γ ≤ 1 →
    ∀ s : ℝ, 0 ≤ s → s * J₀ ≤ 1 / 128 →
    ∀ (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n : ℤ) (r : ℤ → Ω → ℝ) (χ φ : Ω → ℝ)
      (q : ℝ), 2 ≤ q → q ≤ 16 * p →
      let tail : ℝ := A * (q * γ) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) * (3 : ℝ) ^ (s * g)
      eLpNorm (r (n + 1)) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (A * Real.sqrt (q * γ) + tail) →
      (∀ t : ℕ, t < g → eLpNorm (r (n + 2 + t)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (A * Real.sqrt (q * γ) *
          ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ) + tail)) →
      eLpNorm χ (ENNReal.ofReal q) μ + eLpNorm φ (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (A * Real.sqrt (q * γ)) →
      eLpNorm (fun ω ↦ χ ω + φ ω + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), r i ω)
          (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  have hsummable : Summable fun t : ℕ ↦ (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) := by
    set e : ℝ := Real.exp (-1 / K) with he
    have he1 : ‖e‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hK)
    have h := (summable_geometric_of_norm_lt_one he1).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 he1)
    refine h.congr fun t ↦ ?_
    have hpow : e ^ t = Real.exp (-(t : ℝ) / K) := by
      rw [he, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [pow_one, hpow]
    ring
  set Υ : ℝ := ∑' t : ℕ, (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) with hΥ
  have hυ0 : ∀ t : ℕ, 0 ≤ (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) := fun t ↦ by positivity
  have hΥ0 : 0 ≤ Υ := tsum_nonneg hυ0
  set E : ℝ := 4 * (1 + (J₀ : ℝ)) ^ 4 * 3 ^ (1 / 128 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set C : ℝ := A * (2 + Υ + J₀ + E) + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ A * (2 + Υ + J₀ + E) := mul_nonneg hA (by positivity)
    linarith only [hC, this]
  obtain ⟨γ₁, hγ₁, -, hthr₁⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (a := 1 / 2) (by norm_num) 1 (c' := 1) one_pos
  obtain ⟨γ₂, hγ₂, -, hthr₂⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (a := 31 / 128) (by norm_num) 4 (c' := 1) one_pos
  refine ⟨C, min (min γ₁ γ₂) (1 / 256), hC0, lt_min (lt_min hγ₁ hγ₂) (by norm_num),
    min_le_right _ _, ?_⟩
  intro γ p hγ hγle hpsγ s hs hsJ g hg hgh Ω _ μ n r χ φ q hq hqp tail hbot hr' hχφ
  have hγ256 : γ ≤ 1 / 256 := hγle.trans (min_le_right _ _)
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have h4 : 4 ≤ h := Range.four_le_block_length hγ hγ256 hκ.1 hh
  have hhceil : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ := hh
  have h1 := (hthr₁ γ hγ (hγle.trans ((min_le_left _ _).trans (min_le_left _ _))) h hhceil).2
  have h2 := (hthr₂ γ hγ (hγle.trans ((min_le_left _ _).trans (min_le_right _ _))) h hhceil).2
  rw [Real.rpow_one] at h1
  have h4R : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hgR : (g : ℝ) ≤ J₀ * h := by
    have : (g : ℤ) ≤ (J₀ : ℤ) * (h : ℤ) := by rw [hh]; exact hgh
    exact_mod_cast this
  have hqγ0 : 0 ≤ q * γ := mul_nonneg (by linarith only [hq]) hγ.le
  set σ : ℝ := Real.sqrt (q * γ) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσσ : σ * σ = q * γ := Real.mul_self_sqrt hqγ0
  -- the sizes of the two remainders
  have hυγ : (g : ℝ) * Real.sqrt γ ≤ J₀ := by
    rw [Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hgR (Real.rpow_nonneg hγ.le _)).trans ?_
    rw [mul_assoc, mul_comm (h : ℝ)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1
  have hσγ : σ ≤ 4 * γ ^ (1 / 4 : ℝ) := by
    have hpγ : p * γ ≤ Real.sqrt γ := by
      have := mul_le_mul_of_nonneg_right hpsγ (Real.sqrt_nonneg γ)
      rwa [mul_assoc, Real.mul_self_sqrt hγ.le, one_mul] at this
    have hsq : (4 * γ ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt γ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hγ.le, Real.sqrt_eq_rpow]
      norm_num
    refine (sq_le_sq₀ hσ0 (by positivity)).1 ?_
    rw [hsq, sq, hσσ]
    have h := mul_le_mul_of_nonneg_right hqp hγ.le
    linarith only [h, hpγ]
  have h3s : (3 : ℝ) ^ (s * g) ≤ 3 ^ (1 / 128 : ℝ) * γ ^ (-(1 / 128) : ℝ) := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (AnomalousScaling.Constants.three_rpow_mul_block_length_le hγ (hγ256.trans (by norm_num)) hκ.2.le
        hhceil (by norm_num : (0 : ℝ) ≤ 1 / 128))
    refine (mul_le_mul_of_nonneg_left hgR hs).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsJ (Nat.cast_nonneg _)
  have htail : ((g : ℝ) + 1) * tail ≤ A * E * σ := by
    have hg1 : (1 : ℝ) + g ≤ (1 + J₀) * h := by
      nlinarith only [hgR, h4R]
    have hpow : ((g : ℝ) + 1) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) ≤ ((1 + J₀) * h) ^ 4 := by
      have h0 : (0 : ℝ) < 1 + g := by positivity
      have h1g : (1 : ℝ) ≤ 1 + g := le_add_of_nonneg_right (Nat.cast_nonneg _)
      have he : ((g : ℝ) + 1) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) = (1 + (g : ℝ)) ^ (7 / 2 : ℝ) := by
        rw [add_comm (g : ℝ) 1, show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add h0,
          Real.rpow_one]
      rw [he]
      refine (Real.rpow_le_rpow_of_exponent_le h1g (by norm_num : (7 / 2 : ℝ) ≤ (4 : ℕ))).trans ?_
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ h0.le hg1 4
    have hγpow : γ ^ (1 / 4 : ℝ) * γ ^ (-(1 / 128) : ℝ) = γ ^ (31 / 128 : ℝ) := by
      rw [← Real.rpow_add hγ]
      norm_num
    have h2' : γ ^ (31 / 128 : ℝ) * (h : ℝ) ^ 4 ≤ 1 := by
      rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    have hmain : σ * (((g : ℝ) + 1) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)) * 3 ^ (s * g) ≤ E := by
      calc _ ≤ (4 * γ ^ (1 / 4 : ℝ)) * ((1 + J₀) * h) ^ 4 *
            (3 ^ (1 / 128 : ℝ) * γ ^ (-(1 / 128) : ℝ)) :=
            mul_le_mul (mul_le_mul hσγ hpow (by positivity) (by positivity)) h3s
              (by positivity) (by positivity)
        _ = E * (γ ^ (31 / 128 : ℝ) * (h : ℝ) ^ 4) := by
          rw [hE, ← hγpow, mul_pow]
          ring
        _ ≤ E := mul_le_of_le_one_right hE0 h2'
    have h := mul_le_mul_of_nonneg_left hmain (mul_nonneg hA hσ0)
    calc ((g : ℝ) + 1) * tail
        = A * σ * (σ * (((g : ℝ) + 1) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ)) * 3 ^ (s * g)) := by
          simp only [tail]
          rw [← hσσ]
          ring
      _ ≤ A * σ * E := h
      _ = A * E * σ := by ring
  have htail0 : 0 ≤ tail :=
    mul_nonneg (mul_nonneg (mul_nonneg hA hqγ0) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg zero_le_three _)
  -- the sum
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by linarith only [hq])
  have hsplit : ∀ F : ℤ → ℝ≥0∞, ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), F i =
      F (n + 1) + ∑ t ∈ Finset.range g, F (n + 2 + t) := by
    intro F
    have himage : Finset.Icc (n + 1) (n + 1 + g) =
        insert (n + 1) ((Finset.range g).image fun t : ℕ ↦ n + 2 + (t : ℤ)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hi
        by_cases h : i = n + 1
        · exact Or.inl h
        · exact Or.inr ⟨(i - (n + 2)).toNat, by omega, by omega⟩
      · rintro (h | ⟨t, ht, h⟩) <;> omega
    rw [himage, Finset.sum_insert, Finset.sum_image]
    · intro a _ b _ hab
      simpa using hab
    · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro t _
      omega
  have hterm : ∀ t : ℕ, 0 ≤ A * σ *
      ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ) + tail := fun t ↦
    add_nonneg (mul_nonneg (mul_nonneg hA hσ0)
      (add_nonneg (hυ0 t) (Real.sqrt_nonneg _))) htail0
  have hbot0 : 0 ≤ A * σ + tail := add_nonneg (mul_nonneg hA hσ0) htail0
  have hR : ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), eLpNorm (r i) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((A * σ + tail) + ∑ t ∈ Finset.range g, (A * σ *
        ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ) + tail)) := by
    rw [hsplit, ENNReal.ofReal_add hbot0 (Finset.sum_nonneg fun t _ ↦ hterm t),
      ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hterm t]
    exact add_le_add hbot (Finset.sum_le_sum fun t ht ↦ hr' t (Finset.mem_range.1 ht))
  have hreal : (A * σ + tail) + ∑ t ∈ Finset.range g, (A * σ *
        ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ) + tail) ≤
      A * σ * (1 + Υ + J₀) + A * E * σ := by
    have hS : ∑ t ∈ Finset.range g, (1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) ≤ Υ :=
      hsummable.sum_le_tsum _ fun t _ ↦ hυ0 t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (add_le_add hS hυγ) (mul_nonneg hA hσ0)
    linarith only [h, htail]
  have heq : (fun ω ↦ χ ω + φ ω + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), r i ω) =
      χ + φ + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), r i := by
    funext ω
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [heq]
  refine (eLpNorm_add_le hq1).trans ((add_le_add ((eLpNorm_add_le hq1).trans hχφ)
    ((eLpNorm_sum_le hq1).trans (hR.trans (ENNReal.ofReal_le_ofReal hreal)))).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hA hσ0) (add_nonneg (mul_nonneg (mul_nonneg hA hσ0)
    (by positivity)) (mul_nonneg (mul_nonneg hA hE0) hσ0))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hC]
  linarith only [hσ0]

theorem blk_exists_sum_moments (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) (A K : ℝ) (hA : 0 ≤ A)
    (hK : 0 < K) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ s : ℝ, 0 ≤ s → s * J₀ ≤ 1 / 128 →
    ∀ (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n : ℤ) (r : ℤ → Ω → ℝ) (χ φ : Ω → ℝ)
      (q : ℝ), 2 ≤ q → q ≤ 16 * p →
      let tail : ℝ := A * (q * γ) * (1 + (g : ℝ)) ^ (5 / 2 : ℝ) * (3 : ℝ) ^ (s * g)
      eLpNorm (r (n + 1)) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (A * Real.sqrt (q * γ) + tail) →
      (∀ t : ℕ, t < g → eLpNorm (r (n + 2 + t)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (A * Real.sqrt (q * γ) *
          ((1 + (t : ℝ)) * Real.exp (-(t : ℝ) / K) + Real.sqrt γ) + tail)) →
      eLpNorm χ (ENNReal.ofReal q) μ + eLpNorm φ (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (A * Real.sqrt (q * γ)) →
      eLpNorm (fun ω ↦ χ ω + φ ω + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + g), r i ω)
          (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ := blk_exists_sum_moments_of_sqrt_bound κ hκ J₀ A K hA hK
  refine ⟨C, γ₀, hC, hγ₀, hγ₀max, fun c hc hc1 γ p hr ↦ ?_⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ.1 hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 hpsγ

end AnomalousScaling.Block
