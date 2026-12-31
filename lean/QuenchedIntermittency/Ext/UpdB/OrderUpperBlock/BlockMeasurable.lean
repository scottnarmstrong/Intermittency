module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Product
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseContinuity
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.Defs.Bad

/-! # Measurability of the block columns

All the quantities of the upper block bound of Section 11 (`sections/12-order.tex:153–190`) are
measurable functions of the shell sequence: the columns `Π`, `Ξ` and `Ξʰ`, the matrices `T_j`, the
summands of the rate `R̃_j`, the good events `G_j`, and with them the number of the bad blocks and
the sum of the rates of the good ones. Step 5f integrates these functions.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

theorem measurable_blockPi (γ : ℝ) (x : Vec d) (r : ℤ) : Measurable fun ω ↦ blockPi γ x ω r :=
  (Measurable.tsum fun k ↦ ((measurable_countZeta γ ∅ x r k).pow_const 2).const_mul _).const_mul _

theorem measurable_whitneyColumnSum (s : ℝ) {Z : ℤ → (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : ∀ ι, Measurable (Z ι)) (r : ℤ) : Measurable fun ω ↦ whitneyColumnSum s (fun ι ↦ Z ι ω) r :=
  Measurable.tsum fun n ↦ (hZ (r - n)).const_mul _

private theorem measurable_vecNorm_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Vec d}
    (hf : Measurable f) : Measurable fun ω ↦ vecNorm (f ω) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp hf

variable [NeZero d]

/-- The columns of the responses of the Whitney cubes are measurable. -/
theorem measurable_whitneyResponseColumn (M : ABKModel d) (s : ℝ) {Cd : ℝ} (hCd : 100 ≤ Cd)
    (J : ℤ → Set ℤ) (x : Vec d) (ι : ℤ) :
    Measurable fun ω ↦ whitneyResponseColumn s Cd M.nu (sigmaBar M) J ω x ι :=
  Measurable.tsum fun n ↦ Measurable.const_mul (Measurable.biSup _
    (ncard_whitneyCentres_le hCd ∅ x ι (ι - 1 - n)).1.countable fun y _ ↦
      Measurable.biSup _ (Set.to_countable _) fun b _ ↦
        (FirstOrder.foMeasurable_coarseJ M b y (ι - 1 - n) (sigmaBar M b)).ennreal_ofReal) _

theorem measurable_blockXi (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd) (Lh : ℤ) (x : Vec d) (r : ℤ) :
    Measurable fun ω ↦ blockXi M Cd Lh x ω r :=
  measurable_whitneyColumnSum _ (fun ι ↦ (measurable_countZ_s M (by norm_num) hCd ∅ x ι).add
    (measurable_whitneyResponseColumn M _ hCd _ x ι)) r

theorem measurable_blockXiHom (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd) (Lh : ℤ) (x : Vec d)
    (r : ℤ) : Measurable fun ω ↦ blockXiHom M Cd Lh x ω r :=
  measurable_whitneyColumnSum _ (fun ι ↦ measurable_whitneyResponseColumn M _ hCd _ x ι) r

theorem measurable_activeMatrix (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) :
    Measurable fun ω ↦ activeMatrix M L x l ω := by
  refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
  simp only [activeMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact (Finset.measurable_fun_sum _ fun k _ ↦ (measurable_oneShellStationary_apply x a b).comp
    (ShellField.measurable_shellCoordinate k)).const_mul _

/-- `|ΔT_j| + Eᵃ_j + τ_j` is measurable. -/
theorem measurable_blockDefect (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) :
    Measurable fun ω ↦ blockDefect M L x l ω := by
  have hσ : 0 < sigmaBar M (l - (L + 4)) := (Annealed.sigmaBar M _).2
  have hv : l - (L + 5) ≤ l := by omega
  have hs (I : Finset ℤ) (i : Fin d) := (continuous_cubeSlope_shellResponse hσ x hv I i).measurable
  have he (I : Finset ℤ) (i : Fin d) := (continuous_cubeExcess_shellResponse hσ x hv I i).measurable
  have hT (i : Fin d) : Measurable fun ω ↦ matVecMul (activeMatrix M L x l ω) (basisVec i) :=
    measurable_pi_iff.2 fun a ↦ Finset.measurable_fun_sum _ fun b _ ↦
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (measurable_activeMatrix M L x l))).mul_const _
  exact (Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_vecNorm_comp ((hs _ i).sub (hT i))).add (he _ i)).add
    (Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_vecNorm_comp (hs _ i)).add ((he _ i).const_mul 1))

/-- `m_j` is measurable. -/
theorem measurable_blockInner (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) :
    Measurable fun ω ↦ blockInner M L x l ω := by
  unfold blockInner innerOscillation
  exact Finset.measurable_fun_sum _ fun i _ ↦ (continuous_oscillation_shellResponse_add
    (Annealed.sigmaBar M (l - (L + 4))).2 x l _ _ i).measurable

theorem measurable_blockFieldError (M : ABKModel d) (L : ℕ) (x : Vec d) (l r : ℤ) :
    Measurable fun ω ↦ blockFieldError M L x l ω r :=
  FirstOrder.foMeasurable_homogErrorS M (l - (L + 4)) x r (by norm_num) (Annealed.sigmaBar M _).2

theorem measurable_fullFieldError (M : ABKModel d) (m : ℤ) (x : Vec d) (r : ℤ) :
    Measurable fun ω ↦ fullFieldError M m x ω r := by
  have hm (k : ℤ) (y : Vec d) (i j : Fin d) : Measurable fun ω ↦ coeffField M.nu k ω y i j :=
    measurable_coeffField_entry_of M.nu k y (Cutoff.measurableSet_lowerTailGoodSet d)
      (fun b _ i j ↦ (ShellField.measurable_eval_entry y i j).comp (measurable_pi_apply b)) i j
  have h := measurable_homogErrorS_centered M.nu_pos (one_mem _) x r m r
    (R₀ := (1 : Mat d)) (one_mem _) x r (s := 1 / 64) (by norm_num) (Annealed.sigmaBar M r).2
    (fun y _ ↦ hm m y) (fun y _ ↦ hm m y) fun y _ ↦ hm r y
  rw [compare_rotCube_one] at h
  exact h

/-- The rate `R̃_j` is measurable. -/
theorem measurable_blockRate (M : ABKModel d) (m : ℤ) (L g : ℕ) (C₅ : ℝ) (x : Vec d) (l : ℤ) :
    Measurable fun ω ↦ blockRate M m L g C₅ x l ω :=
  ((((measurable_blockDefect M L x l).add (measurable_blockInner M L x l)).add
    (measurable_outerColumn M.gamma x l).ennreal_toReal).add
    (((measurable_blockFieldError M L x l l).mul
      (measurable_blockPi M.gamma x l).ennreal_toReal.sqrt).const_mul C₅)).add
    (Finset.measurable_fun_sum _ fun r _ ↦ measurable_blockFieldError M L x l r) |>.add
    (Finset.measurable_fun_sum _ fun r _ ↦ measurable_fullFieldError M m x r)

/-- The good event `G_j` is measurable. -/
theorem measurableSet_blockGood (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd) (Lh : ℤ) (L g : ℕ)
    (t : ℝ) (x : Vec d) (l : ℤ) : MeasurableSet {ω | BlockGood M Cd Lh L g t x l ω} := by
  have hT : Measurable fun ω ↦ matrixOperatorNorm (activeMatrix M L x l ω) :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (measurable_activeMatrix M L x l)
  have e : {ω | BlockGood M Cd Lh L g t x l ω} =
      (⋂ r ∈ Finset.Icc (l - (L + g + 7)) (l + 2),
        {ω | blockXi M Cd Lh x ω r ≤ ENNReal.ofReal t} ∩
          {ω | blockPi M.gamma x ω r ≤ ENNReal.ofReal t}) ∩
      ((⋂ r ∈ Finset.Icc (l - (L + 5)) l, {ω | blockXiHom M Cd Lh x ω r ≤ ENNReal.ofReal t}) ∩
        ({ω | matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 / 2} ∩
          {ω | blockDefect M L x l ω ≤ 1 / 2})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, BlockGood]
  rw [e]
  exact (Finset.measurableSet_biInter _ fun r _ ↦
      (measurableSet_le (measurable_blockXi M hCd Lh x r) measurable_const).inter
        (measurableSet_le (measurable_blockPi M.gamma x r) measurable_const)).inter
    ((Finset.measurableSet_biInter _ fun r _ ↦
      measurableSet_le (measurable_blockXiHom M hCd Lh x r) measurable_const).inter
      ((measurableSet_le hT measurable_const).inter
        (measurableSet_le (measurable_blockDefect M L x l) measurable_const)))

open scoped Classical in
/-- `N_b` is measurable. -/
theorem measurable_badBlockCount (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd) (Lh : ℤ) (L g : ℕ)
    (t : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) :
    Measurable fun ω ↦ badBlockCount M Cd Lh L g t x l₀ S ω := by
  simp only [badBlockCount_eq, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_blockGood M hCd Lh L g t x _).compl measurable_const measurable_const

open scoped Classical in
/-- `∑_j 1_{G_j} R̃_j` is measurable. -/
theorem measurable_goodBlockRate (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd) (m Lh : ℤ) (L g : ℕ)
    (t C₅ : ℝ) (x : Vec d) (l₀ : ℤ) (S : ℕ) :
    Measurable fun ω ↦ goodBlockRate M Cd m Lh L g t C₅ x l₀ S ω := by
  simp only [goodBlockRate_eq, Finset.sum_filter]
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_blockGood M hCd Lh L g t x _) (measurable_blockRate M m L g C₅ x _)
      measurable_const

end QuenchedIntermittency.OrderBlock
