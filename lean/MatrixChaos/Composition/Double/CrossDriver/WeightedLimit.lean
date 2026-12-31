module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Common.Euler.Defs.Product
public import MatrixChaos.Composition.Double.CrossDriver.Gaussian
import MatrixChaos.Composition.Double.CrossDriver.Step
import MatrixChaos.Composition.Double.WeightedDriver.Energy
public import MatrixChaos.Composition.Double.WeightedDriver.Grid
import MatrixChaos.Common.Euler.L2.Limit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Replacing weighted increments by their left-endpoint approximations -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem crossProduct_memLp [IsProbabilityMeasure P]
    {J : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hJ : ∀ j p, p ≠ ∞ → ∀ k l, MemLp (fun ω => J j ω k l) p P) (n : ℕ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) (k l : Fin d) :
    MemLp (fun ω => ((List.range n).reverse.map fun j => 1 + J j ω).prod k l) p P := by
  induction n generalizing p k l with
  | zero => exact memLp_const _
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, Matrix.mul_apply]
    have htop : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    refine memLp_finsetSum _ fun j _ => ?_
    have hL : MemLp (fun ω => (1 + J n ω) k j) (2 * p) P := by
      simp only [Matrix.add_apply]
      exact (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) k j)).add (hJ n _ htop k j)
    exact hL.mul (ih _ htop j l)

private theorem crossWeighted_norm_limit [IsProbabilityMeasure P]
    {A B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : TendstoInL2 P A atTop L) (hm : ∀ n k l, MemLp (fun ω => (A n ω - B n ω) k l) 2 P)
    (hE : Tendsto (fun n => EulerL2.energy P (fun ω => A n ω - B n ω)) atTop (𝓝 0)) :
    TendstoInL2 P B atTop L := by
  refine ⟨hA.1, fun k l => ?_⟩
  have hn := EulerL2.tendsto_eLpNorm_two_zero (.of_forall fun n => hm n k l)
    (squeeze_zero (fun n => lpNorm_nonneg) (fun n => by
      rw [EulerL2.lpNorm_two_eq_sqrt_integral_sq (hm n k l)]
      exact Real.sqrt_le_sqrt (EulerL2.entry_sq_le_energy (hm n) k l))
      (Real.sqrt_zero ▸ hE.sqrt))
  have hs := (hA.2 k l).add hn
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) fun n => ?_
  have hsplit : (fun ω => B n ω k l - L ω k l) =
      (fun ω => A n ω k l - L ω k l) + -(fun ω => (A n ω - B n ω) k l) := by
    funext ω
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.sub_apply]
    ring
  rw [hsplit]
  exact (eLpNorm_add_le one_le_two).trans_eq (by rw [eLpNorm_neg])

private theorem crossStep_bound {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ u ∈ Set.Icc a b, F u ≤ C) :
    (∫ u in a..b, F u) ≤ C * (b - a) := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm C] using
    intervalIntegral.integral_mono_on (μ := volume) hab (hF.intervalIntegrable _ _) intervalIntegrable_const hC

variable {J V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {w : ℝ → ℝ}

/-- The left-endpoint weighted products share the limit of the weighted driver's products. -/
theorem tendstoInL2_crossWeighted {t : ℝ≥0} (hw : ContDiff ℝ 1 w)
    (hG : IsGaussianProcess (fun (q : ℝ≥0 × (Bool × Fin d × Fin d)) ω =>
      if q.2.1 then V q.1 ω q.2.2.1 q.2.2.2 else J q.1 ω q.2.2.1 q.2.2.2) P)
    (hcen : ∀ r k l, (∫ ω, V r ω k l ∂P) = 0 ∧ (∫ ω, J r ω k l ∂P) = 0)
    {K : Fin d → Fin d → Fin d → Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ k l k' l', K k l k' l' ≤ C)
    (hcov : ∀ r s (p q : Bool × Fin d × Fin d),
      ∫ ω, (if p.1 then V r ω p.2.1 p.2.2 else J r ω p.2.1 p.2.2) *
        (if q.1 then V s ω q.2.1 q.2.2 else J s ω q.2.1 q.2.2) ∂P =
      ∫ u in (0 : ℝ)..(min r s : ℝ≥0),
        (if p.1 then w u else 1) * (if q.1 then w u else 1) * K p.2.1 p.2.2 q.2.1 q.2.2)
    {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun n : ℕ => eulerProd V (uniformPartition t (2 ^ n))) atTop L) :
    TendstoInL2 P (fun (n : ℕ) ω => ((List.range (2 ^ n)).reverse.map fun j : ℕ =>
      1 + w (wGrid t n j) • (J (wGrid t n (j + 1)) ω - J (wGrid t n j) ω)).prod) atTop L := by
  have := hG.isProbabilityMeasure
  let X (n j : ℕ) (ω : Ω) := V (wGrid t n (j + 1)) ω - V (wGrid t n j) ω
  let Y (n j : ℕ) (ω : Ω) := w (wGrid t n j) • (J (wGrid t n (j + 1)) ω - J (wGrid t n j) ω)
  let A (n : ℕ) (ω : Ω) := ((List.range (2 ^ n)).reverse.map fun j => 1 + X n j ω).prod
  let B (n : ℕ) (ω : Ω) := ((List.range (2 ^ n)).reverse.map fun j => 1 + Y n j ω).prod
  have hA (n : ℕ) : A n = eulerProd V (uniformPartition t (2 ^ n)) := by
    funext ω
    simp only [A, X, wGrid, eulerProd, zip_tail_uniformPartition, ← List.map_reverse, List.map_map,
      Function.comp_def, Nat.cast_add, Nat.cast_one]
  have hVl (r k l) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω => V r ω k l) p P := by
    simpa only [Bool.true_eq, ite_true] using (hG.hasGaussianLaw_eval (r, true, k, l)).memLp hp
  have hJl (r k l) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω => J r ω k l) p P := by
    simpa only [Bool.false_eq_true, ite_false] using (hG.hasGaussianLaw_eval (r, false, k, l)).memLp hp
  have hX n j (p : ℝ≥0∞) (hp : p ≠ ∞) k l : MemLp (fun ω => X n j ω k l) p P :=
    (hVl _ _ _ p hp).sub (hVl _ _ _ p hp)
  have hY n j (p : ℝ≥0∞) (hp : p ≠ ∞) k l : MemLp (fun ω => Y n j ω k l) p P := by
    refine (((hJl (wGrid t n (j + 1)) k l p hp).sub (hJl (wGrid t n j) k l p hp)).const_smul
      (w (wGrid t n j))).ae_eq (.of_forall fun ω => ?_)
    rfl
  have hA' : A = fun n => eulerProd V (uniformPartition t (2 ^ n)) := funext hA
  refine crossWeighted_norm_limit (A := A) (B := B) (hA'.symm ▸ hL)
    (fun n k l => (crossProduct_memLp (hX n) _ _ (by norm_num) k l).sub
      (crossProduct_memLp (hY n) _ _ (by norm_num) k l)) ?_
  have hmono (n : ℕ) : Monotone (wGrid t n) := by
    intro j k hjk
    unfold wGrid
    gcongr
  have hlimT (n : ℕ) (j : ℕ) (hj : j ≤ 2 ^ n) : wGrid t n j ≤ t :=
    (hmono n hj).trans_eq (wGrid_last t n)
  have hgap (n j : ℕ) (hj : j < 2 ^ n) :
      (wGrid t n (j + 1) : ℝ) - wGrid t n j ≤ t / ((2 ^ n : ℕ) : ℝ) := by
    have hm : (wGrid t n j, wGrid t n (j + 1)) ∈
        (uniformPartition t (2 ^ n)).zip (uniformPartition t (2 ^ n)).tail := by
      rw [zip_tail_uniformPartition]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, by simp only [wGrid, Nat.cast_add, Nat.cast_one]⟩
    have he := (sub_le_mesh hm).trans_eq (mesh_uniformPartition t (by positivity))
    have hh := NNReal.coe_le_coe.mpr he
    rw [NNReal.coe_sub (hmono n (Nat.le_succ j)), NNReal.coe_div, NNReal.coe_natCast] at hh
    exact hh
  have hind (n : ℕ) : iIndepFun (fun (j : Fin (2 ^ n)) ω => (X n j ω, Y n j ω)) P := by
    let G (q : ℝ≥0 × (Bool × Fin d × Fin d)) ω :=
      if q.2.1 then V q.1 ω q.2.2.1 q.2.2.2 else J q.1 ω q.2.2.1 q.2.2.2
    have he (r : ℝ≥0) (p : Bool × Fin d × Fin d) : ∫ ω, G (r, p) ω ∂P = 0 := by
      rcases p with ⟨b, k, l⟩
      cases b
      · exact (hcen r k l).2
      · exact (hcen r k l).1
    let Fcov (p q : Bool × Fin d × Fin d) (r : ℝ≥0) :=
      ∫ u in (0 : ℝ)..(r : ℝ),
        (if p.1 then w u else 1) * (if q.1 then w u else 1) * K p.2.1 p.2.2 q.2.1 q.2.2
    have hi := crossGaussian_indep (X := G) (C := Fcov) hG he hcov
      (fun j : Fin (2 ^ n) => hmono n (Nat.le_succ j.val)) (fun j k hjk => hmono n hjk)
    let F (j : Fin (2 ^ n)) (f : Bool × Fin d × Fin d → ℝ) :=
      (Matrix.of fun k l => f (true,k,l), Matrix.of fun k l => w (wGrid t n j) * f (false,k,l))
    exact hi.comp F (fun j => (Measurable.of_eval fun k => Measurable.of_eval fun l =>
      measurable_pi_apply (true,k,l)).prodMk (Measurable.of_eval fun k => Measurable.of_eval fun l =>
        (measurable_pi_apply (false,k,l)).const_mul _))
  have hXe n j k l : ∫ ω, X n j ω k l ∂P = 0 := by
    simp only [X, Matrix.sub_apply]
    rw [integral_sub ((hVl _ _ _ 2 (by norm_num)).integrable (by norm_num))
      ((hVl _ _ _ 2 (by norm_num)).integrable (by norm_num)), (hcen _ _ _).1, (hcen _ _ _).1, sub_self]
  have hYe n j k l : ∫ ω, Y n j ω k l ∂P = 0 := by
    simp only [Y, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub ((hJl _ _ _ 2 (by norm_num)).integrable (by norm_num))
      ((hJl _ _ _ 2 (by norm_num)).integrable (by norm_num)), (hcen _ _ _).2, (hcen _ _ _).2,
      sub_self, mul_zero]
  obtain ⟨M, hM⟩ := hw.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 (t : ℝ)) isCompact_Icc
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 t.coe_nonneg)
    (hw.continuous.abs.continuousOn : ContinuousOn (fun u => |w u|) (Set.Icc 0 t))
  let C₁ := (d : ℝ) ^ 2 * (|w u₀| ^ 2 * C)
  let C₂ := (d : ℝ) ^ 2 * ((M : ℝ) ^ 2 * C)
  let δ (n : ℕ) := (t : ℝ) / ((2 ^ n : ℕ) : ℝ)
  have hδ (n : ℕ) : 0 ≤ δ n := by positivity
  have hstep (n j : ℕ) (hj : j < 2 ^ n) :
      EulerL2.energy P (X n j) ≤ C₁ * δ n ∧ EulerL2.energy P (Y n j) ≤ C₁ * δ n ∧
        EulerL2.energy P (fun ω => X n j ω - Y n j ω) ≤ C₂ * δ n ^ 3 := by
    let a := wGrid t n j
    let b := wGrid t n (j + 1)
    have hab : a ≤ b := hmono _ (Nat.le_succ _)
    have hb : (b : ℝ) ≤ t := NNReal.coe_le_coe.mpr (hlimT _ _ (Nat.succ_le_of_lt hj))
    have hg : (b : ℝ) - a ≤ δ n := hgap n j hj
    have hne : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
    have ha' (u : ℝ) (hu : u ∈ Set.Icc (a : ℝ) b) : u ∈ Set.Icc (0 : ℝ) t :=
      ⟨a.coe_nonneg.trans hu.1, hu.2.trans hb⟩
    have ha : (a : ℝ) ∈ Set.Icc (0 : ℝ) t :=
      ha' a ⟨le_rfl, NNReal.coe_le_coe.mpr hab⟩
    have hbnd (u : ℝ) (hu : u ∈ Set.Icc (a : ℝ) b) : w u ^ 2 ≤ |w u₀| ^ 2 := by
      rw [← sq_abs (w u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu₀ (ha' u hu)) 2
    have hdif (u : ℝ) (hu : u ∈ Set.Icc (a : ℝ) b) : (w u - w a) ^ 2 ≤ (M * δ n) ^ 2 := by
      have hh := hM.dist_le_mul u (ha' u hu) a ha
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)] at hh
      rw [← sq_abs (w u - w a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh.trans (by gcongr; exact (sub_le_sub_right hu.2 _).trans hg)) 2
    have hsq (k l : Fin d) :
        ((∫ ω, X n j ω k l ^ 2 ∂P) ≤ (|w u₀| ^ 2 * C) * δ n) ∧
        ((∫ ω, Y n j ω k l ^ 2 ∂P) ≤ (|w u₀| ^ 2 * C) * δ n) ∧
        ((∫ ω, (X n j ω k l - Y n j ω k l) ^ 2 ∂P) ≤ ((M : ℝ) ^ 2 * C) * δ n ^ 3) := by
      obtain ⟨h₁, h₂, h₃⟩ := crossStep_integral_sq hab
        (fun r => hVl r k l 2 (by norm_num)) (fun r => hJl r k l 2 (by norm_num))
        (fun r => (hcen r k l).1) (fun r => (hcen r k l).2) hw.continuous (K k l k l) (w a)
        (fun r s => by simpa only [Bool.true_eq, ite_true, ← pow_two] using hcov r s (true,k,l) (true,k,l))
        (fun r s => by simpa only [Bool.false_eq_true, ite_false, one_mul] using hcov r s (false,k,l) (false,k,l))
        (fun r s => by
          simpa only [Bool.true_eq, Bool.false_eq_true, ite_false, ite_true, mul_one] using
            hcov r s (true,k,l) (false,k,l))
      change (∫ ω, X n j ω k l ^ 2 ∂P) = _ at h₁
      change (∫ ω, Y n j ω k l ^ 2 ∂P) = _ at h₂
      change (∫ ω, (X n j ω k l - Y n j ω k l) ^ 2 ∂P) = _ at h₃
      rw [h₁, h₂, h₃]
      have hcompare {c c' : ℝ} (hc : 0 ≤ c) (hle : c ≤ c') :
          c * K k l k l ≤ c' * C :=
        (mul_le_mul_of_nonneg_left (hK k l k l) hc).trans (mul_le_mul_of_nonneg_right hle hC)
      refine ⟨(crossStep_bound (by exact_mod_cast hab)
        (show Continuous (fun u => w u ^ 2 * K k l k l) from (hw.continuous.pow 2).mul continuous_const)
        (fun u hu => hcompare (sq_nonneg _) (hbnd u hu))).trans (by gcongr), ?_, ?_⟩
      · exact (crossStep_bound (by exact_mod_cast hab) continuous_const
          (fun _ _ => hcompare (sq_nonneg _) (hbnd a ⟨le_rfl, by exact_mod_cast hab⟩))).trans (by gcongr)
      · calc
          _ ≤ ((M * δ n) ^ 2 * C) * ((b : ℝ) - a) :=
            crossStep_bound (by exact_mod_cast hab)
              (show Continuous (fun u => (w u - w a) ^ 2 * K k l k l) from
                ((hw.continuous.sub continuous_const).pow 2).mul continuous_const)
              (fun u hu => hcompare (sq_nonneg _) (hdif u hu))
          _ ≤ ((M * δ n) ^ 2 * C) * δ n := by gcongr
          _ = _ := by ring
    have hsum (F : Fin d → Fin d → ℝ) {v : ℝ} (h : ∀ k l, F k l ≤ v) :
        ∑ k, ∑ l, F k l ≤ (d : ℝ) ^ 2 * v := by
      calc
        _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, v :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k l
        _ = _ := by simp [pow_two, mul_assoc]
    have hx := hX n j 2 (by norm_num)
    have hy := hY n j 2 (by norm_num)
    have hxy (k l : Fin d) : MemLp (fun ω => (X n j ω - Y n j ω) k l) 2 P :=
      (hx k l).sub (hy k l)
    rw [EulerL2.energy_eq_sum hx, EulerL2.energy_eq_sum hy, EulerL2.energy_eq_sum hxy]
    simp only [Matrix.sub_apply]
    exact ⟨(hsum _ (fun k l => (hsq k l).1)).trans_eq (by dsimp only [C₁]; ring),
      (hsum _ (fun k l => (hsq k l).2.1)).trans_eq (by dsimp only [C₁]; ring),
      (hsum _ (fun k l => (hsq k l).2.2)).trans_eq (by dsimp only [C₂]; ring)⟩
  have hE (n : ℕ) : EulerL2.energy P (fun ω => A n ω - B n ω) ≤
      (2 * d * Real.exp (3 * (C₁ * t)) * (C₂ * t)) * (δ n) ^ 2 := by
    have he := energy_prod_sub_prod_le (hind n)
      (fun j _ => hX n j 2 (by norm_num)) (fun j _ => hY n j 2 (by norm_num))
      (fun j _ => hXe n j) (fun j _ => hYe n j)
      (fun j hj => (hstep n j hj).1) (fun j hj => (hstep n j hj).2.1) (fun j hj => (hstep n j hj).2.2)
    have hcancel : ((2 ^ n : ℕ) : ℝ) * δ n = t := by
      dsimp only [δ]
      field_simp
    calc
      _ ≤ _ := he
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show ((2 ^ n : ℕ) : ℝ) * (C₁ * δ n) = C₁ * t by rw [← hcancel]; ring,
          show ((2 ^ n : ℕ) : ℝ) * (C₂ * δ n ^ 3) = (C₂ * t) * δ n ^ 2 by rw [← hcancel]; ring]
        ring
  have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  exact squeeze_zero (fun _ => EulerL2.energy_nonneg _) hE
    (by simpa only [zero_pow two_ne_zero, mul_zero] using ((hd.pow 2).const_mul
      (2 * d * Real.exp (3 * (C₁ * t)) * (C₂ * t))))

end MatrixChaos
