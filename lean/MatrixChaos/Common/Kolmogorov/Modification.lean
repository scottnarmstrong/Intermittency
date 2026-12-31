module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Continuous modifications by dyadic approximation

Nearby dyadic pairs in an (n)-dimensional bounded box grow in number like
`2 ^ (k * n)`. Markov's inequality and Borel–Cantelli control their increments
simultaneously. The resulting summable bounds give continuous pathwise limits.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MatrixChaos.Kolmogorov

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private noncomputable def mesh (k : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k

private theorem mesh_pos (k : ℕ) : 0 < mesh k := by
  unfold mesh
  positivity

private theorem mesh_le_one (k : ℕ) : mesh k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem mesh_mul_pow (k : ℕ) : (mesh k : ℝ) * 2 ^ k = 1 := by
  simp only [mesh, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, ← mul_pow]
  norm_num

private theorem mesh_succ (k : ℕ) : (mesh (k + 1) : ℝ) * 2 = mesh k := by
  simp only [mesh, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, pow_succ, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat]
  ring

private noncomputable def grid {n : ℕ} (k : ℕ) (a : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (mesh k : ℝ) * a i

private noncomputable def gridIndex {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℤ :=
  fun i => ⌊x i / (mesh k : ℝ)⌋

private noncomputable def approx {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  grid k (gridIndex k x)

private theorem dist_approx_le {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    dist (approx k x) x ≤ mesh k := by
  have hk : 0 < (mesh k : ℝ) := mesh_pos k
  refine (dist_pi_le_iff hk.le).2 fun i => ?_
  have h₁ := (le_div_iff₀ hk).mp (Int.floor_le (x i / (mesh k : ℝ)))
  have h₂ := (div_lt_iff₀ hk).mp (Int.lt_floor_add_one (x i / (mesh k : ℝ)))
  rw [Real.dist_eq, abs_le]
  change -(mesh k : ℝ) ≤ (mesh k : ℝ) * ⌊x i / (mesh k : ℝ)⌋ - x i ∧
    (mesh k : ℝ) * ⌊x i / (mesh k : ℝ)⌋ - x i ≤ mesh k
  constructor <;> nlinarith only [h₁, h₂, hk]

private theorem grid_double {n : ℕ} (k : ℕ) (a : Fin n → ℤ) :
    grid (k + 1) (2 * a) = grid k a := by
  funext i
  simp only [grid, Pi.mul_apply, Pi.ofNat_apply, Int.cast_mul, Int.cast_ofNat, ← mul_assoc,
    mesh_succ]

private def gridBox {n : ℕ} (R k : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ => -(R * (2 : ℤ) ^ k)) (fun _ => R * (2 : ℤ) ^ k)

private def gridOffsets (n : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ => -4) (fun _ => 4)

private theorem mem_gridBox_iff {n R k : ℕ} {a : Fin n → ℤ} :
    a ∈ gridBox R k ↔ ‖grid k a‖ ≤ R := by
  rw [gridBox, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and, ← dist_zero_right,
    dist_pi_le_iff (Nat.cast_nonneg R)]
  refine forall_congr' fun i => ?_
  simp only [grid, Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul,
    abs_of_nonneg (mesh k).coe_nonneg]
  have hk : 0 < (mesh k : ℝ) := mesh_pos k
  have hscale : (mesh k : ℝ) * ((R : ℝ) * 2 ^ k) = R := by
    rw [mul_left_comm, mesh_mul_pow, mul_one]
  rw [← hscale, mul_le_mul_iff_right₀ hk, abs_le]
  norm_cast

private theorem mem_gridOffsets_iff {n k : ℕ} {a b : Fin n → ℤ} :
    b - a ∈ gridOffsets n ↔ dist (grid k a) (grid k b) ≤ 4 * (mesh k : ℝ) := by
  have hk : 0 < (mesh k : ℝ) := mesh_pos k
  rw [gridOffsets, Finset.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and,
    dist_pi_le_iff (by positivity)]
  refine forall_congr' fun i => ?_
  simp only [Real.dist_eq, grid, ← mul_sub, abs_mul, abs_of_nonneg hk.le]
  rw [mul_comm (4 : ℝ), mul_le_mul_iff_right₀ hk, abs_sub_comm, abs_le]
  norm_cast

private theorem card_gridBox_le {n : ℕ} (R k : ℕ) :
    (gridBox (n := n) R k).card ≤ (2 * R + 1) ^ n * (2 ^ n) ^ k := by
  have hpow : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  rw [gridBox, Pi.card_Icc]
  rw [show (∏ _ : Fin n, (Finset.Icc (-(R * (2 : ℤ) ^ k))
      (R * (2 : ℤ) ^ k)).card) =
      (2 * R * 2 ^ k + 1) ^ n by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    have h : (0 : ℤ) ≤ (R : ℤ) * 2 ^ k := by positivity
    rw [show (R : ℤ) * 2 ^ k + 1 - -((R : ℤ) * 2 ^ k) =
        ((2 * R * 2 ^ k + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]]
  rw [← pow_mul, mul_comm n k, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [Nat.add_mul, Nat.one_mul]; omega) _

private theorem card_gridOffsets (n : ℕ) : (gridOffsets n).card = 9 ^ n := by
  simp [gridOffsets, Pi.card_Icc, Int.card_Icc]

private noncomputable def rate (a : ℝ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ a

private theorem rate_pos (a : ℝ) : 0 < rate a := by
  unfold rate
  positivity

private theorem rate_lt_one {a : ℝ} (ha : 0 < a) : rate a < 1 :=
  NNReal.rpow_lt_one (by norm_num) ha

private theorem mesh_rpow (k : ℕ) (q : ℝ) : mesh k ^ q = rate q ^ k := by
  simp only [mesh, rate, ← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast_mul, mul_comm q]

private theorem geom_tsum_ne_top {C : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    (∑' k : ℕ, (C : ℝ≥0∞) * (rate a : ℝ≥0∞) ^ k) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  apply ENNReal.mul_ne_top ENNReal.coe_ne_top
  exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt (by exact_mod_cast rate_lt_one ha)))

omit [CompleteSpace E] in
private theorem measure_bad_pair {V W : Ω → E} (hV : Measurable V) (hW : Measurable W)
    {p q β : ℝ} (hp : 0 < p) {C : ℝ≥0} {k : ℕ}
    (hm : (∫⁻ ω, (edist (V ω) (W ω)) ^ p ∂P) ≤ (C : ℝ≥0∞) * (rate q : ℝ≥0∞) ^ k) :
    P {ω | ((rate β : ℝ) ^ k) < dist (V ω) (W ω)} ≤
      (C : ℝ≥0∞) * (rate (q - β * p) : ℝ≥0∞) ^ k := by
  let ε : ℝ≥0 := (rate β ^ k) ^ p
  have hε : 0 < ε := NNReal.rpow_pos (pow_pos (rate_pos _) _)
  have hmbl : Measurable fun ω => (edist (V ω) (W ω)) ^ p :=
    ENNReal.continuous_rpow_const.measurable.comp (hV.edist hW)
  calc
    _ ≤ P {ω | (ε : ℝ≥0∞) ≤ edist (V ω) (W ω) ^ p} := by
      apply measure_mono
      intro ω hω
      have hdist : rate β ^ k ≤ nndist (V ω) (W ω) := by
        exact_mod_cast (show (rate β : ℝ) ^ k ≤ dist (V ω) (W ω) from le_of_lt hω)
      rw [Set.mem_ofPred_eq, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ hp.le]
      exact ENNReal.coe_le_coe.mpr (NNReal.rpow_le_rpow hdist hp.le)
    _ ≤ (∫⁻ ω, edist (V ω) (W ω) ^ p ∂P) / ε :=
      meas_ge_le_lintegral_div hmbl.aemeasurable (by exact_mod_cast hε.ne') ENNReal.coe_ne_top
    _ ≤ ((C : ℝ≥0∞) * (rate q : ℝ≥0∞) ^ k) / ε :=
      ENNReal.div_le_div hm le_rfl
    _ = _ := by
      have hthreshold : ε = rate (β * p) ^ k := by
        dsimp only [ε, rate]
        rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_mul_natCast]
        congr 1
        ring
      rw [hthreshold, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
        ← ENNReal.coe_div (pow_ne_zero _ (rate_pos _).ne'), mul_div_assoc, ← div_pow]
      simp only [rate, ← NNReal.rpow_sub (show (2⁻¹ : ℝ≥0) ≠ 0 by norm_num),
        ENNReal.coe_mul]

private theorem edist_le_mul_mesh {A : Type*} [PseudoMetricSpace A] {x y : A}
    {C : ℝ≥0} {k : ℕ} (h : dist x y ≤ (C : ℝ) * mesh k) :
    edist x y ≤ (C : ℝ≥0∞) * mesh k := by
  rw [edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact_mod_cast h

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem moment_le_rate {A : Type*} [PseudoMetricSpace A] {X : A → Ω → E}
    {x y : A} {p q : ℝ} (hq : 0 ≤ q) {M D : ℝ≥0} {k : ℕ}
    (hm : (∫⁻ ω, ‖X x ω - X y ω‖ₑ ^ p ∂P) ≤ M * edist x y ^ q)
    (hd : dist x y ≤ (D : ℝ) * mesh k) :
    (∫⁻ ω, edist (X x ω) (X y ω) ^ p ∂P) ≤
      ((M * D ^ q : ℝ≥0) : ℝ≥0∞) * (rate q : ℝ≥0∞) ^ k := by
  simp only [edist_eq_enorm_sub]
  refine hm.trans ?_
  have hbound := ENNReal.rpow_le_rpow (edist_le_mul_mesh hd) hq
  rw [ENNReal.coe_mul_rpow, ← ENNReal.coe_rpow_of_nonneg (mesh k) hq, mesh_rpow,
    ENNReal.coe_pow, ← ENNReal.coe_rpow_of_nonneg D hq] at hbound
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right hbound _

private def badLevel {n : ℕ} (X : (Fin n → ℝ) → Ω → E) (β : ℝ) (R k : ℕ) : Set Ω :=
  ⋃ a ∈ (gridBox R k).product (gridOffsets n),
    {ω | (rate β : ℝ) ^ k < dist (X (grid k a.1) ω) (X (grid k (a.1 + a.2)) ω)}

private def goodPaths {n : ℕ} (X : (Fin n → ℝ) → Ω → E) (β : ℝ) : Set Ω :=
  {ω | ∀ R : ℕ, ∀ᶠ k in atTop, ω ∉ badLevel X β R k}

omit [CompleteSpace E] in
private theorem measurableSet_goodPaths {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    (hX : ∀ x, Measurable (X x)) (β : ℝ) : MeasurableSet (goodPaths X β) := by
  have hbad (R k : ℕ) : MeasurableSet (badLevel X β R k) := by
    apply Finset.measurableSet_biUnion
    intro a _
    exact measurableSet_lt measurable_const ((hX _).dist (hX _))
  rw [show goodPaths X β = ⋂ R, ⋃ N, ⋂ k, ⋂ (_ : N ≤ k), (badLevel X β R k)ᶜ by
    ext ω
    simp only [goodPaths, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_compl_iff, eventually_atTop]]
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : N ≤ k => (hbad R k).compl

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem grid_pair_bound {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} {R k : ℕ} {ω : Ω} (h : ω ∉ badLevel X β R k)
    {a b : Fin n → ℤ} (ha : ‖grid k a‖ ≤ R)
    (hab : dist (grid k a) (grid k b) ≤ 4 * (mesh k : ℝ)) :
    dist (X (grid k a) ω) (X (grid k b) ω) ≤ (rate β : ℝ) ^ k := by
  by_contra! hgt
  apply h
  refine Set.mem_iUnion.2 ⟨(a, b - a), Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_product.2 ⟨mem_gridBox_iff.2 ha, mem_gridOffsets_iff.2 hab⟩
  · simpa only [Set.mem_ofPred_eq, add_sub_cancel] using hgt

omit [CompleteSpace E] in
private theorem ae_goodPaths {n : ℕ} {X : (Fin n → ℝ) → Ω → E} (hX : ∀ x, Measurable (X x))
    {p q β : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hβ : n < q - β * p)
    (hmom : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X x ω - X y ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q) :
    ∀ᵐ ω ∂P, ω ∈ goodPaths X β := by
  refine ae_all_iff.2 fun R => ?_
  obtain ⟨M, hM⟩ := hmom ((R : ℝ≥0) + 4)
  let C : ℝ≥0 := M * (4 : ℝ≥0) ^ q
  let D : ℝ≥0 := (2 * R + 1) ^ n * 9 ^ n
  have hlevel (k : ℕ) : P (badLevel X β R k) ≤
      ((D * C : ℝ≥0) : ℝ≥0∞) * (rate (q - β * p - n) : ℝ≥0∞) ^ k := by
    let edges := (gridBox (n := n) R k).product (gridOffsets n)
    have hcard : edges.card ≤ ((2 * R + 1) ^ n * 9 ^ n) * (2 ^ n) ^ k := by
      rw [show edges.card = (gridBox (n := n) R k).card * (gridOffsets n).card from
        Finset.card_product _ _, card_gridOffsets, mul_right_comm]
      exact Nat.mul_le_mul_right _ (card_gridBox_le R k)
    let B (a : (Fin n → ℤ) × (Fin n → ℤ)) :=
      {ω | (rate β : ℝ) ^ k < dist (X (grid k a.1) ω) (X (grid k (a.1 + a.2)) ω)}
    calc
      _ ≤ ∑ a ∈ edges, P (B a) := measure_biUnion_finset_le edges B
      _ ≤ ∑ _a ∈ edges, (C : ℝ≥0∞) * (rate (q - β * p) : ℝ≥0∞) ^ k := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 ha
        have hx := mem_gridBox_iff.1 ha
        have hd : dist (grid k a.1) (grid k (a.1 + a.2)) ≤ 4 * (mesh k : ℝ) := by
          apply mem_gridOffsets_iff.1
          simpa only [add_sub_cancel_left] using hb
        have hy : ‖grid k (a.1 + a.2)‖ ≤ (R : ℝ) + 4 := by
          rw [← dist_zero_right] at hx ⊢
          have hd' := hd.trans (mul_le_of_le_one_right (by norm_num) (show (mesh k : ℝ) ≤ 1 from mesh_le_one k))
          calc
            _ ≤ dist (grid k (a.1 + a.2)) (grid k a.1) + dist (grid k a.1) 0 :=
              dist_triangle _ _ _
            _ ≤ _ := add_le_add (by rwa [dist_comm]) hx |>.trans_eq (add_comm _ _)
        apply measure_bad_pair (hX _) (hX _) hp
        have hR : (R : ℝ) ≤ (R : ℝ) + 4 := le_add_of_nonneg_right (by norm_num)
        exact moment_le_rate hq (hM _ (by simpa using hx.trans hR)
          _ (by simpa using hy)) (D := 4) hd
      _ ≤ (D : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ n) ^ k) *
          ((C : ℝ≥0∞) * (rate (q - β * p) : ℝ≥0∞) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        unfold D
        exact_mod_cast hcard
      _ = _ := by
        have hrate : (2 : ℝ≥0) ^ n * rate (q - β * p) = rate (q - β * p - n) := by
          rw [rate, rate, NNReal.rpow_sub_natCast (by norm_num), div_eq_mul_inv,
            ← inv_pow, inv_inv, mul_comm]
        rw [← hrate]
        simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, mul_pow]
        ac_rfl
  exact ae_eventually_notMem
    (ne_top_of_le_ne_top (geom_tsum_ne_top (sub_pos.mpr hβ)) (ENNReal.tsum_le_tsum hlevel))

private theorem norm_approx_le {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    ‖approx k x‖ ≤ ‖x‖ + 1 := by
  simp only [← dist_zero_right (a := x), ← dist_zero_right (a := approx k x)]
  exact (dist_triangle _ x _).trans
    ((add_le_add ((dist_approx_le k x).trans (mesh_le_one k)) le_rfl).trans_eq (add_comm _ _))

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem approx_step_bound {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} {R k : ℕ} {ω : Ω} (h : ω ∉ badLevel X β R (k + 1))
    {x : Fin n → ℝ} (hx : ‖x‖ + 1 ≤ R) :
    dist (X (approx k x) ω) (X (approx (k + 1) x) ω) ≤ (rate β : ℝ) ^ (k + 1) := by
  have hd : dist (approx k x) (approx (k + 1) x) ≤ 4 * (mesh (k + 1) : ℝ) := by
    calc
      _ ≤ dist (approx k x) x + dist x (approx (k + 1) x) := dist_triangle _ _ _
      _ ≤ (mesh k : ℝ) + mesh (k + 1) :=
        add_le_add (dist_approx_le k x) (by rw [dist_comm]; exact dist_approx_le _ _)
      _ ≤ _ := by rw [← mesh_succ k]; linarith only [(mesh (k + 1)).coe_nonneg]
  have hb := grid_pair_bound h (a := 2 * gridIndex k x) (b := gridIndex (k + 1) x)
    (by rw [grid_double]; exact (norm_approx_le k x).trans hx) (by rwa [grid_double])
  simpa only [grid_double, approx] using hb

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem approx_near_bound {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} {R k : ℕ} {ω : Ω} (h : ω ∉ badLevel X β R k)
    {x y : Fin n → ℝ} (hx : ‖x‖ + 1 ≤ R) (hxy : dist x y ≤ mesh k) :
    dist (X (approx k x) ω) (X (approx k y) ω) ≤ (rate β : ℝ) ^ k := by
  apply grid_pair_bound h (a := gridIndex k x) (b := gridIndex k y)
    ((norm_approx_le k x).trans hx)
  have hy : dist y (approx k y) ≤ mesh k := by rw [dist_comm]; exact dist_approx_le k y
  calc
    _ ≤ dist (approx k x) x + (dist x y + dist y (approx k y)) :=
      (dist_triangle _ x _).trans (add_le_add le_rfl (dist_triangle _ y _))
    _ ≤ (mesh k : ℝ) + (mesh k + mesh k) := add_le_add (dist_approx_le k x) (add_le_add hxy hy)
    _ ≤ _ := by linarith only [(mesh k).coe_nonneg]

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem approx_tendsto_exists {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} (hβ : 0 < β) {ω : Ω} (hω : ω ∈ goodPaths X β) (x : Fin n → ℝ) :
    ∃ z, Tendsto (fun k => X (approx k x) ω) atTop (𝓝 z) := by
  obtain ⟨R, hR⟩ := exists_nat_ge (‖x‖ + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω R)
  have hsum : Summable fun j : ℕ => (rate β : ℝ) ^ (N + j + 1) := by
    simp_rw [Nat.add_right_comm N _ 1, pow_add _ (N + 1)]
    exact (summable_geometric_of_lt_one (rate β).coe_nonneg (rate_lt_one hβ :
      (rate β : ℝ) < 1)).mul_left _
  have hc : CauchySeq (fun j => X (approx (N + j) x) ω) :=
    cauchySeq_of_dist_le_of_summable _ (fun j => approx_step_bound
      (hN _ (by omega)) hR) hsum
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z, (tendsto_add_atTop_iff_nat N).1 (by simpa only [Nat.add_comm] using hz)⟩

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem dist_limit_le {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} (hβ : 0 < β) {R k : ℕ} {ω : Ω}
    (hω : ∀ j ≥ k, ω ∉ badLevel X β R j) {x : Fin n → ℝ} (hx : ‖x‖ + 1 ≤ R)
    {z : E} (hz : Tendsto (fun j => X (approx j x) ω) atTop (𝓝 z)) :
    dist (X (approx k x) ω) z ≤ (rate β : ℝ) ^ k * ((1 - (rate β : ℝ))⁻¹) := by
  let r : ℝ := rate β
  have hr : r < 1 := rate_lt_one hβ
  have hsum : Summable (fun j : ℕ => r ^ k * r ^ j) :=
    (summable_geometric_of_lt_one (rate β).coe_nonneg hr).mul_left _
  have hshift : Tendsto (fun j : ℕ => X (approx (j + k) x) ω) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat k).2 hz
  have hdist := dist_le_tsum_of_dist_le_of_tendsto₀ _ (f := fun j => X (approx (j + k) x) ω)
    (fun j => show dist (X (approx (j + k) x) ω) (X (approx (j.succ + k) x) ω) ≤
        r ^ k * r ^ j from by
      rw [← pow_add, Nat.add_comm k j, show j.succ + k = j + k + 1 by omega]
      have h := approx_step_bound (hω (j + k + 1) (by omega)) hx
      refine h.trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (rate β).coe_nonneg _) hr.le)
    hsum hshift
  rw [tsum_mul_left, tsum_geometric_of_lt_one (show 0 ≤ r from (rate β).coe_nonneg) hr] at hdist
  simpa only [zero_add] using hdist

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
private theorem continuous_of_goodPaths {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    {β : ℝ} (hβ : 0 < β) {ω : Ω} (hω : ω ∈ goodPaths X β) {f : (Fin n → ℝ) → E}
    (hf : ∀ x, Tendsto (fun j => X (approx j x) ω) atTop (𝓝 (f x))) :
    Continuous f := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_ge (‖x‖ + 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω R)
  let r : ℝ := rate β
  let B : ℝ := (1 - r)⁻¹
  have hB : Tendsto (fun k : ℕ => r ^ k * (2 * B + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rate β).coe_nonneg (rate_lt_one hβ)).mul_const
        (2 * B + 1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds hε))
  let k := max N K
  refine ⟨mesh k, mesh_pos k, fun y hy => ?_⟩
  have hyx : dist y x ≤ 1 := hy.le.trans (mesh_le_one k)
  have hny : ‖y‖ ≤ ‖x‖ + 1 := by
    rw [← dist_zero_right (a := y), ← dist_zero_right (a := x)]
    exact (dist_triangle y x 0).trans ((add_le_add hyx le_rfl).trans_eq (add_comm _ _))
  have hxR : ‖x‖ + 1 ≤ R := by linarith only [hR]
  have hyR : ‖y‖ + 1 ≤ R := by linarith only [hR, hny]
  have hgood : ∀ j ≥ k, ω ∉ badLevel X β R j :=
    fun j hj => hN j ((le_max_left N K).trans hj)
  have dx := dist_limit_le hβ hgood hxR (hf x)
  have dy := dist_limit_le hβ hgood hyR (hf y)
  have dxy := approx_near_bound (hgood k le_rfl) hyR hy.le
  calc
    dist (f y) (f x) ≤ dist (f y) (X (approx k y) ω) +
        (dist (X (approx k y) ω) (X (approx k x) ω) + dist (X (approx k x) ω) (f x)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ r ^ k * B + (r ^ k + r ^ k * B) := add_le_add
      (by rw [dist_comm]; exact dy) (add_le_add dxy dx)
    _ = r ^ k * (2 * B + 1) := by ring
    _ < ε := hK k (le_max_right N K)

omit [CompleteSpace E] in
private theorem ae_approx_tendsto {n : ℕ} {X : (Fin n → ℝ) → Ω → E}
    (hX : ∀ x, Measurable (X x)) {p q β : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hβ : 0 < β) (hgap : 0 < q - β * p)
    (hmom : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X x ω - X y ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q)
    (x : Fin n → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun k => X (approx k x) ω) atTop (𝓝 (X x ω)) := by
  obtain ⟨M, hM⟩ := hmom (‖x‖₊ + 1)
  have hx : ‖x‖ ≤ (↑(‖x‖₊ + 1) : ℝ) := by
    rw [NNReal.coe_add, coe_nnnorm, NNReal.coe_one]
    exact le_add_of_nonneg_right zero_le_one
  let B (k : ℕ) := {ω | (rate β : ℝ) ^ k < dist (X (approx k x) ω) (X x ω)}
  have hb (k : ℕ) : P (B k) ≤ (M : ℝ≥0∞) * (rate (q - β * p) : ℝ≥0∞) ^ k := by
    apply measure_bad_pair (hX _) (hX _) hp
    have hm := moment_le_rate hq (hM (approx k x)
      (by simpa only [NNReal.coe_add, coe_nnnorm, NNReal.coe_one] using norm_approx_le k x)
      x hx) (D := 1) (by simpa only [NNReal.coe_one, one_mul] using dist_approx_le k x)
    simpa only [NNReal.one_rpow, mul_one] using hm
  filter_upwards [ae_eventually_notMem
    (ne_top_of_le_ne_top (geom_tsum_ne_top hgap) (ENNReal.tsum_le_tsum hb))] with ω hω
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hω.mono fun k hk => le_of_not_gt hk)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (rate β).coe_nonneg (rate_lt_one hβ))

private theorem exists_continuous_modification_pi {n : ℕ}
    {X : (Fin n → ℝ) → Ω → E} (hX : ∀ x, Measurable (X x))
    {p q : ℝ} (hp : 0 < p) (hq : n < q)
    (hmom : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X x ω - X y ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q) :
    ∃ Y : (Fin n → ℝ) → Ω → E, (∀ x, Measurable (Y x)) ∧
      (∀ ω, Continuous fun x => Y x ω) ∧ ∀ x, Y x =ᵐ[P] X x := by
  classical
  let β := (q - n) / (2 * p)
  have hβ : 0 < β := div_pos (sub_pos.mpr hq) (mul_pos two_pos hp)
  have hgap : n < q - β * p := by
    have hβp : β * p = (q - n) / 2 := by dsimp [β]; field_simp
    linarith only [hq, hβp]
  have hq₀ : 0 ≤ q := (Nat.cast_nonneg n).trans hq.le
  let G := goodPaths X β
  have hG := measurableSet_goodPaths hX β
  have hL (ω : Ω) (h : ω ∈ G) (x : Fin n → ℝ) :=
    approx_tendsto_exists hβ h x
  let Y (x : Fin n → ℝ) (ω : Ω) := if h : ω ∈ G then (hL ω h x).choose else 0
  have hlim {ω : Ω} (h : ω ∈ G) (x : Fin n → ℝ) :
      Tendsto (fun k => X (approx k x) ω) atTop (𝓝 (Y x ω)) := by
    rw [show Y x ω = (hL ω h x).choose by simp only [Y, dite_eq_left h]]
    exact (hL ω h x).choose_spec
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro x
    let F (k : ℕ) (ω : Ω) := if ω ∈ G then X (approx k x) ω else 0
    refine measurable_of_tendsto_metrizable (f := F)
      (fun k => Measurable.ite hG (hX (approx k x)) measurable_const) (tendsto_pi_nhds.2 ?_)
    intro ω
    by_cases h : ω ∈ G
    · simpa only [F, ite_eq_left h] using hlim h x
    · simpa only [F, ite_eq_right h, Y, dite_eq_right h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0))
  · intro ω
    by_cases h : ω ∈ G
    · exact continuous_of_goodPaths hβ h (hlim h)
    · simpa only [Y, dite_eq_right h] using (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : E))
  · intro x
    filter_upwards [ae_goodPaths hX hp hq₀ hgap hmom,
      ae_approx_tendsto hX hp hq₀ hβ ((Nat.cast_nonneg n).trans_lt hgap) hmom x] with ω hω hconv
    exact tendsto_nhds_unique (hlim hω x) hconv

/-- A Euclidean-indexed process with local increment moment exponent greater than the dimension
has a jointly measurable modification with continuous paths. -/
theorem exists_continuous_modification_euclidean {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) → Ω → E} (hX : ∀ x, Measurable (X x))
    {p q : ℝ} (hp : 0 < p) (hq : n < q)
    (hmom : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X x ω - X y ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q) :
    ∃ Y : EuclideanSpace ℝ (Fin n) → Ω → E,
      Measurable (Function.uncurry fun ω x => Y x ω) ∧
      (∀ ω, Continuous fun x => Y x ω) ∧ ∀ x, Y x =ᵐ[P] X x := by
  let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L e := ⟨_, PiLp.lipschitzWith_toLp 2 _⟩
  have he (x : Fin n → ℝ) : ‖e x‖ ≤ L * ‖x‖ := by
    simpa only [e, WithLp.toLp_zero, dist_zero_right] using hL.dist_le_mul x 0
  have hq₀ : 0 ≤ q := (Nat.cast_nonneg n).trans hq.le
  have hm : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X (e x) ω - X (e y) ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q := by
    intro R
    obtain ⟨M, hM⟩ := hmom (L * R)
    refine ⟨M * L ^ q, fun x hx y hy => ?_⟩
    have hx' : ‖e x‖ ≤ (↑(L * R) : ℝ) :=
      (he x).trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)
    have hy' : ‖e y‖ ≤ (↑(L * R) : ℝ) :=
      (he y).trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
    refine (hM _ hx' _ hy').trans ?_
    have hd := ENNReal.rpow_le_rpow (hL x y) hq₀
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀, ← ENNReal.coe_rpow_of_nonneg _ hq₀] at hd
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hd _
  obtain ⟨Y, hYm, hYc, hYa⟩ :=
    exists_continuous_modification_pi (X := X ∘ e) (fun x => hX (e x)) hp hq hm
  let Z (x : EuclideanSpace ℝ (Fin n)) := Y (WithLp.ofLp x)
  have hZc (ω : Ω) : Continuous fun x => Z x ω :=
    (hYc ω).comp (PiLp.continuous_ofLp 2 _)
  have hZm := measurable_uncurry_of_continuous_of_measurable hZc (fun x => hYm (WithLp.ofLp x))
  refine ⟨Z, hZm.comp measurable_swap, hZc, fun x => ?_⟩
  simpa only [Z, Function.comp_apply, e, WithLp.toLp_ofLp] using hYa (WithLp.ofLp x)

/-- A process on nonnegative time with local increment moment exponent greater than one
has a measurable modification with continuous paths. -/
theorem exists_continuous_modification_nnreal {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hmom : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ s ≤ T, ∀ t ≤ T,
      ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ p ∂P ≤ M * edist s t ^ q) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t => Y t ω) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  let proj (x : Fin 1 → ℝ) := (x 0).toNNReal
  let emb (t : ℝ≥0) : Fin 1 → ℝ := fun _ => t
  have hlip : LipschitzWith 1 proj := by
    intro x y
    rw [ENNReal.coe_one, one_mul]
    have h := Real.lipschitzWith_toNNReal (x 0) (y 0)
    rw [ENNReal.coe_one, one_mul] at h
    exact h.trans (edist_le_pi_edist x y 0)
  have hproj (x : Fin 1 → ℝ) : proj x ≤ ‖x‖₊ := by
    have h := hlip.dist_le_mul x 0
    have hz : proj 0 = 0 := by simp [proj]
    rw [hz, NNReal.coe_one, one_mul, dist_zero_right (a := x)] at h
    change dist (proj x : ℝ) (0 : ℝ) ≤ ‖x‖ at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (proj x).coe_nonneg] at h
    exact_mod_cast h
  have hm : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
      ∫⁻ ω, ‖X (proj x) ω - X (proj y) ω‖ₑ ^ p ∂P ≤ M * edist x y ^ q := by
    intro R
    obtain ⟨M, hM⟩ := hmom R
    refine ⟨M, fun x hx y hy => ?_⟩
    have hd := hlip x y
    rw [ENNReal.coe_one, one_mul] at hd
    refine (hM (proj x) ((hproj x).trans hx) (proj y) ((hproj y).trans hy)).trans ?_
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hd (by linarith only [hq])) _
  obtain ⟨Y, hYm, hYc, hYa⟩ :=
    exists_continuous_modification_pi (X := X ∘ proj) (fun x => hX (proj x)) hp (by simpa only [Nat.cast_one] using hq) hm
  refine ⟨Y ∘ emb, fun t => hYm (emb t), fun ω => (hYc ω).comp ?_, fun t => ?_⟩
  · exact continuous_pi fun _ => NNReal.continuous_coe
  · simpa [proj, emb] using hYa (emb t)

end MatrixChaos.Kolmogorov
