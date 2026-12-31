module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import ScalarMultifractal.Thin.Rates.Cell
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Thin.Block.Trees
import ScalarMultifractal.Thin.Trees.Dimension

/-! # Many good cells of scale `-N` (Theorem 3.14, Step 3)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 3. Let `H = (N - 2) γ log 3` be large. On an event of
probability at least `1 - u₀` at least `e^{-(J₀+v)H} 3^{d(N-2)}` cells `Q` of `A_*` of scale `-N` have `y_Q ≥ c e^{x₀H}`,
`|B_Q|² ≥ c ϱ e^{x₀H}` and normalized increments on `9Q` at least `c (ϱ e^{x₀H})^q`, with `ϱ = σ̄_0/σ̄_{2-N}`. They are
the last generation of the trees of Lemma 9.8 with `⌊H/L⌋` blocks of nearly equal lengths. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block ScalarMultifractal.Increments
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

open Classical in
/-- The generations of a tree have at least the product of the numbers of children. -/
private theorem prod_le_card {T : ℕ → Finset (Fin d → ℤ)} {s : ℕ → ℤ} {B : ℕ → ℕ} {j : ℕ} (h0 : T 0 = {0})
    (h : ∀ g < j, ∀ p ∈ T g, ((T (g + 1)).filter fun q ↦
      cube (0 + latticePt (s (g + 1)) q) (s (g + 1)) ⊆ cube (0 + latticePt (s g) p) (s g)).card = B g) :
    ∀ g ≤ j, ∏ i ∈ Finset.range g, B i ≤ (T g).card := by
  intro g
  induction g with
  | zero => simp [h0]
  | succ g ih =>
    intro hg
    have h1 : ((T g).biUnion fun p ↦ (T (g + 1)).filter fun q ↦
        cube (0 + latticePt (s (g + 1)) q) (s (g + 1)) ⊆ cube (0 + latticePt (s g) p) (s g)).card = (T g).card * B g := by
      rw [Finset.card_biUnion, Finset.sum_congr rfl (h g (by omega)), Finset.sum_const, smul_eq_mul]
      intro p _ p' _ hpp
      refine Finset.disjoint_left.2 fun q hq hq' ↦ hpp ?_
      have h2 := (Finset.mem_filter.1 hq).2
      have h3 := (Finset.mem_filter.1 hq').2
      rw [zero_add, zero_add] at h2 h3
      exact Trees.parent_unique h2 h3
    rw [Finset.prod_range_succ]
    refine (Nat.mul_le_mul_right _ (ih (by omega))).trans (h1.symm.le.trans (Finset.card_le_card ?_))
    exact Finset.biUnion_subset.2 fun p _ ↦ Finset.filter_subset _ _

/-- `n` as a sum of `j` integers which differ by at most one. -/
private theorem exists_split (n : ℕ) {j : ℕ} (hj : 0 < j) :
    ∃ Ms : ℕ → ℕ, ∑ i ∈ Finset.range j, Ms i = n ∧ ∀ i, |(Ms i : ℝ) - n / j| ≤ 1 := by
  refine ⟨fun i ↦ n / j + if i < n % j then 1 else 0, ?_, fun i ↦ ?_⟩
  · have hf : (Finset.range j).filter (· < n % j) = Finset.range (n % j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have := Nat.mod_lt n hj
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_filter, hf,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact Nat.div_add_mod n j
  · have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have h1 : ((n / j : ℕ) : ℝ) ≤ n / j := Nat.cast_div_le
    have h2 : (n : ℝ) / j < (n / j : ℕ) + 1 := by
      rw [div_lt_iff₀ hj']
      rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.cast_lt, mul_comm]
      exact Nat.lt_mul_div_succ n hj
    rw [abs_le]
    beta_reduce
    split_ifs <;> push_cast <;> constructor <;> linarith only [h1, h2]

/-- The product of the numbers of children. -/
private theorem prod_children_ge {β L H J₀ v : ℝ} (hβ : β = Real.exp (-((J₀ + v / 2) * L)))
    (hLv : 2 * Real.log 2 ≤ v * L) (hJ : 0 ≤ J₀) (hv : 0 < v) {j n : ℕ} {Ms : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range j, Ms i = n) (hjL : j * L ≤ H) (h1 : ∀ i < j, 1 ≤ β * 3 ^ (d * Ms i)) :
    Real.exp (-((J₀ + v) * H)) * 3 ^ (d * n) ≤ ((∏ i ∈ Finset.range j, ⌊β * 3 ^ (d * Ms i)⌋₊ : ℕ) : ℝ) := by
  have hβ0 : 0 < β := hβ ▸ Real.exp_pos _
  have h2 : (β / 2) ^ j * 3 ^ (d * n) ≤ ((∏ i ∈ Finset.range j, ⌊β * 3 ^ (d * Ms i)⌋₊ : ℕ) : ℝ) := by
    have h3 : (β / 2) ^ j * 3 ^ (d * n) = ∏ i ∈ Finset.range j, (β / 2 * (3 : ℝ) ^ (d * Ms i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, hsum]
    rw [h3, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
    have h4 := h1 i (Finset.mem_range.1 hi)
    have h5 := Nat.lt_floor_add_one (β * (3 : ℝ) ^ (d * Ms i))
    have h6 : (1 : ℝ) ≤ ⌊β * (3 : ℝ) ^ (d * Ms i)⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast h4)
    linarith only [h5, h6]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2
  have h3 : β / 2 = Real.exp (-((J₀ + v / 2) * L + Real.log 2)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos, hβ, div_eq_mul_inv]
  rw [h3, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h4 : (J₀ + v / 2) * L + Real.log 2 ≤ (J₀ + v) * L := by linarith only [hLv]
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) j)
  have h6 := mul_le_mul_of_nonneg_left hjL (add_nonneg hJ hv.le)
  linarith only [h5, h6]

/-- **The good cells of scale `-N`.** -/
theorem exists_good_cells (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q : ℝ} (hq : 0 < q) (hq1 : 2 * q ≤ 1) {x₀ θ J₀ v : ℝ} (hJ₀ : 0 ≤ J₀)
    (hv : 0 < v) (hθ : 0 < θ) (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : ∀ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J₀ + v / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : ℝ, 0 < u₀ → ∃ γ₀ H₀ η₀ : ℝ, 0 < γ₀ ∧ 0 < η₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ N : ℕ, 2 ≤ N → H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 → molecularRatio M.nu γ cstar (2 - (N : ℤ)) ≤ η₀ →
    ∃ A : Set (ℤ → ShellField d), M.P.toMeasure Aᶜ ≤ ENNReal.ofReal u₀ ∧
      ∀ ω ∈ A, ∀ S₀ : ι → Vec d, 1 ≤ slopeSq S₀ → ∃ T ⊆ cellFin d (-(N : ℤ)) (-2),
        Real.exp (-((J₀ + v) * (((N : ℝ) - 2) * γ * Real.log 3))) * 3 ^ (d * (N - 2)) ≤ (T.card : ℝ) ∧
        ∀ y ∈ T, c * Real.exp (x₀ * (((N : ℝ) - 2) * γ * Real.log 3)) ≤
            cellEnergy M S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
          c * (sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) * Real.exp (x₀ * (((N : ℝ) - 2) * γ * Real.log 3))) ≤
            gradSq M S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
          ∃ a, ENNReal.ofReal (c * (((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q) * (sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) *
              Real.exp (x₀ * (((N : ℝ) - 2) * γ * Real.log 3))) ^ q)) ≤
            pairMean (viscousSol M (S₀ a) ω) (2 * q) (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) := by
  obtain ⟨C, Ce₁, hC, hCe₁, HT⟩ := exists_block_trees ι d hd cstar hc
  obtain ⟨c₀, Ce₂, hc₀, hCe₂, HC⟩ := exists_cell_lower ι d hd cstar hc hq hq1
  set K : ℝ := 16 * 3 ^ d with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith only [this, hK]
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨L, ⟨hL, hAL, B, hB, hband⟩, hLv⟩ := ((hband (Real.log (4 * C * K / cP d))).and
    ((tendsto_id.const_mul_atTop hv).eventually_ge_atTop (2 * Real.log 2))).exists
  set β : ℝ := Real.exp (-((J₀ + v / 2) * L)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  obtain ⟨b₁, t₁, -, ht₁, HT⟩ := HT K θ L β B x₀ le_rfl hθ hL hβ0 hB hAL Ω₀ P₀ G₀ hG₀ hband
  obtain ⟨b₂, t₂, γ₇, ht₂, hγ₇, HC⟩ := HC K hK1
  set b := max b₁ b₂ with hb
  set t : ℝ := min (min t₁ t₂) (1 / ((Ce₁ + Ce₂) * (b + 1))) with ht
  have ht0 : 0 < t := lt_min (lt_min ht₁.1 ht₂.1) (by positivity)
  have hbt : (Ce₁ + Ce₂) * b * t ≤ 1 := by
    have h1 : t ≤ 1 / ((Ce₁ + Ce₂) * (b + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (Ce₁ + Ce₂) * t := by positivity
    linarith only [h1, h2]
  have hbt0 : 0 ≤ (b : ℝ) * t := by positivity
  set E : ℝ := Real.exp (-(8 * θ * L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨min E (min (c₀ * E) (c₀ * E ^ q)), by positivity, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨γ₄, η₃, hγ₄, hη₃, HT⟩ := HT b t (le_max_left _ _)
    ⟨ht0, (min_le_left _ _).trans (min_le_left _ _)⟩
    (by linarith only [hbt, mul_nonneg hCe₂.le hbt0]) (min u₀ (β / 4)) (by positivity)
    (by linarith only [min_le_right u₀ (β / 4)])
  -- the blocks
  set η : ℝ := min (min η₃ (L / 2)) (θ * L / 2 / (|x₀| + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨min (min γ₄ γ₇) (min (η / (2 * Real.log 3)) (1 / (2 * (J₀ + v / 2)))), L * (2 * L / η + 2), η₃,
    by positivity, hη₃, fun γ M hM hR hγ N hN hH hρ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ * Real.log 3 ≤ η / 2 := by
    have := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hγ2 : γ * (J₀ + v / 2) ≤ 1 / 2 := by
    have := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  set H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3 with hHdef
  have hn : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by push_cast [hN]; ring
  have hHL : 2 * L / η + 2 ≤ H / L := by rw [le_div_iff₀ hL]; linarith only [hH]
  have h2L : 0 < 2 * L / η := by positivity
  set j := ⌊H / L⌋₊ with hj
  have hH0 : 0 ≤ H / L := by linarith only [hHL, h2L]
  have hj1 : (j : ℝ) ≤ H / L := Nat.floor_le hH0
  have hj2 : H / L < j + 1 := Nat.lt_floor_add_one _
  have hj3 : 2 * L / η < j := by linarith only [hj2, hHL]
  have hj0 : (0 : ℝ) < j := h2L.trans hj3
  have hj0' : 0 < j := Nat.cast_pos.1 hj0
  have hjL : j * L ≤ H := (le_div_iff₀ hL).1 hj1
  obtain ⟨Ms, hsum, hMs⟩ := exists_split (N - 2) hj0'
  have hblock (i : ℕ) : |γ * Ms i * Real.log 3 - L| ≤ η := by
    have h1 := abs_le.1 (hMs i)
    have h2 : γ * Real.log 3 * ((N - 2 : ℕ) / j : ℝ) = H / j := by rw [hn, hHdef]; ring
    have h3 : L ≤ H / j := by rw [le_div_iff₀ hj0]; linarith only [hjL]
    have h4 : H / j ≤ L + η / 2 := by
      rw [div_le_iff₀ hj0]
      have h5 := (div_lt_iff₀ hL).1 hj2
      have h6 := (div_lt_iff₀ hη0).1 hj3
      linarith only [h5, h6]
    have h5 : 0 < γ * Real.log 3 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h1.1 h5.le
    have h7 := mul_le_mul_of_nonneg_left h1.2 h5.le
    rw [mul_sub, h2] at h6 h7
    rw [abs_le]
    constructor <;> linarith only [h3, h4, h6, h7, hγ1]
  obtain ⟨Ev, HT⟩ := HT γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hsumZ : ∑ i ∈ Finset.range j, (Ms i : ℤ) = (N : ℤ) - 2 := by
    rw [← Nat.cast_sum, hsum]
    omega
  have hscale : treeScale (-2) Ms j = -(N : ℤ) := by rw [treeScale, hsumZ]; ring
  obtain ⟨-, hP, HT⟩ := HT j Ms
    (fun i _ ↦ (hblock i).trans ((min_le_left _ _).trans (min_le_left _ _))) (-2) 0 le_rfl
    (TwoLevel.chainA_cube_subset 0 (by norm_num)) (by
      rwa [hscale, show -(N : ℤ) + 2 = 2 - (N : ℤ) by ring])
  refine ⟨survival Ev β j Ms (-2) 0, hP.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    fun ω hω S₀ hS₀ ↦ ?_⟩
  obtain ⟨T, hT0, hT⟩ := HT ω hω S₀ x₀ (slopeSq S₀) (one_pos.trans_le hS₀) (by simpa using hθ.le)
    (fun i _ ↦ by
      have h1 := (hblock i).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 := abs_nonneg (γ * Ms i * Real.log 3 - L)
      linarith only [h1, h2]) (Or.inr ⟨rfl, rfl, rfl⟩)
  simp only [zero_add] at hT
  obtain ⟨g, hg⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
  have hlast := hT g (by omega)
  rw [← hg, hscale] at hlast
  refine ⟨T j, hlast.1, ?_, fun y hy ↦ ?_⟩
  · refine (prod_children_ge (d := d) hβ hLv hJ₀ hv hsum hjL fun i _ ↦ ?_).trans
      (Nat.cast_le.2 (prod_le_card (s := treeScale (-2) Ms) hT0 (fun g hg ↦ (hT g hg).2.1) j le_rfl))
    have h1 : L / 2 ≤ γ * Ms i * Real.log 3 := by
      have h2 := (abs_le.1 ((hblock i).trans ((min_le_left _ _).trans (min_le_right _ _)))).1
      linarith only [h2]
    have h2 : (J₀ + v / 2) * L ≤ Ms i * Real.log 3 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (J₀ + v / 2) by positivity)
      have h4 := mul_le_mul_of_nonneg_right hγ2 (show (0 : ℝ) ≤ 2 * (Ms i * Real.log 3) by positivity)
      linarith only [h3, h4]
    have h3 : Real.exp (Ms i * Real.log 3) ≤ (3 : ℝ) ^ (d * Ms i) := by
      rw [Real.exp_nat_mul, Real.exp_log three_pos]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    calc (1 : ℝ) = β * Real.exp ((J₀ + v / 2) * L) := by rw [hβ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ β * Real.exp (Ms i * Real.log 3) := by gcongr
      _ ≤ _ := by gcongr
  · obtain ⟨hy1, hy2, hy3⟩ := hlast.2.2.2 y hy
    have hyE : E * Real.exp (x₀ * H) ≤ cellEnergy M S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω := by
      have h1 : ∑ i ∈ Finset.range j, γ * Ms i * Real.log 3 = H := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hn, hHdef]
        ring
      rw [h1] at hy3
      have h2 : 0 < slopeSq S₀ := one_pos.trans_le hS₀
      have h3 := (abs_le.1 hy3).1
      have h4 : x₀ * H - 8 * θ * L ≤
          Real.log (cellEnergy M S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω / slopeSq S₀) := by
        linarith only [h3]
      rw [Real.le_log_iff_exp_le (div_pos hy2.1 h2), le_div_iff₀ h2] at h4
      refine le_trans ?_ h4
      rw [hE, ← Real.exp_add, show -(8 * θ * L) + x₀ * H = x₀ * H - 8 * θ * L by ring]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hS₀
    obtain ⟨h1, a, h2⟩ := HC γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) b t (le_max_right _ _)
      ⟨ht0, (min_le_left _ _).trans (min_le_right _ _)⟩ (by linarith only [hbt, mul_nonneg hCe₁.le hbt0])
      S₀ _ _ ω hy1 hy2
    rw [show -(N : ℤ) + 2 = 2 - (N : ℤ) by ring] at h1 h2
    have hr : 0 < sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) :=
      div_pos (Annealed.sigmaBar M 0).2 (Annealed.sigmaBar M _).2
    have hrE : E * (sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) * Real.exp (x₀ * H)) ≤
        sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) *
          cellEnergy M S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hyE hr.le
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans hyE, ?_, a, ?_⟩
    · refine le_trans ?_ h1
      refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrE hc₀.le
    · refine (ENNReal.ofReal_le_ofReal ?_).trans h2
      refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans ?_
      rw [mul_assoc, mul_left_comm (E ^ q), ← Real.mul_rpow hE0.le (by positivity)]
      gcongr

end ScalarMultifractal.Thin.Rates
