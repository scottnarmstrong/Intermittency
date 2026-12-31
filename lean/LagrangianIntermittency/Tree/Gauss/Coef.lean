module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Tree.Gauss.Scale
import IntermittentField.Genealogy.Split.Main.Scales

/-! # The displacements of Lemma 16.1 and their scale coefficients

`sections/13-tree.tex:5-7, 14-18`. With `r_j = ∑_{l<j} √(2α_l) 3^{s_l} N_l` (so `x_j = x_1 + r_j`),
`r_j - r_i = 3^S ∑_{i≤l<j} a_l N_l` where `S = max_{i≤l<j} s_l` and `a_l = √(2α_l) 3^{s_l - S} ∈ [0, √(2α₊)]`, and
`a_l ≥ √(2α₋)` for some `l`. Along a subsequence the coefficient vectors converge (`exists_subseq_shiftCoef`), and for
almost every `(N_l)` the limit `∑ a_l N_l` is nonzero, so that the pair scales satisfy the hypothesis of
`tendsto_height_pairScale`. -/

public section

open Filter Topology Homogenization IntermittentField MeasureTheory ProbabilityTheory

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The displacement `r_j = ∑_{l<j} √(2α_l) 3^{s_l} N_l` of the `j`-th point (`e.tree.points`, `x_j = x_1 + r_j`;
the points and the lags are indexed from `0`). -/
@[expose] def treeShift (α : Fin (r - 1) → ℝ) (s : Fin (r - 1) → ℤ) (ν : Fin (r - 1) → Vec d)
    (j : Fin r) : Vec d :=
  ∑ l : Fin (r - 1), if l.val < j.val then (Real.sqrt (2 * α l) * (3 : ℝ) ^ s l) • ν l else 0

/-- The largest scale `s_l` with `i ≤ l < j` (`0` if there is none). -/
@[expose] def blockScale (s : Fin (r - 1) → ℤ) (i j : Fin r) : ℤ :=
  sSup (s '' {l : Fin (r - 1) | i.val ≤ l.val ∧ l.val < j.val})

/-- The coefficients `√(2α_l) 3^{s_l - S}`, `i ≤ l < j` (zero outside the block). -/
@[expose] def shiftCoef (α : Fin (r - 1) → ℝ) (s : Fin (r - 1) → ℤ) (i j : Fin r) :
    Fin (r - 1) → ℝ := fun l ↦
  if i.val ≤ l.val ∧ l.val < j.val then Real.sqrt (2 * α l) * (3 : ℝ) ^ (s l - blockScale s i j) else 0

/-- The first displacement vanishes: `x_1 = x_1 + r_1`. -/
theorem treeShift_zero (α : Fin (r - 1) → ℝ) (s : Fin (r - 1) → ℤ) (ν : Fin (r - 1) → Vec d)
    (j : Fin r) (hj : j.val = 0) : treeShift α s ν j = 0 := by
  simp [treeShift, hj]

private theorem treeShift_sub (α : Fin (r - 1) → ℝ) (s : Fin (r - 1) → ℤ) (ν : Fin (r - 1) → Vec d)
    {i j : Fin r} (hij : i ≤ j) :
    treeShift α s ν j - treeShift α s ν i =
      (3 : ℝ) ^ blockScale s i j • ∑ l, shiftCoef α s i j l • ν l := by
  have hij' : i.val ≤ j.val := hij
  rw [treeShift, treeShift, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [shiftCoef, smul_smul]
  by_cases h1 : l.val < i.val
  · simp [h1, show l.val < j.val by omega, show ¬ i.val ≤ l.val by omega]
  · by_cases h2 : l.val < j.val
    · have h3 : i.val ≤ l.val := by omega
      simp only [h1, h2, h3, ite_false, ite_true, and_self, sub_zero]
      congr 1
      rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _), mul_assoc, ← zpow_add₀ (by norm_num)]
      simp
    · simp [h1, h2]

private theorem blockScale_spec (s : Fin (r - 1) → ℤ) {i j : Fin r} (hij : i < j) :
    (∀ l : Fin (r - 1), i.val ≤ l.val → l.val < j.val → s l ≤ blockScale s i j) ∧
      ∃ l : Fin (r - 1), i.val ≤ l.val ∧ l.val < j.val ∧ s l = blockScale s i j := by
  have hi : i.val < r - 1 := by have := j.isLt; have : i.val < j.val := hij; omega
  have hfin : (s '' {l : Fin (r - 1) | i.val ≤ l.val ∧ l.val < j.val}).Finite := (Set.toFinite _).image s
  have hne : (s '' {l : Fin (r - 1) | i.val ≤ l.val ∧ l.val < j.val}).Nonempty :=
    ⟨s ⟨i.val, hi⟩, ⟨i.val, hi⟩, ⟨le_rfl, hij⟩, rfl⟩
  refine ⟨fun l h1 h2 ↦ le_csSup hfin.bddAbove ⟨l, ⟨h1, h2⟩, rfl⟩, ?_⟩
  obtain ⟨l, hl, hl'⟩ := hne.csSup_mem hfin
  exact ⟨l, hl.1, hl.2, hl'⟩

private theorem shiftCoef_mem {α : Fin (r - 1) → ℝ} {αm αp : ℝ} (hα : ∀ l, α l ∈ Set.Icc αm αp)
    (s : Fin (r - 1) → ℤ) (i j : Fin r) (l : Fin (r - 1)) :
    shiftCoef α s i j l ∈ Set.Icc 0 (Real.sqrt (2 * αp)) := by
  unfold shiftCoef
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    have hij : i < j := by have : i.val < j.val := by omega
                           exact this
    have h1 : (3 : ℝ) ^ (s l - blockScale s i j) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by linarith [(blockScale_spec s hij).1 l h.1 h.2])
    calc Real.sqrt (2 * α l) * (3 : ℝ) ^ (s l - blockScale s i j) ≤ Real.sqrt (2 * αp) * 1 :=
        mul_le_mul (Real.sqrt_le_sqrt (by linarith [(hα l).2])) h1 (by positivity) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  · exact ⟨le_rfl, Real.sqrt_nonneg _⟩

private theorem exists_shiftCoef_ge {α : Fin (r - 1) → ℝ} {αm αp : ℝ} (hα : ∀ l, α l ∈ Set.Icc αm αp)
    (s : Fin (r - 1) → ℤ) {i j : Fin r} (hij : i < j) :
    ∃ l, Real.sqrt (2 * αm) ≤ shiftCoef α s i j l := by
  obtain ⟨l, h1, h2, h3⟩ := (blockScale_spec s hij).2
  refine ⟨l, ?_⟩
  simp only [shiftCoef, h1, h2, and_self, ite_true, h3, sub_self, zpow_zero, mul_one]
  exact Real.sqrt_le_sqrt (by linarith [(hα l).1])

/-- Along a subsequence of every subsequence, all the coefficient vectors converge, to nonzero limits. -/
theorem exists_subseq_shiftCoef {αm αp : ℝ} (hαm : 0 < αm) (α : ℕ → Fin (r - 1) → ℝ)
    (hα : ∀ N l, α N l ∈ Set.Icc αm αp) (s : ℕ → Fin (r - 1) → ℤ) :
    ∃ (a : Fin r → Fin r → Fin (r - 1) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i j : Fin r, i < j → a i j ≠ 0 ∧
        Tendsto (fun N ↦ shiftCoef (α (φ N)) (s (φ N)) i j) atTop (𝓝 (a i j)) := by
  set K : Set (Fin r → Fin r → Fin (r - 1) → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc 0 (Real.sqrt (2 * αp)) with hK
  have hKc : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨a, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun N i j ↦ shiftCoef (α N) (s N) i j)
    fun N i _ j _ l _ ↦ shiftCoef_mem (hα N) (s N) i j l
  refine ⟨a, φ, hφ, fun i j hij ↦ ?_⟩
  have hij' : Tendsto (fun N ↦ shiftCoef (α (φ N)) (s (φ N)) i j) atTop (𝓝 (a i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
  refine ⟨?_, hij'⟩
  have hcl : IsClosed {b : Fin (r - 1) → ℝ | ∃ l, Real.sqrt (2 * αm) ≤ b l} := by
    have : {b : Fin (r - 1) → ℝ | ∃ l, Real.sqrt (2 * αm) ≤ b l} =
        ⋃ l, {b | Real.sqrt (2 * αm) ≤ b l} := by ext; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun l ↦ isClosed_le continuous_const (continuous_apply l)
  obtain ⟨l, hl⟩ := hcl.mem_of_tendsto hij' (Eventually.of_forall fun N ↦
    exists_shiftCoef_ge (hα (φ N)) (s (φ N)) hij)
  intro h0
  have : Real.sqrt (2 * αm) ≤ 0 := by simpa [h0] using hl
  exact absurd (Real.sqrt_pos.2 (by linarith)) this.not_gt

/-- The infimum over the block `{l | i ≤ l < j}` of the limits `θ_l`. -/
private theorem iInf_block_eq_inf' {i j : Fin r} (hij : i < j) (θ : Fin (r - 1) → ℝ) (hB : (Finset.univ.filter
    fun l : Fin (r - 1) ↦ i.val ≤ l.val ∧ l.val < j.val).Nonempty) :
    (⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l) =
      (Finset.univ.filter fun l : Fin (r - 1) ↦ i.val ≤ l.val ∧ l.val < j.val).inf' hB θ := by
  have hmin : min i.val j.val = i.val := min_eq_left (le_of_lt hij)
  have hmax : max i.val j.val = j.val := max_eq_right (le_of_lt hij)
  have hiff : ∀ l : Fin (r - 1), (min i.val j.val ≤ l.val ∧ l.val < max i.val j.val) ↔
      (i.val ≤ l.val ∧ l.val < j.val) := fun l ↦ by rw [hmin, hmax]
  refine ((Equiv.subtypeEquivRight hiff).iInf_comp
    (g := fun l : {l : Fin (r - 1) // i.val ≤ l.val ∧ l.val < j.val} ↦ θ l.1)).trans ?_
  obtain ⟨l₀, hl₀⟩ := hB
  have : Nonempty {l : Fin (r - 1) // i.val ≤ l.val ∧ l.val < j.val} :=
    ⟨⟨l₀, by simpa using hl₀⟩⟩
  refine le_antisymm ?_ (le_ciInf fun l ↦ Finset.inf'_le _ (by simpa using l.2))
  exact Finset.le_inf' _ _ fun l hl ↦ ciInf_le (Set.finite_range _).bddBelow
    (⟨l, by simpa using hl⟩ : {l : Fin (r - 1) // i.val ≤ l.val ∧ l.val < j.val})

/-- For almost every `(N_l)`, once the coefficient vectors converge, the height at the pair scale of
`x_1 + r_i` and `x_1 + r_j` (`i < j`) converges to `min_{i ≤ l < j} θ_l`. -/
private theorem tendsto_height_treeShift (ν₀ γ : ℕ → ℝ) {cstar : ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hc : 0 < cstar) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (α : ℕ → Fin (r - 1) → ℝ) (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop) (θ : Fin (r - 1) → ℝ)
    (hθ : ∀ l, Tendsto (fun N ↦ height (ν₀ N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (η : Fin (r - 1) → Vec d) {i j : Fin r} (hij : i < j) (a : Fin (r - 1) → ℝ)
    (ha : Tendsto (fun N ↦ shiftCoef (α N) (s N) i j) atTop (𝓝 a)) (hw : ∑ l, a l • η l ≠ 0) :
    Tendsto (fun N ↦ height (ν₀ N) (γ N) cstar (m N)
      (pairScale (m N) (treeShift (α N) (s N) η i) (treeShift (α N) (s N) η j) (n N) (n N))) atTop
      (𝓝 (⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l)) := by
  classical
  have hi : i.val < r - 1 := by have := j.isLt; have : i.val < j.val := hij; omega
  have hB : (Finset.univ.filter fun l : Fin (r - 1) ↦ i.val ≤ l.val ∧ l.val < j.val).Nonempty :=
    ⟨⟨i.val, hi⟩, by simpa using hij⟩
  rw [iInf_block_eq_inf' hij θ hB]
  have hconv : Tendsto (fun N ↦ ∑ l, shiftCoef (α N) (s N) i j l • η l) atTop (𝓝 (∑ l, a l • η l)) :=
    tendsto_finsetSum _ fun l _ ↦ (tendsto_pi_nhds.1 ha l).smul_const (η l)
  have hnorm : 0 < ‖∑ l, a l • η l‖ := norm_pos_iff.2 hw
  have hev : ∀ᶠ N in atTop, ‖∑ l, a l • η l‖ / 2 < ‖∑ l, shiftCoef (α N) (s N) i j l • η l‖ ∧
      ‖∑ l, shiftCoef (α N) (s N) i j l • η l‖ < 2 * ‖∑ l, a l • η l‖ :=
    (hconv.norm).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine tendsto_height_pairScale ν₀ γ hγ hγ0 hc m n _ hB s (fun N ↦ blockScale (s N) i j)
    (fun N l hl ↦ by
      have hl' := (Finset.mem_filter.1 hl).2
      exact (blockScale_spec (s N) hij).1 l hl'.1 hl'.2)
    (fun N ↦ by
      obtain ⟨l, h1, h2, h3⟩ := (blockScale_spec (s N) hij).2
      exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, h3⟩)
    θ (fun l _ ↦ hsn l) (fun l _ ↦ hms l) (fun l _ ↦ hθ l) _ _ (ρ₁ := ‖∑ l, a l • η l‖ / 2)
    (ρ₂ := 2 * ‖∑ l, a l • η l‖) (by positivity) (by linarith) ?_
  filter_upwards [hev] with N hN
  have h3 : (0 : ℝ) < 3 ^ blockScale (s N) i j := zpow_pos (by norm_num) _
  rw [norm_sub_rev, treeShift_sub _ _ _ hij.le, norm_smul, Real.norm_of_nonneg h3.le]
  constructor <;> nlinarith [hN.1, hN.2]

/-- The limit heights of Lemma 16.1: `H_m(n) → λ` on the diagonal, `min_{i ≤ l < j} θ_l` off it. -/
@[expose] def treeLam (lam : ℝ) (θ : Fin (r - 1) → ℝ) (i j : Fin r) : ℝ :=
  if i = j then lam else
    ⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l

/-- All the pair-scale heights converge, to `treeLam`, once the coefficient vectors converge. -/
theorem tendsto_height_pair_all (ν₀ γ : ℕ → ℝ) {cstar : ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hc : 0 < cstar) (m n : ℕ → ℤ) (hnm : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlim : Tendsto (fun N ↦ height (ν₀ N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (s : ℕ → Fin (r - 1) → ℤ) (α : ℕ → Fin (r - 1) → ℝ)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop) (θ : Fin (r - 1) → ℝ)
    (hθ : ∀ l, Tendsto (fun N ↦ height (ν₀ N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (η : Fin (r - 1) → Vec d) (a : Fin r → Fin r → Fin (r - 1) → ℝ)
    (ha : ∀ i j : Fin r, i < j → Tendsto (fun N ↦ shiftCoef (α N) (s N) i j) atTop (𝓝 (a i j)))
    (hw : ∀ i j : Fin r, i < j → ∑ l, a i j l • η l ≠ 0) (i j : Fin r) :
    Tendsto (fun N ↦ height (ν₀ N) (γ N) cstar (m N)
      (pairScale (m N) (treeShift (α N) (s N) η i) (treeShift (α N) (s N) η j) (n N) (n N))) atTop
      (𝓝 (treeLam lam θ i j)) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [treeLam, h.ne, ↓reduceIte]
    exact tendsto_height_treeShift ν₀ γ hγ hγ0 hc m n s α hsn hms θ hθ η h _ (ha i j h) (hw i j h)
  · simp only [treeLam, ↓reduceIte]
    refine hlim.congr fun N ↦ ?_
    rw [gnsplit_pairScale_self _ _ (hnm N)]
  · simp only [treeLam, h.ne', ↓reduceIte]
    simp only [gnsplit_pairScale_comm (m _) (treeShift _ _ η i)]
    rw [min_comm, max_comm]
    exact tendsto_height_treeShift ν₀ γ hγ hγ0 hc m n s α hsn hms θ hθ η h _ (ha j i h) (hw j i h)

end

end LagrangianIntermittency.Tree
