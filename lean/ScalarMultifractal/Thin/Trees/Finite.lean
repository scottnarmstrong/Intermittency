module

public import AnomalousScaling.Frozen.Defs.molecularRatio
public import ScalarMultifractal.Thin.Trees.Reindex
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Block.Geometry
import ScalarMultifractal.Thin.Block.Survival
import ScalarMultifractal.Thin.Block.Trees
import ScalarMultifractal.Thin.Trees.LeafCount
import ScalarMultifractal.Thin.Trees.SeedEnergy
import ScalarMultifractal.Thin.Trees.Select

/-! # Finite trees at positive viscosity (Lemma 9.9, Steps 1–4)

Source: `sections/09-thin.tex:104-110`. The constants are chosen in the order of the source. For small
`γ`, every height `J`, every depth `k ≥ k₀` and small molecular ratios there are events of the leaves of
scale `-(k + 2)`, with the sum of the probabilities at most `C₀ 3^{(d-c)(k+2)}`, such that if the leaves whose events occur carry at
most a quarter of the energy of `A_*`, then a seed `R` with `y_R ≥ c₁ y_{A_*}` carries, for every exponent
of the interval, a tree of height `J`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The window of a seed has at most `9^d` times the energy density of the cell. -/
private theorem seed_window_energy_le [NeZero d] (M : ABKModel d) (S₀ : ι → Vec d)
    (ω : ℤ → ShellField d) (b : ℕ) (l : ℤ) (a : Fin d → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hA : cube (latticePt l a) l ⊆ cube 0 0) :
    cellEnergy M S₀ (cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - 2)) ω ≤
      9 ^ d * cellEnergy M S₀ (cube (latticePt l a) l) ω := by
  let c : Fin d → ℤ := fun i ↦ if i = 0 then 3 * σ else 0
  have hc : latticePt (l - b - 4) (seedIndex b a σ) = latticePt l a + latticePt (l - 2) c := by
    ext i
    have h : (3 : ℝ) ^ (l - 1) = 3 ^ (l - 2) * 3 := by
      rw [← zpow_add_one₀ three_ne_zero]; congr 1; ring
    rw [latticePt_seedIndex, Pi.add_apply]
    congr 1
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, c]
    split_ifs
    · rw [h]; push_cast; ring
    · simp
  have hsub := subset_closure.trans (closure_seed_window_subset b l a hσ)
  have hmem : c ∈ cellFin d (l - 2) l := by
    refine mem_cellFin.2 ((TwoLevel.two_window_grid_centre_mem_iff (z := latticePt l a)).1 ?_)
    change latticePt l a + latticePt (l - 2) c ∈ _
    rw [← hc]
    refine hsub (TwoLevel.chainA_cube_subset _ (by lia : l - b - 4 ≤ l - 2) (Cells.latticePt_mem_cube _ _))
  have h := sum_cellEnergy M S₀ ω (by lia : l - 2 ≤ l) hA
  rw [card_cellFin d (by lia), show (l - (l - 2)).toNat = 2 by lia] at h
  have h1 := Finset.single_le_sum (f := fun y ↦
    cellEnergy M S₀ (cube (latticePt l a + latticePt (l - 2) y) (l - 2)) ω) (fun y hy ↦
      cellEnergy_nonneg M S₀ ((cube_cell_subset _ (by lia) (mem_cellFin.1 hy)).trans hA) ω) hmem
  rw [hc]
  refine h1.trans (h.trans_le (le_of_eq ?_))
  rw [mul_comm d 2, pow_mul]
  norm_num

/-- The seed is balanced if it has a fixed part of the energy density of its cell. -/
private theorem balanced_seed [NeZero d] {M : ABKModel d} {S₀ : ι → Vec d} {ω : ℤ → ShellField d}
    {b : ℕ} {l : ℤ} {a : Fin d → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {c₃ K : ℝ} (hc₃ : 0 < c₃)
    (hK : 9 ^ d / c₃ ≤ K) (hA : cube (latticePt l a) l ⊆ cube 0 0)
    (hYA : 0 < cellEnergy M S₀ (cube (latticePt l a) l) ω)
    (hYR : c₃ * cellEnergy M S₀ (cube (latticePt l a) l) ω ≤
      cellEnergy M S₀ (cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - b - 4)) ω) :
    Balanced M S₀ K b (latticePt (l - b - 4) (seedIndex b a σ)) (l - b - 4) ω := by
  have hR := lt_of_lt_of_le (mul_pos hc₃ hYA) hYR
  refine ⟨hR, ?_⟩
  rw [show l - b - 4 + 2 + b = l - 2 by ring]
  refine (seed_window_energy_le M S₀ ω b l a hσ hA).trans ?_
  calc 9 ^ d * cellEnergy M S₀ (cube (latticePt l a) l) ω
      = 9 ^ d / c₃ * (c₃ * cellEnergy M S₀ (cube (latticePt l a) l) ω) := by field_simp
    _ ≤ 9 ^ d / c₃ * cellEnergy M S₀ (cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - b - 4)) ω :=
      mul_le_mul_of_nonneg_left hYR (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hR.le

open Classical in
/-- The good cell and its chosen seed, if the exceptional leaves carry little energy. -/
private theorem exists_good_ancestor [NeZero d] {γ : ℝ} {M : ABKModel d} {b b' : ℕ} {t t' : ℝ}
    {S : ℤ → Vec d → Set (ℤ → ShellField d)} {Δ k : ℕ} (hΔ : 0 < Δ) (hk : 4 * Δ ≤ k)
    {ω : ℤ → ShellField d} {S₀ : ι → Vec d} (hY : 0 < cellEnergy M S₀ (cube 0 (-2)) ω)
    (hbad : ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter fun y ↦
        ω ∈ leafBad γ M b t b' t' S Δ k (latticePt (-((k : ℤ) + 2)) y),
          cellArray M S₀ ω (-((k : ℤ) + 2)) y ≤
      (cellFin d (-((k : ℤ) + 2)) (-2)).card * cellEnergy M S₀ (cube 0 (-2)) ω / 4) :
    ∃ l : ℤ, -((k : ℤ) + 2) ≤ l ∧ l ≤ -2 ∧ ∃ (a : Fin d → ℤ) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      cube (latticePt l a) l ⊆ cube 0 (-2) ∧ PassesTests γ M b' t' (latticePt l a) l ω ∧
      SeedGood γ M b t S l (latticePt (l - b - 4) (seedIndex b a σ)) ω ∧
      cellEnergy M S₀ (cube 0 (-2)) ω / 16 ≤ cellEnergy M S₀ (cube (latticePt l a) l) ω ∧
      cellEnergy M S₀ (cube (latticePt l a) (l + 2 + b')) ω ≤
        32 * cellEnergy M S₀ (cube (latticePt l a) l) ω := by
  have hT : 0 < k / (4 * Δ) := Nat.div_pos (by omega) (by omega)
  have hT4 : 4 * (k / (4 * Δ) * Δ) ≤ k := by
    have := Nat.div_mul_le_self k (4 * Δ)
    linarith only [this]
  have h0 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  have hlev (i : Fin (k / (4 * Δ))) : level k Δ i ≤ -2 := by have := level_le i.2 hT4; lia
  obtain ⟨i, y, hy, -, ⟨hPA, hSG⟩, hA, hAV⟩ := exists_good_cell
    (Y := fun x l ↦ cellEnergy M S₀ (cube x l) ω)
    (fun x l h ↦ cellEnergy_nonneg M S₀ h ω) (fun x n k hnk hx ↦ sum_cellEnergy M S₀ ω hnk hx)
    (n := -((k : ℤ) + 2)) (k := -2) h0 hY hT (L := fun i ↦ level k Δ i) (fun i ↦ le_level k Δ i) hlev
    (2 + b') (fun i y ↦ AncGood γ M b t b' t' S (level k Δ i) (latticePt (-((k : ℤ) + 2)) y) ω)
    (fun y ↦ ω ∈ leafBad γ M b t b' t' S Δ k (latticePt (-((k : ℤ) + 2)) y)) hbad
    (fun y _ hyB i ↦ by
      by_contra h
      rw [Nat.cast_add, ← add_assoc] at h
      exact hyB (Or.inl ⟨i, i.2, h⟩))
    (fun y _ hyB ↦ not_le.1 fun h ↦ hyB (Or.inr h))
  refine ⟨level k Δ i, le_level k Δ i, hlev i, cellOf (level k Δ i) (latticePt (-((k : ℤ) + 2)) y),
    seedSign (level k Δ i) (cellOf (level k Δ i) (latticePt (-((k : ℤ) + 2)) y))
      (latticePt (-((k : ℤ) + 2)) y), by unfold seedSign; split_ifs <;> simp,
    cube_subset_of_mem_cellFin (hlev i) (ancestor_mem (le_level k Δ i) (hlev i) hy).1, hPA, hSG, hA, ?_⟩
  rwa [Nat.cast_add, ← add_assoc] at hAV

open Classical in
/-- **Finite trees.** -/
theorem exists_finite_trees (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c₁ K A₀ : ℝ, 0 < c₁ ∧ 1 ≤ K ∧ ∀ θ L β B x₀ : ℝ, 0 < θ → 0 < L → 0 < β → 0 < B → A₀ ≤ θ * L →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    (let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ → ENNReal.ofReal (100 * 3 ^ d * β) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) →
    ∃ (b k₀ : ℕ) (c C₀ η₃ γ₀ : ℝ), 0 < c ∧ 0 < C₀ ∧ 0 < η₃ ∧ 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ J N k : ℕ, k₀ ≤ k → |γ * N * Real.log 3 - L| ≤ η₃ →
      (∀ r : ℤ, -((k : ℤ) + 2) - b - 4 ≤ r → r ≤ -2 →
        molecularRatio M.nu γ cstar (r - J * N + 2) ≤ η₃) →
    ∃ Bad : (Fin d → ℤ) → Set (ℤ → ShellField d),
      ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2), M.P.toMeasure (Bad y) ≤
        ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((d - c) * ((k : ℝ) + 2))) ∧
      ∀ (ω : ℤ → ShellField d) (S₀ : ι → Vec d), 0 < slopeSq S₀ → 0 < cellEnergy M S₀ (cube 0 (-2)) ω →
        ∑ y ∈ (cellFin d (-((k : ℤ) + 2)) (-2)).filter fun y ↦ ω ∈ Bad y,
          cellArray M S₀ ω (-((k : ℤ) + 2)) y ≤
            (cellFin d (-((k : ℤ) + 2)) (-2)).card * cellEnergy M S₀ (cube 0 (-2)) ω / 4 →
        ∃ r ∈ Finset.Icc (-((k : ℤ) + 2) - b - 4) (-2 - b - 4), ∃ zR : Fin d → ℤ,
          closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧
          c₁ * cellEnergy M S₀ (cube 0 (-2)) ω ≤ cellArray M S₀ ω r zR ∧
          ∀ e : ℝ, |e - x₀| ≤ θ → |e| * |γ * N * Real.log 3 - L| ≤ θ * L / 2 →
            ∃ Tr, IsCellTree (cellArray M S₀ ω) N ⌊β * 3 ^ (d * N)⌋₊ b K (Real.exp (8 * θ * L)) (γ * e)
              r zR J Tr := by
  obtain ⟨C, Cexc, hC, hCexc, H₁⟩ := exists_block_trees ι d hd cstar hc
  obtain ⟨c₃, Cexc', hc₃, hCexc', H₂⟩ := exists_seed_cellEnergy d hd cstar hc
    (by norm_num : (1 : ℝ) ≤ 32)
  set K : ℝ := max (16 * 3 ^ d) (9 ^ d / c₃) with hK
  have hK16 : 16 * 3 ^ d ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by
    have := one_le_pow₀ (n := d) (by norm_num : (1 : ℝ) ≤ 3)
    linarith only [hK16, this]
  refine ⟨c₃ / 16, K, Real.log (4 * C * K / cP d), by positivity, hK1,
    fun θ L β B x₀ hθ hL hβ hB hA₀ Ω₀ _ P₀ _ G₀ hG₀ hband ↦ ?_⟩
  obtain ⟨b, t₁, hb2, ht₁, H₁⟩ := H₁ K θ L β B x₀ hK16 hθ hL hβ hB hA₀ Ω₀ P₀ G₀ hG₀ hband
  -- `b`, `t`
  set t : ℝ := min t₁ (1 / (Cexc * (b + 1))) with ht
  have ht0 : 0 < t := lt_min ht₁.1 (by positivity)
  have htt : t ∈ Set.Ioc 0 t₁ := ⟨ht0, min_le_left _ _⟩
  have hsmall {C' t' : ℝ} {b' : ℕ} (hC' : 0 < C') (ht' : 0 < t') (h : t' ≤ 1 / (C' * (b' + 1))) :
      C' * b' * t' ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h
    have : 0 ≤ C' * t' := by positivity
    linarith only [h, this]
  obtain ⟨b', t₁', ht₁', H₂⟩ := H₂ b
  set t' : ℝ := min t₁' (1 / (Cexc' * (b' + 1))) with ht'
  have ht'0 : 0 < t' := lt_min ht₁'.1 (by positivity)
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ b' t' le_rfl ⟨ht'0, min_le_left _ _⟩ (hsmall hCexc' ht'0 (min_le_right _ _))
  -- `Δ`
  obtain ⟨Δ, hΔ, hbΔ⟩ : ∃ Δ : ℕ, 1 + 9 * √d ≤ 5 / 18 * 3 ^ Δ ∧ b' + 1 ≤ Δ := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt (r := (3 : ℝ)) (by norm_num)).eventually_ge_atTop
      ((1 + 9 * √d) * (18 / 5))
    obtain ⟨Δ, h2, h3⟩ := (h1.and (Filter.eventually_ge_atTop (b' + 1))).exists
    exact ⟨Δ, by linarith only [h2], h3⟩
  have hΔ0 : 0 < Δ := by omega
  obtain ⟨γ₃, C₀, hγ₃, hC₀, H₃⟩ := exists_sum_measure_leafBad_le d hd cstar hc.1 b ht0 b' ht'0 hΔ hbΔ
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_passesTests_of_seedGood d hd cstar hc.1 ⟨ht0, htt.2.trans ht₁.2⟩
  -- `u₀`
  obtain ⟨γ₁, η₃, hγ₁, hη₃, H₁⟩ := H₁ b t le_rfl htt (hsmall hCexc ht0 (min_le_right _ _))
    (min (β / 4) (Real.exp (-12) / 3)) (by positivity)
    (by linarith only [min_le_left (β / 4) (Real.exp (-12) / 3)])
  refine ⟨b, 4 * Δ + 2 * (b' + 3), 1 / (8 * Δ), C₀, η₃, min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, hC₀, hη₃,
    by positivity, fun γ M hM hR hγ J N k hk hN hmol ↦ ?_⟩
  obtain ⟨Ev, H₁⟩ := H₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have H₁ (r : ℤ) (x : Vec d) (hr0 : -((k : ℤ) + 2) - b - 4 ≤ r) (hr : r ≤ -2) (hx : cube x r ⊆ cube 0 0) :=
    H₁ J (fun _ ↦ N) (fun _ _ ↦ hN) r x hr hx (by
      have h := hmol r hr0 hr
      simpa [treeScale] using h)
  let S (r : ℤ) (x : Vec d) : Set (ℤ → ShellField d) := survival Ev β J (fun _ ↦ N) r x
  have hS (r : ℤ) (x : Vec d) (hr0 : -((k : ℤ) + 2) - b - 4 ≤ r) (hr : r ≤ -2) (hx : cube x r ⊆ cube 0 0) :
      (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U → MeasurableSet[sigmaLE M (r + 2) U] (S r x)) ∧
        M.P.toMeasure (S r x)ᶜ ≤ ENNReal.ofReal (Real.exp (-12) / 3) :=
    ⟨(H₁ r x hr0 hr hx).1, (H₁ r x hr0 hr hx).2.1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩
  refine ⟨fun y ↦ leafBad γ M b t b' t' S Δ k (latticePt (-((k : ℤ) + 2)) y), ?_, ?_⟩
  · exact H₃ γ M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) S k hk hS
  intro ω S₀ hS₀ hY hbad
  have h0 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  obtain ⟨l, hl0, hl2, a, σ, hσ1, hAstar, hPA, hSG, hA, hAV⟩ :=
    exists_good_ancestor hΔ0 (by omega) hY hbad
  have hwin : closure (cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - 2)) ⊆ cube (latticePt l a) l :=
    closure_seed_window_subset b l a hσ1
  have hRwin : cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - b - 4) ⊆
      cube (latticePt (l - b - 4) (seedIndex b a σ)) (l - 2) := TwoLevel.chainA_cube_subset _ (by lia)
  have hRA := hRwin.trans (subset_closure.trans hwin)
  obtain ⟨hPR, heR⟩ := H₄ γ M hM (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) b b' t' S _ _ l ω
    hPA (subset_closure.trans hwin) hSG
  have hYR := H₂ γ M hM (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) ι S₀ _ l ω hPA hAV _ hRA heR
  have hBal := balanced_seed hσ1 hc₃ (le_max_right _ _ : 9 ^ d / c₃ ≤ K) (hAstar.trans h0)
    (lt_of_lt_of_le (div_pos hY (by norm_num)) hA) hYR
  refine ⟨l - b - 4, Finset.mem_Icc.2 ⟨by lia, by lia⟩, seedIndex b a σ,
    ((closure_mono hRwin).trans hwin).trans hAstar, ?_, fun e he hNe ↦ ?_⟩
  · refine le_trans ?_ hYR
    have := mul_le_mul_of_nonneg_left hA hc₃.le
    linarith only [this]
  · obtain ⟨T, hT0, hT⟩ := (H₁ (l - b - 4) (latticePt (l - b - 4) (seedIndex b a σ)) (by lia) (by lia)
      (hRA.trans (hAstar.trans h0))).2.2 ω hSG.1 S₀ e _ hS₀ he (fun _ _ ↦ hNe) (Or.inl ⟨hPR, hBal, rfl⟩)
    exact isCellTree_of_blockTree (by positivity) hPR hBal hT0 hT

end ScalarMultifractal.Thin.Trees
