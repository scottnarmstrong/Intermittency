module

public import ScalarMultifractal.Thin.Block.Main
public import ScalarMultifractal.Thin.Block.Survival
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Variance.Main.Child
import ScalarMultifractal.Thin.Block.Geometry

/-! # Trees of finite height (Lemma 9.8)

Source: `sections/09-thin.tex:93-98`. On `𝖲_j(I)` there are sets `𝒯_g` of cells of scale
`r - M_1 - … - M_g` of `I`, `g ≤ j`, such that each member of `𝒯_{g-1}` contains exactly `⌊βn_g⌋`
members of `𝒯_g`, and `log (y_P/y_ref)` follows the line `e ∑ H_i` within `8θL`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The scale `r - M_1 - … - M_g` of the generation `g`. -/
@[expose] def treeScale (r : ℤ) (Ms : ℕ → ℕ) (g : ℕ) : ℤ := r - ∑ i ∈ Finset.range g, (Ms i : ℤ)

theorem treeScale_zero (r : ℤ) (Ms : ℕ → ℕ) : treeScale r Ms 0 = r := by simp [treeScale]

theorem treeScale_succ (r : ℤ) (Ms : ℕ → ℕ) (g : ℕ) :
    treeScale r Ms (g + 1) = treeScale r Ms g - Ms g := by
  rw [treeScale, treeScale, Finset.sum_range_succ, sub_sub]

theorem treeScale_anti (r : ℤ) (Ms : ℕ → ℕ) {g h : ℕ} (hgh : g ≤ h) :
    treeScale r Ms h ≤ treeScale r Ms g :=
  sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hgh)
    fun _ _ _ ↦ Int.natCast_nonneg _) r

/-- The choice of the sign: the increment brings the deviation back. -/
private theorem abs_add_increment_le {Z v σ e x₀ θ L H : ℝ} (hL : 0 < L)
    (hZ : |Z| ≤ 8 * θ * L) (hv : |v - σ * L| ≤ 2 * θ * L) (he : |e - x₀| ≤ θ)
    (hH : |e| * |H - L| ≤ θ * L / 2)
    (hσ : (0 ≤ Z ∧ σ = x₀ - 4 * θ) ∨ (Z ≤ 0 ∧ σ = x₀ + 4 * θ)) : |Z + (v - e * H)| ≤ 8 * θ * L := by
  rw [← abs_mul] at hH
  obtain ⟨h₁, h₂⟩ := abs_le.1 hZ
  obtain ⟨h₃, h₄⟩ := abs_le.1 hv
  obtain ⟨h₅, h₆⟩ := abs_le.1 hH
  obtain ⟨h₇, h₈⟩ := abs_le.1 he
  have h₇' := mul_le_mul_of_nonneg_right h₇ hL.le
  have h₈' := mul_le_mul_of_nonneg_right h₈ hL.le
  rw [abs_le]
  rcases hσ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> constructor <;>
    linarith only [h, h₁, h₂, h₃, h₄, h₅, h₆, h₇', h₈']

/-- The choice of the children of one cell. -/
private theorem exists_children {α : Type*} (S : Finset α) {G T : α → Prop} [DecidablePred T]
    {v : α → ℝ} {Z e x₀ θ L H β : ℝ} (hβ : 0 ≤ β) (hL : 0 < L)
    (hcells : ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ → ∃ A ⊆ S, 8 * β * S.card ≤ (A.card : ℝ) ∧
      ∀ y ∈ A, G y ∧ |v y - σ * L| ≤ 2 * θ * L)
    (hT : ((S.filter fun y ↦ ¬T y).card : ℝ) ≤ β * S.card) (hZ : |Z| ≤ 8 * θ * L)
    (he : |e - x₀| ≤ θ) (hH : |e| * |H - L| ≤ θ * L / 2) :
    ∃ C ⊆ S, C.card = ⌊β * S.card⌋₊ ∧ ∀ y ∈ C, T y ∧ G y ∧ |Z + (v y - e * H)| ≤ 8 * θ * L := by
  classical
  have hσ : ∃ σ, (0 ≤ Z ∧ σ = x₀ - 4 * θ) ∨ (Z ≤ 0 ∧ σ = x₀ + 4 * θ) := by
    rcases le_total 0 Z with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨A, hA, hAc, hAy⟩ := hcells σ (hσ.imp And.right And.right)
  have hS : 0 ≤ β * S.card := by positivity
  have hcard : ⌊β * S.card⌋₊ ≤ (A \ S.filter fun y ↦ ¬T y).card := by
    have h₁ := Finset.le_card_sdiff (S.filter fun y ↦ ¬T y) A
    have h₂ : (A.card : ℝ) ≤
        (A \ S.filter fun y ↦ ¬T y).card + (S.filter fun y ↦ ¬T y).card := by
      exact_mod_cast (by omega)
    have h₃ := Nat.floor_le hS
    have h₄ : ((⌊β * S.card⌋₊ : ℕ) : ℝ) ≤ (A \ S.filter fun y ↦ ¬T y).card := by
      linarith only [h₂, h₃, hT, hAc, hS]
    exact_mod_cast h₄
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨C, fun y hy ↦ hA (Finset.mem_sdiff.1 (hC hy)).1, hCc, fun y hy ↦ ?_⟩
  obtain ⟨hyA, hyT⟩ := Finset.mem_sdiff.1 (hC hy)
  obtain ⟨hG, hv⟩ := hAy y hyA
  exact ⟨not_not.1 fun h ↦ hyT (Finset.mem_filter.2 ⟨hA hyA, h⟩), hG,
    abs_add_increment_le hL hZ hv he hH hσ⟩

open Classical in
/-- The members of the next generation in a cell are its chosen children. -/
private theorem filter_children_eq {s' s r : ℤ} (hs : s' ≤ s) (hr : s ≤ r) (x : Vec d)
    {T : Finset (Fin d → ℤ)} (hT : ∀ p ∈ T, p ∈ cellIndex d s r) {C : (Fin d → ℤ) → Finset (Fin d → ℤ)}
    (hC : ∀ p ∈ T, C p ⊆ cellFin d s' s) {p : Fin d → ℤ} (hp : p ∈ T) :
    ((T.biUnion fun p ↦ (C p).image (crvar2Fine s' s p)).filter fun y ↦
      cube (x + latticePt s' y) s' ⊆ cube (x + latticePt s p) s) = (C p).image (crvar2Fine s' s p) := by
  have hsub {p a : Fin d → ℤ} (hp : p ∈ T) (ha : a ∈ C p) :
      cube (x + latticePt s' (crvar2Fine s' s p a)) s' ⊆ cube (x + latticePt s p) s := by
    rw [crvar2_latticePt_fine _ _ _ _ hs, ← add_assoc]
    exact cube_cell_subset _ hs (mem_cellFin.1 (hC p hp ha))
  ext y
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p', hp', hy⟩, hyp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    rcases eq_or_ne p' p with rfl | hne
    · exact hy
    have hdisj := (cube_cellPartition hr x).1 (hT p' hp') (hT p hp) hne
    have hmem : x + latticePt s' (crvar2Fine s' s p' a) ∈
        cube (x + latticePt s' (crvar2Fine s' s p' a)) s' := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
    exact absurd (hyp hmem) (Set.disjoint_left.1 hdisj (hsub hp' ha hmem))
  · intro hy
    refine ⟨⟨p, hp, hy⟩, ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact hsub hp ha

open Classical in
/-- **Trees of finite height (Lemma 9.8).** Let the events `Ev` of the blocks have the properties (a)
and (b) of Lemma 9.6 for the exponents `x₀ ± 4θ` at the point `ω`, let `|e - x₀| ≤ θ` and
`|e| |H_i - L| ≤ θL/2`, `H_i = γ M_i log 3`. If `ω ∈ 𝖲_j(I)` and `I` passes the tests and is balanced, or
`I = □_{-2}`, then there are sets `𝒯 g`, `g ≤ j`, of cells of scale `r - M_1 - … - M_g` of `I = x + □_r`
with `𝒯 0 = {I}`, such that each member of `𝒯 g` contains exactly `⌊βn_{g+1}⌋` members of `𝒯 (g+1)`, and
the members of `𝒯 g`, `g ≥ 1`, pass the tests, are balanced and satisfy `|log(y_P/y_ref) - e ∑ H_i| ≤ 8θL`. -/
theorem exists_tree_of_mem_survival {M : ABKModel d} {γ cstar : ℝ} {b : ℕ}
    {t K β θ L η ρ x₀ e yref : ℝ} {S₀ : ι → Vec d} {Ev : ℕ → ℤ → Vec d → Set (ℤ → ShellField d)}
    {ω : ℤ → ShellField d} (hβ : 0 ≤ β) (hθ : 0 < θ) (hL : 0 < L) (hγ : 0 < γ) (hc : 0 < cstar)
    (hEv : ∀ (M' : ℕ) (r : ℤ) (x : Vec d), |γ * M' * Real.log 3 - L| ≤ η → r ≤ -2 →
      cube x r ⊆ cube 0 0 → molecularRatio M.nu γ cstar (r - M' + 2) ≤ ρ → ω ∈ Ev M' r x →
      ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        (PassesTests γ M b t x r ω → Balanced M S₀ K b x r ω →
          ∃ A ⊆ cellFin d (r - M') r, 8 * β * (cellFin d (r - M') r).card ≤ (A.card : ℝ) ∧
            ∀ y ∈ A, PassesTests γ M b t (x + latticePt (r - M') y) (r - M') ω ∧
              Balanced M S₀ K b (x + latticePt (r - M') y) (r - M') ω ∧
              |Real.log (cellEnergy M S₀ (cube (x + latticePt (r - M') y) (r - M')) ω /
                cellEnergy M S₀ (cube x r) ω) - σ * L| ≤ 2 * θ * L) ∧
        (r = -2 → x = 0 →
          ∃ A ⊆ cellFin d (r - M') r, 8 * β * (cellFin d (r - M') r).card ≤ (A.card : ℝ) ∧
            ∀ y ∈ A, PassesTests γ M b t (x + latticePt (r - M') y) (r - M') ω ∧
              Balanced M S₀ K b (x + latticePt (r - M') y) (r - M') ω ∧
              |Real.log (cellEnergy M S₀ (cube (x + latticePt (r - M') y) (r - M')) ω /
                slopeSq S₀) - σ * L| ≤ 2 * θ * L))
    (he : |e - x₀| ≤ θ) (j : ℕ) (Ms : ℕ → ℕ) (hMs : ∀ i < j, |γ * Ms i * Real.log 3 - L| ≤ η)
    (hH : ∀ i < j, |e| * |γ * Ms i * Real.log 3 - L| ≤ θ * L / 2) {r : ℤ} {x : Vec d} (hr : r ≤ -2)
    (hx : cube x r ⊆ cube 0 0) (hρ : molecularRatio M.nu γ cstar (treeScale r Ms j + 2) ≤ ρ)
    (hω : ω ∈ survival Ev β j Ms r x)
    (hroot : (PassesTests γ M b t x r ω ∧ Balanced M S₀ K b x r ω ∧
        yref = cellEnergy M S₀ (cube x r) ω) ∨
      (r = -2 ∧ x = 0 ∧ 0 < slopeSq S₀ ∧ yref = slopeSq S₀)) :
    ∃ 𝒯 : ℕ → Finset (Fin d → ℤ), 𝒯 0 = {0} ∧ ∀ g < j,
      𝒯 (g + 1) ⊆ cellFin d (treeScale r Ms (g + 1)) r ∧
      (∀ p ∈ 𝒯 g, ((𝒯 (g + 1)).filter fun q ↦
        cube (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ⊆
          cube (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g)).card =
            ⌊β * 3 ^ (d * Ms g)⌋₊) ∧
      (∀ q ∈ 𝒯 (g + 1), ∃ p ∈ 𝒯 g,
        cube (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ⊆
          cube (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g)) ∧
      ∀ q ∈ 𝒯 (g + 1),
        PassesTests γ M b t (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ω ∧
        Balanced M S₀ K b (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ω ∧
        |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms (g + 1)) q)
            (treeScale r Ms (g + 1))) ω / yref) -
          e * ∑ i ∈ Finset.range (g + 1), γ * Ms i * Real.log 3| ≤ 8 * θ * L := by
  have hθL : 0 < θ * L := mul_pos hθ hL
  have hyref : 0 < yref := by
    rcases hroot with ⟨-, h, rfl⟩ | ⟨-, -, h, rfl⟩
    exacts [h.1, h]
  have hzero (k : ℤ) : latticePt k (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  -- the children of one member of the generation `g`
  have hstep (g : ℕ) (hg : g < j) (p : Fin d → ℤ) (hp : p ∈ cellIndex d (treeScale r Ms g) r)
      (hS : ω ∈ survival Ev β (j - g) (fun i ↦ Ms (i + g)) (treeScale r Ms g)
        (x + latticePt (treeScale r Ms g) p))
      (hnode : (g = 0 ∧ p = 0) ∨
        (PassesTests γ M b t (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
        Balanced M S₀ K b (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
        |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms g) p)
            (treeScale r Ms g)) ω / yref) -
          e * ∑ i ∈ Finset.range g, γ * Ms i * Real.log 3| ≤ 8 * θ * L)) :
      ∃ C ⊆ cellFin d (treeScale r Ms (g + 1)) (treeScale r Ms g), C.card = ⌊β * 3 ^ (d * Ms g)⌋₊ ∧
        ∀ a ∈ C, ∀ z, z = x + latticePt (treeScale r Ms (g + 1))
            (crvar2Fine (treeScale r Ms (g + 1)) (treeScale r Ms g) p a) →
          ω ∈ survival Ev β (j - (g + 1)) (fun i ↦ Ms (i + (g + 1))) (treeScale r Ms (g + 1)) z ∧
          PassesTests γ M b t z (treeScale r Ms (g + 1)) ω ∧
          Balanced M S₀ K b z (treeScale r Ms (g + 1)) ω ∧
          |Real.log (cellEnergy M S₀ (cube z (treeScale r Ms (g + 1))) ω / yref) -
            e * ∑ i ∈ Finset.range (g + 1), γ * Ms i * Real.log 3| ≤ 8 * θ * L := by
    have hsr : treeScale r Ms g ≤ r := by
      simpa only [treeScale_zero] using treeScale_anti r Ms (Nat.zero_le g)
    have hs' : treeScale r Ms (g + 1) ≤ treeScale r Ms g := treeScale_anti r Ms (Nat.le_succ g)
    have hI := (cube_cell_subset x hsr hp).trans hx
    have hρ' : molecularRatio M.nu γ cstar (treeScale r Ms g - Ms g + 2) ≤ ρ := by
      rw [← treeScale_succ]
      exact (Corollaries.LLN.molecularRatio_anti hγ hc
        (by have := treeScale_anti r Ms (show g + 1 ≤ j from hg); omega)).trans hρ
    rw [show j - g = j - (g + 1) + 1 by omega] at hS
    simp only [survival, zero_add, ← treeScale_succ] at hS
    obtain ⟨hB, hcount⟩ := hS
    have hshift : (fun i ↦ Ms (i + 1 + g)) = fun i ↦ Ms (i + (g + 1)) :=
      funext fun i ↦ congrArg Ms (by omega)
    rw [hshift] at hcount
    have hprop := hEv (Ms g) (treeScale r Ms g) _ (hMs g hg) (hsr.trans hr) hI hρ' hB
    rw [← treeScale_succ] at hprop
    have hcard : ((cellFin d (treeScale r Ms (g + 1)) (treeScale r Ms g)).card : ℝ) =
        3 ^ (d * Ms g) := by
      rw [card_cellFin d hs', treeScale_succ, sub_sub_cancel, Int.toNat_natCast]; push_cast; rfl
    have hz (a : Fin d → ℤ) : x + latticePt (treeScale r Ms (g + 1))
        (crvar2Fine (treeScale r Ms (g + 1)) (treeScale r Ms g) p a) =
        x + latticePt (treeScale r Ms g) p + latticePt (treeScale r Ms (g + 1)) a := by
      rw [crvar2_latticePt_fine _ _ _ _ hs', ← add_assoc]
    rw [← hcard, Finset.sum_range_succ, mul_add]
    -- the case (b) of Lemma 9.6 or the case (a)
    by_cases hb : g = 0 ∧ r = -2 ∧ x = 0 ∧ 0 < slopeSq S₀ ∧ yref = slopeSq S₀
    · obtain ⟨rfl, hr2, hx0, -, hy⟩ := hb
      have hp0 : p = 0 := by
        rcases hnode with h | -
        · exact h.2
        · have h := mem_cellFin.2 hp
          have h0 : (0 : Fin d → ℤ) ∈ cellFin d (treeScale r Ms 0) r := mem_cellFin.2 (crvar2_zero_mem _ _)
          have h1 : (cellFin d (treeScale r Ms 0) r).card = 1 := by
            rw [card_cellFin d hsr, treeScale_zero, sub_self, Int.toNat_zero, mul_zero, pow_zero]
          exact Finset.card_le_one.1 h1.le p h 0 h0
      obtain ⟨C, hC, hCc, hCy⟩ := exists_children
        (cellFin d (treeScale r Ms (0 + 1)) (treeScale r Ms 0))
        (G := fun y ↦ PassesTests γ M b t (x + latticePt (treeScale r Ms 0) p +
            latticePt (treeScale r Ms (0 + 1)) y) (treeScale r Ms (0 + 1)) ω ∧
          Balanced M S₀ K b (x + latticePt (treeScale r Ms 0) p +
            latticePt (treeScale r Ms (0 + 1)) y) (treeScale r Ms (0 + 1)) ω)
        (Z := 0) (e := e)
        (H := γ * Ms 0 * Real.log 3) hβ hL
        (fun σ hσ ↦ (by
          obtain ⟨A, hA, hAc, hAy⟩ := (hprop σ hσ).2 (by rw [treeScale_zero, hr2])
            (by rw [hp0, hzero, hx0, add_zero])
          exact ⟨A, hA, hAc, fun y hy ↦ ⟨⟨(hAy y hy).1, (hAy y hy).2.1⟩, (hAy y hy).2.2⟩⟩))
        hcount (by rw [abs_zero]; positivity) he (hH 0 hg)
      refine ⟨C, hC, hCc, fun a ha z hza ↦ ?_⟩
      rw [hz] at hza
      subst hza
      obtain ⟨h₁, h₂, h₃⟩ := hCy a ha
      refine ⟨h₁, h₂.1, h₂.2, ?_⟩
      refine (congrArg abs ?_).trans_le h₃
      rw [Finset.range_zero, Finset.sum_empty, mul_zero, hy]
      ring
    · have hnode' : PassesTests γ M b t (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
          Balanced M S₀ K b (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
          |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms g) p)
            (treeScale r Ms g)) ω / yref) -
            e * ∑ i ∈ Finset.range g, γ * Ms i * Real.log 3| ≤ 8 * θ * L := by
        rcases hnode with ⟨rfl, rfl⟩ | h
        · rcases hroot with ⟨h₁, h₂, h₃⟩ | h
          · rw [treeScale_zero, hzero, add_zero]
            refine ⟨h₁, h₂, ?_⟩
            rw [h₃, div_self h₂.1.ne', Real.log_one, Finset.range_zero, Finset.sum_empty, mul_zero,
              sub_zero, abs_zero]
            positivity
          · exact absurd ⟨rfl, h⟩ hb
        · exact h
      obtain ⟨hn₁, hn₂, hn₃⟩ := hnode'
      obtain ⟨C, hC, hCc, hCy⟩ := exists_children
        (cellFin d (treeScale r Ms (g + 1)) (treeScale r Ms g))
        (G := fun y ↦ PassesTests γ M b t (x + latticePt (treeScale r Ms g) p +
            latticePt (treeScale r Ms (g + 1)) y) (treeScale r Ms (g + 1)) ω ∧
          Balanced M S₀ K b (x + latticePt (treeScale r Ms g) p +
            latticePt (treeScale r Ms (g + 1)) y) (treeScale r Ms (g + 1)) ω) (e := e)
        (H := γ * Ms g * Real.log 3) hβ hL
        (fun σ hσ ↦ (by
          obtain ⟨A, hA, hAc, hAy⟩ := (hprop σ hσ).1 hn₁ hn₂
          exact ⟨A, hA, hAc, fun y hy ↦ ⟨⟨(hAy y hy).1, (hAy y hy).2.1⟩, (hAy y hy).2.2⟩⟩))
        hcount hn₃ he (hH g hg)
      refine ⟨C, hC, hCc, fun a ha z hza ↦ ?_⟩
      rw [hz] at hza
      subst hza
      obtain ⟨h₁, h₂, h₃⟩ := hCy a ha
      refine ⟨h₁, h₂.1, h₂.2, ?_⟩
      have hq := h₂.2.1
      have hP := hn₂.1
      rw [Real.log_div hq.ne' hP.ne', Real.log_div hP.ne' hyref.ne'] at h₃
      rw [Real.log_div hq.ne' hyref.ne']
      refine (congrArg abs ?_).trans_le h₃
      ring
  -- the generations up to `g`
  have key (g : ℕ) (hg : g ≤ j) : ∃ 𝒯 : ℕ → Finset (Fin d → ℤ), 𝒯 0 = {0} ∧
      (∀ g' < g, 𝒯 (g' + 1) ⊆ cellFin d (treeScale r Ms (g' + 1)) r ∧
        (∀ p ∈ 𝒯 g', ((𝒯 (g' + 1)).filter fun q ↦
          cube (x + latticePt (treeScale r Ms (g' + 1)) q) (treeScale r Ms (g' + 1)) ⊆
            cube (x + latticePt (treeScale r Ms g') p) (treeScale r Ms g')).card =
              ⌊β * 3 ^ (d * Ms g')⌋₊) ∧
        (∀ q ∈ 𝒯 (g' + 1), ∃ p ∈ 𝒯 g',
          cube (x + latticePt (treeScale r Ms (g' + 1)) q) (treeScale r Ms (g' + 1)) ⊆
            cube (x + latticePt (treeScale r Ms g') p) (treeScale r Ms g')) ∧
        ∀ q ∈ 𝒯 (g' + 1),
          PassesTests γ M b t (x + latticePt (treeScale r Ms (g' + 1)) q)
            (treeScale r Ms (g' + 1)) ω ∧
          Balanced M S₀ K b (x + latticePt (treeScale r Ms (g' + 1)) q) (treeScale r Ms (g' + 1)) ω ∧
          |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms (g' + 1)) q)
              (treeScale r Ms (g' + 1))) ω / yref) -
            e * ∑ i ∈ Finset.range (g' + 1), γ * Ms i * Real.log 3| ≤ 8 * θ * L) ∧
      ∀ p ∈ 𝒯 g, p ∈ cellIndex d (treeScale r Ms g) r ∧
        ω ∈ survival Ev β (j - g) (fun i ↦ Ms (i + g)) (treeScale r Ms g)
          (x + latticePt (treeScale r Ms g) p) ∧
        ((g = 0 ∧ p = 0) ∨
          (PassesTests γ M b t (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
          Balanced M S₀ K b (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g) ω ∧
          |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms g) p)
              (treeScale r Ms g)) ω / yref) -
            e * ∑ i ∈ Finset.range g, γ * Ms i * Real.log 3| ≤ 8 * θ * L)) := by
    induction g with
    | zero =>
      refine ⟨fun _ ↦ {0}, rfl, fun g' hg' ↦ absurd hg' (Nat.not_lt_zero _), fun p hp ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.1 hp
      refine ⟨crvar2_zero_mem _ _, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [treeScale_zero, hzero, add_zero]
      exact hω
    | succ g ih =>
      obtain ⟨𝒯, h0, hprev, hlast⟩ := ih (by omega)
      have hch (p : Fin d → ℤ) (hp : p ∈ 𝒯 g) :=
        hstep g (by omega) p (hlast p hp).1 (hlast p hp).2.1 (hlast p hp).2.2
      choose! C hC hCc hCy using hch
      have hsr : treeScale r Ms g ≤ r := by
        simpa only [treeScale_zero] using treeScale_anti r Ms (Nat.zero_le g)
      have hs' : treeScale r Ms (g + 1) ≤ treeScale r Ms g := treeScale_anti r Ms (Nat.le_succ g)
      let T := (𝒯 g).biUnion fun p ↦
        (C p).image (crvar2Fine (treeScale r Ms (g + 1)) (treeScale r Ms g) p)
      have hTmem {q : Fin d → ℤ} (hq : q ∈ T) : ∃ p ∈ 𝒯 g, ∃ a ∈ C p,
          crvar2Fine (treeScale r Ms (g + 1)) (treeScale r Ms g) p a = q := by
        obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 hq
        obtain ⟨a, ha, h⟩ := Finset.mem_image.1 h
        exact ⟨p, hp, a, ha, h⟩
      have hTcell {q : Fin d → ℤ} (hq : q ∈ T) : q ∈ cellIndex d (treeScale r Ms (g + 1)) r := by
        obtain ⟨p, hp, a, ha, rfl⟩ := hTmem hq
        exact fine_mem hs' hsr (hlast p hp).1 (mem_cellFin.1 (hC p hp ha))
      have hold {i : ℕ} (hi : i ≤ g) : Function.update 𝒯 (g + 1) T i = 𝒯 i :=
        Function.update_of_ne (by omega) _ _
      have hnew : Function.update 𝒯 (g + 1) T (g + 1) = T := Function.update_self _ _ _
      refine ⟨Function.update 𝒯 (g + 1) T, by rw [hold (Nat.zero_le g), h0], fun g' hg' ↦ ?_,
        fun p hp ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hg' with h | rfl
        · rw [hold (by omega : g' + 1 ≤ g), hold h.le]
          exact hprev g' h
        · rw [hold le_rfl, hnew]
          refine ⟨fun q hq ↦ mem_cellFin.2 (hTcell hq), fun p hp ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
          · rw [filter_children_eq hs' hsr x (fun p hp ↦ (hlast p hp).1) hC hp,
              Finset.card_image_of_injOn, hCc p hp]
            intro a ha a' ha' h
            exact (fine_inj hs' hsr (hlast p hp).1 (mem_cellFin.1 (hC p hp ha)) (hlast p hp).1
              (mem_cellFin.1 (hC p hp ha')) h).2
          · obtain ⟨p, hp, a, ha, rfl⟩ := hTmem hq
            refine ⟨p, hp, ?_⟩
            rw [crvar2_latticePt_fine _ _ _ _ hs', ← add_assoc]
            exact cube_cell_subset _ hs' (mem_cellFin.1 (hC p hp ha))
          · obtain ⟨p, hp, a, ha, rfl⟩ := hTmem hq
            exact (hCy p hp a ha _ rfl).2
      · rw [hnew] at hp
        refine ⟨hTcell hp, ?_⟩
        obtain ⟨p', hp', a, ha, rfl⟩ := hTmem hp
        exact ⟨(hCy p' hp' a ha _ rfl).1, Or.inr (hCy p' hp' a ha _ rfl).2⟩
  obtain ⟨𝒯, h0, h, -⟩ := key j le_rfl
  exact ⟨𝒯, h0, h⟩

end ScalarMultifractal.Thin.Block
