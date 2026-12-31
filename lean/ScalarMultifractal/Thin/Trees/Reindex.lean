module

public import ScalarMultifractal.Thin.Block.Main
public import ScalarMultifractal.Thin.Block.Tree
public import ScalarMultifractal.Thin.Trees.Infinite
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Trees.Select

/-! # The trees of Lemma 9.8 in the lattice of all cells (Lemma 9.9, Step 0)

Source: `sections/09-thin.tex:104`. A tree of height `J` of Lemma 9.8 with blocks of one length `N`,
rooted at a balanced lattice cell `R`, is a tree in the array of the energy densities of all the lattice
cells: its nodes, given relative to the centre of `R`, are renumbered by the indices of the lattice. -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The energy densities of the lattice cells. -/
@[expose] noncomputable def cellArray (M : ABKModel d) (S₀ : ι → Vec d) (ω : ℤ → ShellField d) (n : ℤ)
    (y : Fin d → ℤ) : ℝ :=
  cellEnergy M S₀ (cube (latticePt n y) n) ω

/-- The balance of a cell in terms of the cells of its enlargement. -/
private theorem sum_enlargement_le [NeZero d] {M : ABKModel d} {S₀ : ι → Vec d} {ω : ℤ → ShellField d}
    {K : ℝ} {b : ℕ} {n : ℤ} {y : Fin d → ℤ} (hV : cube (latticePt n y) (n + 2 + b) ⊆ cube 0 0)
    (hB : Balanced M S₀ K b (latticePt n y) n ω) :
    ∑ c ∈ cellFin d n (n + b + 2), cellArray M S₀ ω n (y + c) ≤
      3 ^ (d * (b + 2)) * K * cellArray M S₀ ω n y := by
  have h := sum_cellEnergy M S₀ ω (by lia : n ≤ n + 2 + b) hV
  rw [show n + b + 2 = n + 2 + b by ring]
  have h1 : ∑ c ∈ cellFin d n (n + 2 + b), cellArray M S₀ ω n (y + c) =
      ∑ c ∈ cellFin d n (n + 2 + b), cellEnergy M S₀ (cube (latticePt n y + latticePt n c) n) ω :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [cellArray, show latticePt n y + latticePt n c = latticePt n (y + c) by
        ext i; simp [latticePt, mul_add]]
  rw [h1, h, card_cellFin d (by lia), show (n + 2 + b - n).toNat = b + 2 by lia, mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left hB.2 (by positivity)

/-- The two-sided bounds of a node from the bound of the logarithm. -/
private theorem node_bounds {Y Y₀ D s : ℝ} {g N : ℕ} (hY : 0 < Y) (hY₀ : 0 < Y₀)
    (h : |Real.log (Y / Y₀) - s * g * N * Real.log 3| ≤ D) :
    (Real.exp D)⁻¹ * (3 : ℝ) ^ (s * g * N) * Y₀ ≤ Y ∧ Y ≤ Real.exp D * (3 : ℝ) ^ (s * g * N) * Y₀ := by
  have h3 : (3 : ℝ) ^ (s * g * N) = Real.exp (s * g * N * Real.log 3) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hq : 0 < Y / Y₀ := div_pos hY hY₀
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [h3, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← le_div_iff₀ hY₀, ← div_le_iff₀ hY₀]
  exact ⟨(Real.le_log_iff_exp_le hq).1 (by linarith only [h1]),
    (Real.log_le_iff_le_exp hq).1 (by linarith only [h2])⟩

open Classical in
/-- **The renumbering of a tree.** -/
theorem isCellTree_of_blockTree [NeZero d] {M : ABKModel d} {S₀ : ι → Vec d} {ω : ℤ → ShellField d}
    {γ K t D e β : ℝ} {b N J : ℕ} {r : ℤ} {zR : Fin d → ℤ} (hD : 0 ≤ D)
    (hP : PassesTests γ M b t (latticePt r zR) r ω) (hB : Balanced M S₀ K b (latticePt r zR) r ω)
    {T : ℕ → Finset (Fin d → ℤ)} (hT0 : T 0 = {0})
    (hT : ∀ g < J, T (g + 1) ⊆ cellFin d (treeScale r (fun _ ↦ N) (g + 1)) r ∧
      (∀ p ∈ T g, ((T (g + 1)).filter fun q ↦
        cube (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) (g + 1)) q)
            (treeScale r (fun _ ↦ N) (g + 1)) ⊆
          cube (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) g) p)
            (treeScale r (fun _ ↦ N) g)).card = ⌊β * 3 ^ (d * N)⌋₊) ∧
      (∀ q ∈ T (g + 1), ∃ p ∈ T g,
        cube (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) (g + 1)) q)
            (treeScale r (fun _ ↦ N) (g + 1)) ⊆
          cube (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) g) p)
            (treeScale r (fun _ ↦ N) g)) ∧
      ∀ q ∈ T (g + 1),
        PassesTests γ M b t (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) (g + 1)) q)
          (treeScale r (fun _ ↦ N) (g + 1)) ω ∧
        Balanced M S₀ K b (latticePt r zR + latticePt (treeScale r (fun _ ↦ N) (g + 1)) q)
          (treeScale r (fun _ ↦ N) (g + 1)) ω ∧
        |Real.log (cellEnergy M S₀ (cube (latticePt r zR +
            latticePt (treeScale r (fun _ ↦ N) (g + 1)) q) (treeScale r (fun _ ↦ N) (g + 1))) ω /
              cellEnergy M S₀ (cube (latticePt r zR) r) ω) -
          e * ∑ _i ∈ Finset.range (g + 1), γ * N * Real.log 3| ≤ D) :
    ∃ Tr, IsCellTree (cellArray M S₀ ω) N ⌊β * 3 ^ (d * N)⌋₊ b K (Real.exp D) (γ * e) r zR J Tr := by
  have hscale (g : ℕ) : treeScale r (fun _ ↦ N) g = r - g * N := by simp [treeScale]
  let v (g : ℕ) : Fin d → ℤ := fun i ↦ (3 : ℤ) ^ (r - (r - g * N)).toNat * zR i
  have hv (g : ℕ) (q : Fin d → ℤ) :
      latticePt r zR + latticePt (r - g * N) q = latticePt (r - g * N) (v g + q) :=
    Cells.latticePt_add_latticePt (sub_le_self _ (by positivity)) zR q
  have hv0 : v 0 = zR := by ext i; simp [v]
  have hsucc (g : ℕ) : r - ((g + 1 : ℕ) : ℤ) * N = r - ((g : ℤ) + 1) * N := by push_cast; rfl
  simp only [hscale, hv] at hT
  simp only [hsucc] at hT
  have hroot : cellArray M S₀ ω r zR = cellEnergy M S₀ (cube (latticePt r zR) r) ω := rfl
  refine ⟨fun g ↦ (T g).image (v g + ·), ?_, fun g hg y hy ↦ ?_, fun g hg y hy ↦ ?_, fun g hg y hy ↦ ?_⟩
  · beta_reduce
    rw [hT0, Finset.image_singleton, add_zero, hv0]
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    rw [← (hT g hg).2.1 p hp, ← Finset.card_image_of_injective _ (add_right_injective (v (g + 1))),
      ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.coe_image, Set.mem_image,
      Finset.coe_filter]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, ⟨hq, h⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, h⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨p, hp, h⟩ := (hT g hg).2.2.1 q hq
    exact ⟨_, Finset.mem_image_of_mem _ hp, h⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain - | g := g
    · rw [hT0, Finset.mem_singleton] at hq
      have h1 : 1 ≤ Real.exp D := Real.one_le_exp hD
      have h2 : 0 ≤ cellArray M S₀ ω r zR := hB.1.le
      subst hq
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, hv0, mul_zero, Real.rpow_zero, mul_one]
      exact ⟨mul_le_of_le_one_left h2 (inv_le_one_of_one_le₀ h1), le_mul_of_one_le_left h2 h1,
        sum_enlargement_le hP.1 hB⟩
    · obtain ⟨h1, h2, h3⟩ := (hT g (by omega)).2.2.2 q hq
      rw [← hsucc g] at h1 h2 h3
      have h4 := node_bounds (s := γ * e) (g := g + 1) (N := N) h2.1 hB.1 (D := D) (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
        convert h3 using 3
        push_cast
        ring)
      exact ⟨h4.1, h4.2, sum_enlargement_le h1.1 h2⟩

end ScalarMultifractal.Thin.Trees
