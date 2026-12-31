module

public import MatrixChaos.Common.Euler.Defs.Product

/-! # The two-level grid of the discrete Itô route

`sections/06-pf-brownian.tex:12-19` (Steps 1-2). For `t`, `N` and a refinement `K`, the level-`N`
times are `s_j = j t / N` and the fine grid has step `t / (N K)`. The partial product `Π_j` is the
Euler product over the fine grid of `[0, s_j]`, the block product `Q_j` the Euler product of the
increments over the fine grid of `[s_j, s_{j+1}]`, and `Π_{j+1} = Q_j Π_j` (`eulerProd_append`). The
Itô sums of the Euler limit are compared with the exact telescoping sums of these products,
uniformly in `K`.
-/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)

/-- The grid times `s_j = j t / N` of `[0, t]`. -/
@[expose] noncomputable def itoTime (t : ℝ≥0) (N j : ℕ) : ℝ≥0 := j * t / N

/-- The partial product `Π_j`: the Euler product over the `j K`-step grid of `[0, s_j]`. -/
@[expose] noncomputable def itoProd (t : ℝ≥0) (N K j : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  eulerProd B (uniformPartition (itoTime t N j) (j * K)) ω

/-- The block product `Q_j` over the `K`-step grid of `[s_j, s_{j+1}]`. -/
@[expose] noncomputable def itoBlock (t : ℝ≥0) (N K j : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  eulerProd B ((uniformPartition (t / N) K).map (itoTime t N j + ·)) ω

theorem itoTime_le {t : ℝ≥0} {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) : itoTime t N j ≤ t := by
  have : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [itoTime, div_le_iff₀ (pos_iff_ne_zero.2 this)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hj) zero_le

private theorem uniformPartition_mul (h : ℝ≥0) (M : ℕ) :
    uniformPartition (M * h) M = (List.range (M + 1)).map fun i : ℕ => (i : ℝ≥0) * h := by
  refine List.map_congr_left fun i hi => ?_
  rcases eq_or_ne M 0 with rfl | hM
  · simp at hi
    simp [hi]
  · have : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hM
    field_simp

private theorem grid_add (h : ℝ≥0) (a b : ℕ) :
    (List.range (a + b + 1)).map (fun i : ℕ => (i : ℝ≥0) * h) =
      (List.range (a + 1)).map (fun i : ℕ => (i : ℝ≥0) * h) ++
        (((List.range (b + 1)).map fun i : ℕ => (i : ℝ≥0) * h).tail.map ((a : ℝ≥0) * h + ·)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e1 : List.range (a + b + 1 + 1) = List.range (a + b + 1) ++ [a + b + 1] := List.range_succ
    have e2 : List.range (b + 1 + 1) = List.range (b + 1) ++ [b + 1] := List.range_succ
    rw [← add_assoc, e1, List.map_append, ih, e2, List.map_append]
    have : ((List.range (b + 1)).map fun i : ℕ => (i : ℝ≥0) * h) ≠ [] := by simp
    obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil this
    rw [hl]
    simp [List.append_assoc]
    ring_nf

private theorem getLast?_grid (h : ℝ≥0) (M : ℕ) :
    ((List.range (M + 1)).map fun i : ℕ => (i : ℝ≥0) * h).getLast? = some ((M : ℝ≥0) * h) := by
  rw [List.getLast?_map]
  (simp [List.getLast?_range]; rfl)

private theorem head?_grid (h : ℝ≥0) (M : ℕ) :
    ((List.range (M + 1)).map fun i : ℕ => (i : ℝ≥0) * h).head? = some 0 := by
  rw [List.head?_map]
  (simp [List.range_succ_eq_map]; rfl)

/-- `Π_0 = 1`. -/
theorem itoProd_zero (t : ℝ≥0) (N K : ℕ) : itoProd B t N K 0 = fun _ => 1 := by
  funext ω
  simp [itoProd, uniformPartition]

/-- The block product is the Euler product of the restarted driver `B (s_j + ·)`. -/
theorem itoBlock_eq (t : ℝ≥0) (N K j : ℕ) :
    itoBlock B t N K j = eulerProd (fun u => B (itoTime t N j + u)) (uniformPartition (t / N) K) := by
  funext ω
  rw [itoBlock, eulerProd_map_add]
  exact eulerProd_congr _ fun _ _ => sub_sub_sub_cancel_right _ _ _

/-- **Exact recursion** `Π_{j+1} = Q_j Π_j`. -/
theorem itoProd_succ {t : ℝ≥0} {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (j : ℕ) :
    itoProd B t N K (j + 1) = fun ω => itoBlock B t N K j ω * itoProd B t N K j ω := by
  funext ω
  set h : ℝ≥0 := t / (N * K) with hh
  have hN' : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hK' : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hs (i : ℕ) : itoTime t N i = ((i * K : ℕ) : ℝ≥0) * h := by
    simp only [itoTime, hh]
    push_cast
    field_simp
  have hδ : t / N = ((K : ℕ) : ℝ≥0) * h := by
    simp only [hh]
    field_simp
  have hg (M : ℕ) : uniformPartition (((M : ℕ) : ℝ≥0) * h) M =
      (List.range (M + 1)).map fun i : ℕ => (i : ℝ≥0) * h := uniformPartition_mul h M
  have h₁ : uniformPartition (itoTime t N j) (j * K) =
      (List.range (j * K + 1)).map fun i : ℕ => (i : ℝ≥0) * h := by
    rw [hs j]
    exact hg (j * K)
  have h₂ : uniformPartition (t / N) K = (List.range (K + 1)).map fun i : ℕ => (i : ℝ≥0) * h := by
    rw [hδ]
    exact hg K
  have h₃ : uniformPartition (itoTime t N (j + 1)) ((j + 1) * K) =
      (List.range (j * K + K + 1)).map fun i : ℕ => (i : ℝ≥0) * h := by
    rw [hs (j + 1), add_mul, one_mul]
    exact hg _
  have hlast : (uniformPartition (itoTime t N j) (j * K)).getLast? = some (itoTime t N j) := by
    rw [h₁, hs j, getLast?_grid]
  have hhead : (uniformPartition (t / N) K).head? = some 0 := by
    rw [h₂, head?_grid]
  have e : (List.range (j * K + K + 1)).map (fun i : ℕ => (i : ℝ≥0) * h) =
      uniformPartition (itoTime t N j) (j * K) ++
        (uniformPartition (t / N) K).tail.map (itoTime t N j + ·) := by
    rw [h₁, h₂, grid_add, hs j]
  calc itoProd B t N K (j + 1) ω = eulerProd B (uniformPartition (itoTime t N j) (j * K) ++
        (uniformPartition (t / N) K).tail.map (itoTime t N j + ·)) ω := by
        rw [itoProd, h₃, e]
    _ = eulerProd (fun u ω => B (itoTime t N j + u) ω - B (itoTime t N j) ω)
          (uniformPartition (t / N) K) ω * itoProd B t N K j ω :=
        eulerProd_append B hlast hhead ω
    _ = _ := by rw [itoBlock, eulerProd_map_add]

end MatrixChaos
