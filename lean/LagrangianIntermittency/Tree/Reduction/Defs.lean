module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Process.Markov.KilledReal
public import LagrangianIntermittency.Tree.Gauss.Cells
public import Mathlib.Probability.Distributions.Gaussian.Real
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point

/-! # Lemma 16.2: the objects of the proof

`sections/13-tree.tex:35-55`. With `V = □_{m-2}` and `T° = T(V)`: the cell matrix `𝔹(x)` (`treeB`),
the increment `D_t = 3^{-n}(u(X_{(t+τ_n)∧T(□_k)}) − u(X_{t∧T(□_k)}))` (`treeInc`; `k = m` gives
`D_t` and `Δ_j`, `k = m − 2` gives `Δ°_j`), the times `t_j` (`treeTime`, indexed from `0`) and the
last one `t_r` (`treeEnd`), the functions `f_j` (`treeF`), `φ_j` (`treePhi`), `ψ_j` (`treePsi`), the
Gaussian average `𝖦_j` (`treeAvg`, with the variance `treeVar`), the functions `g_j` (`treeG`), the
error `e_j` (`treeErr`), and the law `ℙ ⊗ dx|_V` of the shells and of a uniform point of `V`
(`treeStart`), under which `𝔼[⨍_V h]` is `∫ h ∂treeStart`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The law of the shells and of a point uniform in `V = □_{m-2}`, independent of them. -/
@[expose] def treeStart (M : ABKModel d) (m : ℤ) : Measure ((ℤ → ShellField d) × Vec d) :=
  M.P.toMeasure.prod (volume[|cube (0 : Vec d) (m - 2)])

/-- The uniform law on the cube `□_k` is a probability measure. -/
theorem lltree2_isProbabilityMeasure_cond (k : ℤ) :
    IsProbabilityMeasure (volume[|cube (0 : Vec d) k]) := by
  refine cond_isProbabilityMeasure_of_finite ?_ (volume_cube_lt_top 0 k).ne
  intro h
  have : volume.real (cube (0 : Vec d) k) = ((3 : ℝ) ^ k) ^ d :=
    TwoLevel.chain_volume_cube (0 : Vec d) k
  rw [measureReal_def, h, ENNReal.toReal_zero] at this
  exact (pow_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) k) d).ne this

/-- `treeStart` is a probability measure. -/
instance (M : ABKModel d) (m : ℤ) : IsProbabilityMeasure (treeStart M m) := by
  have := lltree2_isProbabilityMeasure_cond (d := d) (m - 2)
  unfold treeStart
  infer_instance

/-- The cell matrix `𝔹(x)`: the matrix `𝔹_Q` of the cell `Q ∈ 𝒞_n(□_{m-2})` containing `x`, and `0`
off the cells. -/
@[expose] def treeB [NeZero d] (M : ABKModel d) (m n : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    Mat d :=
  (treeCellSet d n m).indicator (fun y ↦ (treeCellData M m n y ω).1) x

/-- `𝔹(x)` in the form of the statement of Theorem 3.21. -/
theorem lltree2_treeB_eq [NeZero d] (M : ABKModel d) (m n : ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    [Decidable (x ∈ cube (latticePt n (cellOf n x)) n ∧ cellOf n x ∈ cellIndex d n (m - 2))] :
    treeB M m n ω x =
      if x ∈ cube (latticePt n (cellOf n x)) n ∧ cellOf n x ∈ cellIndex d n (m - 2)
      then cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n x)) n) ω else 0 := by
  unfold treeB treeCellData
  by_cases h : x ∈ cube (latticePt n (cellOf n x)) n ∧ cellOf n x ∈ cellIndex d n (m - 2)
  · rw [Set.indicator_of_mem (show x ∈ treeCellSet d n m from h), ite_eq_left h, ite_eq_left h.2]
  · rw [Set.indicator_of_notMem (show x ∉ treeCellSet d n m from h), ite_eq_right h]

/-- On a cell `Q ∈ 𝒞_n(□_{m-2})` the cell matrix is `𝔹_Q`. -/
theorem lltree2_treeB_of_mem [NeZero d] (M : ABKModel d) {m n : ℤ} (ω : ℤ → ShellField d)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d n (m - 2)) {x : Vec d}
    (hx : x ∈ cube (latticePt n z) n) :
    treeB M m n ω x = cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω := by
  classical
  have e := cellOf_eq_of_mem hx
  rw [lltree2_treeB_eq, e, ite_eq_left ⟨hx, hz⟩]

/-- `𝔹(x)` is a Borel function of `x`, for every sample. -/
theorem lltree2_measurable_treeB [NeZero d] (M : ABKModel d) (m n : ℤ) (ω : ℤ → ShellField d) :
    Measurable (treeB M m n ω) := by
  classical
  have h : Measurable fun x : Vec d ↦ (fun z : Fin d → ℤ ↦
      if z ∈ cellIndex d n (m - 2) then cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω else 0)
      (cellOf n x) :=
    (measurable_of_countable (fun z : Fin d → ℤ ↦ if z ∈ cellIndex d n (m - 2) then
      cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω else 0)).comp (gndesc_measurable_cellOf n)
  have e : treeB M m n ω = (treeCellSet d n m).indicator fun x ↦
      if cellOf n x ∈ cellIndex d n (m - 2) then
        cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n x)) n) ω else 0 := by
    funext x
    unfold treeB treeCellData
    congr 1
    funext y
    split_ifs <;> rfl
  rw [e]
  exact h.indicator (measurableSet_treeCellSet n m)

/-- `D_t = 3^{-n}(u(X_{(t+τ_n)∧T}) − u(X_{t∧T}))` with `T = T(□_k)` and `u = u_m[ξ]`. -/
@[expose] def treeInc (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (k : ℤ) (ω : ℤ → ShellField d) (t : ℝ)
    (w : ContinuousPath (Vec d)) : ℝ :=
  (3 : ℝ) ^ (-n) *
    (pathIncrement (cube 0 k) (continuousSolution M m ξ ω) (t + diffusiveTime M n).toNNReal w -
      pathIncrement (cube 0 k) (continuousSolution M m ξ ω) t.toNNReal w)

/-- The time `t_j = j τ_n + ∑_{l<j} α_l τ_{s_l}` (`t_1 = 0` is `j = 0`). -/
@[expose] def treeTime (M : ABKModel d) (n : ℤ) (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ)
    (j : Fin r) : ℝ :=
  (j.val : ℝ) * diffusiveTime M n +
    ∑ l : Fin (r - 1), if l.val < j.val then α l * diffusiveTime M (s l) else 0

/-- The last time `t_r = (r−1) τ_n + ∑_{l<r} α_l τ_{s_l}`. -/
@[expose] def treeEnd (M : ABKModel d) (n : ℤ) (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) : ℝ :=
  ((r - 1 : ℕ) : ℝ) * diffusiveTime M n + ∑ l : Fin (r - 1), α l * diffusiveTime M (s l)

/-- `f_j(x) = 𝔼^x_ω[1_{t_r − t_j + τ_n < T°} ∏_{l ≥ j} Φ_l(𝔹(X_{t_l − t_j}), D_{t_l − t_j})]` on
`V`, and `0` outside `V`. -/
@[expose] def treeF [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) (Φ : Fin r → Mat d → ℝ → ℝ) (s : Fin (r - 1) → ℤ)
    (α : Fin (r - 1) → ℝ) (j : Fin r) (ω : ℤ → ShellField d) : Vec d → ℝ :=
  (cube (0 : Vec d) (m - 2)).indicator fun x ↦
    ∫ w, {w | ENNReal.ofReal (treeEnd M n s α - treeTime M n s α j + diffusiveTime M n) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ ∏ l ∈ Finset.Ici j,
          Φ l (treeB M m n ω (w (treeTime M n s α l - treeTime M n s α j).toNNReal))
            (treeInc M m n ξ m ω (treeTime M n s α l - treeTime M n s α j) w)) w
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure

/-- `φ(x) = 𝔼^x_ω[1_{τ_n < T°} Φ(𝔹(x), D_0)]` on `V`, and `0` outside `V`. -/
@[expose] def treePhi [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) (Φ : Mat d → ℝ → ℝ) (ω : ℤ → ShellField d) : Vec d → ℝ :=
  (cube (0 : Vec d) (m - 2)).indicator fun x ↦
    ∫ w, {w | ENNReal.ofReal (diffusiveTime M n) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ Φ (treeB M m n ω x) (treeInc M m n ξ m ω 0 w)) w
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure

/-- `ψ(x) = 𝔼_Z Φ(𝔹_Q, √2 |𝔹_Q ξ| Z)` for `x` in a cell `Q` of `𝒞_n(□_{m-2})` (`e.tree.psi`), and
`0` off the cells. -/
@[expose] def treePsi [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (Φ : Mat d → ℝ → ℝ)
    (ω : ℤ → ShellField d) : Vec d → ℝ :=
  (treeCellSet d n m).indicator fun x ↦
    ∫ z, Φ (treeB M m n ω x)
        (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (treeB M m n ω x) ξ) * z) ∂gaussianReal 0 1

/-- The variance `2 α 9^s` of one coordinate of `√(2α) 3^s N`. -/
@[expose] def treeVar (a : ℝ) (s : ℤ) : ℝ≥0 := (2 * a * (9 : ℝ) ^ s).toNNReal

/-- The Gaussian average `𝖦 f(x) = 𝔼_N f(x + √v N)`. -/
@[expose] def treeAvg (v : ℝ≥0) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, f y ∂Measure.pi fun i ↦ gaussianReal (x i) v

/-- `g_r = ψ_r` and `g_j = ψ_j · 𝖦_j g_{j+1}` for `j < r`. -/
@[expose] def treeG [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    (Φ : Fin r → Mat d → ℝ → ℝ) (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) (j : Fin r)
    (ω : ℤ → ShellField d) (x : Vec d) : ℝ :=
  if h : j.val + 1 < r then
    treePsi M m n ξ (Φ j) ω x *
      treeAvg (treeVar (α ⟨j.val, by omega⟩) (s ⟨j.val, by omega⟩))
        (fun y ↦ treeG M m n ξ Φ s α ⟨j.val + 1, h⟩ ω y) x
  else treePsi M m n ξ (Φ j) ω x
termination_by r - j.val

/-- `e_j(x) = 𝔼^x_ω[1_{τ_n < T°} |(P_{α_j τ_{s_j}} f_{j+1})(X_{τ_n}) − 𝖦_j g_{j+1}(x)|]` on `V`
(`e.tree.split`), for `j < r` (`h : j + 1 < r`). -/
@[expose] def treeErr [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) (Φ : Fin r → Mat d → ℝ → ℝ) (s : Fin (r - 1) → ℤ)
    (α : Fin (r - 1) → ℝ) (j : Fin r) (h : j.val + 1 < r) (ω : ℤ → ShellField d) : Vec d → ℝ :=
  (cube (0 : Vec d) (m - 2)).indicator fun x ↦
    ∫ w, {w | ENNReal.ofReal (diffusiveTime M n) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ |Process.killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 (m - 2))
              (α ⟨j.val, by omega⟩ * diffusiveTime M (s ⟨j.val, by omega⟩)).toNNReal
              (treeF M hd hγ m n ξ Φ s α ⟨j.val + 1, h⟩ ω) (w (diffusiveTime M n).toNNReal) -
            treeAvg (treeVar (α ⟨j.val, by omega⟩) (s ⟨j.val, by omega⟩))
              (treeG M m n ξ Φ s α ⟨j.val + 1, h⟩ ω) x|) w
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure

/-- The diffusive times are positive. -/
theorem lltree2_diffusiveTime_pos (M : ABKModel d) (n : ℤ) : 0 < diffusiveTime M n :=
  div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar M n).2

/-- A product of numbers in `[-1,1]` is in `[-1,1]`. -/
theorem lltree2_abs_prod_le_one {ι : Type*} (s : Finset ι) {a : ι → ℝ} (h : ∀ i, |a i| ≤ 1) :
    |∏ i ∈ s, a i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ h i

/-- An integral over a probability measure of a function bounded by one is bounded by one. -/
theorem lltree2_abs_integral_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (h : ∀ a, |f a| ≤ 1) : |∫ a, f a ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := f)
    (ae_of_all _ fun a ↦ by simpa using h a)
  simpa using this

/-- An indicator of a function bounded by one is bounded by one. -/
theorem lltree2_abs_indicator_le_one {α : Type*} (S : Set α) {f : α → ℝ} (h : ∀ a, |f a| ≤ 1)
    (a : α) : |S.indicator f a| ≤ 1 := by
  by_cases ha : a ∈ S
  · simpa [ha] using h a
  · simp [ha]

variable [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ)
  (ξ : Vec d)

/-- `|f_j| ≤ 1`. -/
theorem lltree2_abs_treeF_le {Φ : Fin r → Mat d → ℝ → ℝ} (hΦ : ∀ j B a, |Φ j B a| ≤ 1)
    (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) (j : Fin r) (ω : ℤ → ShellField d) (x : Vec d) :
    |treeF M hd hγ m n ξ Φ s α j ω x| ≤ 1 := by
  refine lltree2_abs_indicator_le_one _ (fun y ↦ ?_) x
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω y).2
  exact lltree2_abs_integral_le_one _ fun w ↦ lltree2_abs_indicator_le_one _
    (fun w ↦ lltree2_abs_prod_le_one _ fun l ↦ hΦ _ _ _) w

/-- `|φ| ≤ 1`. -/
theorem lltree2_abs_treePhi_le {Φ : Mat d → ℝ → ℝ} (hΦ : ∀ B a, |Φ B a| ≤ 1)
    (ω : ℤ → ShellField d) (x : Vec d) : |treePhi M hd hγ m n ξ Φ ω x| ≤ 1 := by
  refine lltree2_abs_indicator_le_one _ (fun y ↦ ?_) x
  have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω y).2
  exact lltree2_abs_integral_le_one _ fun w ↦ lltree2_abs_indicator_le_one _
    (fun w ↦ hΦ _ _) w

/-- `|ψ| ≤ 1`. -/
theorem lltree2_abs_treePsi_le {Φ : Mat d → ℝ → ℝ} (hΦ : ∀ B a, |Φ B a| ≤ 1)
    (ω : ℤ → ShellField d) (x : Vec d) : |treePsi M m n ξ Φ ω x| ≤ 1 :=
  lltree2_abs_indicator_le_one _ (fun _ ↦ lltree2_abs_integral_le_one _ fun _ ↦ hΦ _ _) x

omit [NeZero d] in
/-- `|𝖦 f| ≤ 1` when `|f| ≤ 1`. -/
theorem lltree2_abs_treeAvg_le (v : ℝ≥0) {f : Vec d → ℝ} (hf : ∀ y, |f y| ≤ 1) (x : Vec d) :
    |treeAvg v f x| ≤ 1 :=
  lltree2_abs_integral_le_one _ hf

/-- `|g_j| ≤ 1`. -/
theorem lltree2_abs_treeG_le {Φ : Fin r → Mat d → ℝ → ℝ} (hΦ : ∀ j B a, |Φ j B a| ≤ 1)
    (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ) (j : Fin r) (ω : ℤ → ShellField d) (x : Vec d) :
    |treeG M m n ξ Φ s α j ω x| ≤ 1 := by
  have key : ∀ (k : ℕ) (j : Fin r), r - j.val = k → ∀ x, |treeG M m n ξ Φ s α j ω x| ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk x
      rw [treeG]
      split_ifs with h
      · rw [abs_mul]
        refine (mul_le_mul (lltree2_abs_treePsi_le M m n ξ (hΦ j) ω x) ?_ (abs_nonneg _)
          zero_le_one).trans_eq (mul_one 1)
        exact lltree2_abs_treeAvg_le _ (fun y ↦ ih (r - (j.val + 1)) (by omega) _ rfl y) x
      · exact lltree2_abs_treePsi_le M m n ξ (hΦ j) ω x
  exact key _ j rfl x

end

end LagrangianIntermittency.Tree
