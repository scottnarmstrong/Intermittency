module

public import MatrixChaos.Common.Euler.Defs.Partition
public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Frozen.Defs.compEulerFlow
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Euler compositions

`flowEuler V b π ω` is the composition of the Euler maps `y ↦ y + b a a' • (V_{a'}(y) - V_a(y))`
over the consecutive times `a, a'` of the list `π`, the earliest applied first. `compEulerFlow`
(driver `-W`) and `compEulerBack` (driver the time-reversed noise `revNoise W t`) are the instances
on uniform grids (`sections/01-statements.tex:216-227`). The file gives the splitting at a point,
smoothness, the chain rule for the Jacobian, and the identification of `jacobian` with the matrix of
`fderiv`.
-/

public section

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- One Euler step `y ↦ y + b a a' • (V a' ω y - V a ω y)`. -/
@[expose] noncomputable def flowStep
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ)
    (a a' : ℝ≥0) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + b a a' • (V a' ω y - V a ω y)

/-- The Euler composition over the consecutive pairs of `π`, earliest pair applied first. -/
@[expose] noncomputable def flowEuler
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ) :
    List ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | a :: a' :: π, ω => flowEuler V b (a' :: π) ω ∘ flowStep V b a a' ω
  | _, _ => id

/-- `[s, t]` in `N` equal steps (the grid of `compEulerFlow`). -/
@[expose] noncomputable def gridOn (s t : ℝ≥0) (N : ℕ) : List ℝ≥0 :=
  (List.range (N + 1)).map fun j : ℕ => s + (j : ℝ≥0) * (t - s) / N

/-- The time-reversed noise at `t`: `v ↦ W_t - W_{t-v}` (truncated subtraction; used on `v ≤ t`). -/
@[expose] noncomputable def revNoise
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun v ω y => W t ω y - W (t - v) ω y

/-! ### Splitting -/


@[simp] theorem flowEuler_singleton (a : ℝ≥0) (ω : Ω) : flowEuler V b [a] ω = id := rfl

@[simp] theorem flowEuler_cons_cons (a a' : ℝ≥0) (π : List ℝ≥0) (ω : Ω) :
    flowEuler V b (a :: a' :: π) ω = flowEuler V b (a' :: π) ω ∘ flowStep V b a a' ω := rfl

/-- The composition over a list cut at `s` is the composition of the two pieces. -/
theorem flowEuler_append_cons (l r : List ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    flowEuler V b (l ++ s :: r) ω = flowEuler V b (s :: r) ω ∘ flowEuler V b (l ++ [s]) ω := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons a' l =>
      simp only [List.cons_append, flowEuler_cons_cons] at ih ⊢
      rw [ih, Function.comp_assoc]

/-- Splitting at a common point. -/
theorem flowEuler_append {π₁ π₂ : List ℝ≥0} {s : ℝ≥0} (h₁ : π₁.getLast? = some s)
    (h₂ : π₂.head? = some s) (ω : Ω) :
    flowEuler V b (π₁ ++ π₂.tail) ω = flowEuler V b π₂ ω ∘ flowEuler V b π₁ ω := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  rw [List.append_assoc, List.singleton_append, flowEuler_append_cons, List.cons_head?_tail h₂]

/-- Adding one time at the end applies one more step. -/
theorem flowEuler_concat {π : List ℝ≥0} {a : ℝ≥0} (h : π.getLast? = some a) (a' : ℝ≥0) (ω : Ω) :
    flowEuler V b (π ++ [a']) ω = flowStep V b a a' ω ∘ flowEuler V b π ω := by
  simpa using flowEuler_append (V := V) (b := b) h (π₂ := [a, a']) rfl ω


/-- The composition over the points `f 0, …, f N`, as a fold. -/
private theorem flowEuler_map_range (f : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    flowEuler V b ((List.range (N + 1)).map f) ω =
      (List.range N).foldl (fun F j => flowStep V b (f j) (f (j + 1)) ω ∘ F) id := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hlast : ((List.range (N + 1)).map f).getLast? = some (f N) := by
      rw [List.getLast?_map, List.getLast?_range]
      rfl
    rw [List.range_succ (n := N + 1), List.map_append, List.map_singleton,
      flowEuler_concat hlast, ih, List.range_succ (n := N), List.foldl_concat]

/-! ### The schemes -/

/-- The forward scheme is the Euler composition of the driver `-W` on the uniform grid. -/
theorem compEulerFlow_eq_flowEuler
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N : ℕ) (_hN : 0 < N) :
    compEulerFlow W g s t N =
      flowEuler (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) (gridOn s t N) := by
  funext ω
  rw [gridOn, flowEuler_map_range, compEulerFlow]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldl_map]
  refine List.foldl_ext _ _ _ fun F j _ => ?_
  funext y
  simp only [Function.comp_apply, flowStep, Nat.cast_add, Nat.cast_one, neg_sub_neg]
  rw [sub_eq_add_neg (F y), ← smul_neg, neg_sub]

/-- The backward scheme is the Euler composition of the time-reversed noise. -/
theorem compEulerBack_eq_flowEuler
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (N : ℕ) (hN : 0 < N) :
    compEulerBack W g s t N =
      flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) (gridOn 0 (t - s) N) := by
  funext ω
  rw [gridOn, flowEuler_map_range, compEulerBack]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldr_map]
  rw [List.foldr_eq_foldl_reverse, List.range_eq_range', List.reverse_range',
    ← List.range_eq_range', List.foldl_map]
  refine List.foldl_ext _ _ _ fun F k hk => ?_
  have hk' : k < N := List.mem_range.1 hk
  -- the grid point `c` steps before `t` is the grid point `a` steps after `s`
  have key : ∀ a c : ℕ, a + c = N →
      t - (c : ℝ≥0) * (t - s) / N = s + (a : ℝ≥0) * (t - s) / N := by
    intro a c hac
    obtain ⟨h, rfl⟩ := exists_add_of_le hst
    have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    refine tsub_eq_of_eq_add ?_
    rw [add_tsub_cancel_left, add_assoc, ← add_div, ← add_mul, ← Nat.cast_add, hac,
      mul_div_cancel_left₀ _ hN0]
  have h1 := key (N - 1 - k + 1) k (by omega)
  have h2 := key (N - 1 - k) (k + 1) (by omega)
  have e : 0 + N - 1 - k = N - 1 - k := by omega
  funext y
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2
  simp only [Function.comp_apply, flowStep, revNoise, zero_add, tsub_zero, Nat.cast_add,
    Nat.cast_one, h1, h2, sub_sub_sub_cancel_left, ← e]

/-! ### The grid -/

/-- The grid of `[s, t]` is the uniform partition of `[0, t - s]`, translated by `s`. -/
theorem gridOn_eq_map_uniformPartition (s t : ℝ≥0) (N : ℕ) :
    gridOn s t N = (uniformPartition (t - s) N).map (s + ·) := by
  simp [gridOn, uniformPartition, Function.comp_def]

theorem pairwise_gridOn (s t : ℝ≥0) (N : ℕ) : (gridOn s t N).Pairwise (· ≤ ·) :=
  List.pairwise_le_range.map _ fun i j (h : i ≤ j) => by gcongr

theorem mem_Icc_of_mem_gridOn {s t u : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hu : u ∈ gridOn s t N) :
    u ∈ Set.Icc s t := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  have hj' : (j : ℝ≥0) ≤ N := Nat.cast_le.2 (Nat.le_of_lt_succ (List.mem_range.1 hj))
  refine ⟨le_self_add, ?_⟩
  calc s + (j : ℝ≥0) * (t - s) / N ≤ s + (t - s) := by
        gcongr
        exact div_le_of_le_mul₀ zero_le zero_le (by rw [mul_comm (t - s)]; gcongr)
    _ = t := add_tsub_cancel_of_le hst

/-! ### Smoothness and the chain rule -/

/-- Compositions of smooth Euler maps are smooth. -/
theorem contDiff_flowEuler {n : WithTop ℕ∞} (hV : ∀ u ω, ContDiff ℝ n (V u ω)) (π : List ℝ≥0)
    (ω : Ω) : ContDiff ℝ n (flowEuler V b π ω) := by
  induction π with
  | nil => exact contDiff_id
  | cons a π ih =>
    cases π with
    | nil => exact contDiff_id
    | cons a' π => exact ih.comp (contDiff_id.add (((hV a' ω).sub (hV a ω)).const_smul (b a a')))

/-- The derivative of one Euler step. -/
theorem hasFDerivAt_flowStep (hV : ∀ u ω, Differentiable ℝ (V u ω)) (a a' : ℝ≥0) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (flowStep V b a a' ω)
      (1 + b a a' • fderiv ℝ (fun z => V a' ω z - V a ω z) y) y :=
  (hasFDerivAt_id y).add
    ((((hV a' ω).fun_sub (hV a ω)) y).hasFDerivAt.fun_const_smul (b a a'))

theorem differentiable_flowEuler (hV : ∀ u ω, Differentiable ℝ (V u ω)) (π : List ℝ≥0) (ω : Ω) :
    Differentiable ℝ (flowEuler V b π ω) := by
  induction π with
  | nil => exact differentiable_id
  | cons a π ih =>
    cases π with
    | nil => exact differentiable_id
    | cons a' π => exact ih.comp fun y => (hasFDerivAt_flowStep hV a a' ω y).differentiableAt

/-- Chain rule, one step: the recursion for the Jacobian of the composition. -/
theorem fderiv_flowEuler_concat (hV : ∀ u ω, Differentiable ℝ (V u ω)) {π : List ℝ≥0} {a : ℝ≥0}
    (h : π.getLast? = some a) (a' : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (flowEuler V b (π ++ [a']) ω) x =
      (1 + b a a' • fderiv ℝ (fun z => V a' ω z - V a ω z) (flowEuler V b π ω x)) *
        fderiv ℝ (flowEuler V b π ω) x := by
  rw [flowEuler_concat h]
  exact ((hasFDerivAt_flowStep hV a a' ω _).comp x
    (differentiable_flowEuler hV π ω x).hasFDerivAt).fderiv

/-- Chain rule: the Jacobian of the composition is the ordered product (later steps on the left)
of `1 + b • DΔV` at the intermediate positions. -/
theorem fderiv_flowEuler (hV : ∀ u ω, Differentiable ℝ (V u ω)) (π : List ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (flowEuler V b π ω) x =
      ((List.range (π.length - 1)).reverse.map fun k =>
        1 + b (π.getD k 0) (π.getD (k + 1) 0) •
          fderiv ℝ (fun z => V (π.getD (k + 1) 0) ω z - V (π.getD k 0) ω z)
            (flowEuler V b (π.take (k + 1)) ω x)).prod := by
  induction π using List.reverseRecOn with
  | nil => exact fderiv_id
  | append_singleton π a' ih =>
    rcases List.eq_nil_or_concat' π with rfl | ⟨l, a, rfl⟩
    · exact fderiv_id
    have hlast : (l ++ [a]).getLast? = some a := List.getLast?_concat
    have hlen : (l ++ [a] ++ [a']).length - 1 = l.length + 1 := by simp
    have hlen' : (l ++ [a]).length - 1 = l.length := by simp
    have htake : ∀ k ≤ l.length, (l ++ [a] ++ [a']).take (k + 1) = (l ++ [a]).take (k + 1) :=
      fun k hk => List.take_append_of_le_length (by simpa using hk)
    have hget : ∀ k ≤ l.length, (l ++ [a] ++ [a']).getD k 0 = (l ++ [a]).getD k 0 :=
      fun k hk => by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa [Nat.lt_succ_iff] using hk)]
    have ha : (l ++ [a] ++ [a']).getD l.length 0 = a := by
      rw [hget _ le_rfl, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
      rfl
    have ha' : (l ++ [a] ++ [a']).getD (l.length + 1) 0 = a' := by
      rw [List.getD_eq_getElem?_getD, show l.length + 1 = (l ++ [a]).length by simp,
        List.getElem?_concat_length]
      rfl
    have hfull : (l ++ [a] ++ [a']).take (l.length + 1) = l ++ [a] :=
      List.take_left' (by simp)
    rw [fderiv_flowEuler_concat hV hlast, ih, hlen, hlen', List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons, ha, ha', hfull]
    congr 2
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < l.length := List.mem_range.1 (List.mem_reverse.1 hk)
    rw [htake k hk'.le, hget k hk'.le, hget (k + 1) hk']

/-- `jacobian` of a map `ℝ^d → ℝ^d` is the matrix of its `fderiv`. -/
theorem jacobian_eq_toMatrix_fderiv (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun y => (f y : Fin d → ℝ)) x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have h : (fun y => (f y : Fin d → ℝ)) = EuclideanSpace.equiv (Fin d) ℝ ∘ f := rfl
  ext i j
  rw [jacobian, h, ContinuousLinearEquiv.comp_fderiv]
  simp [LinearMap.toMatrix_apply]

end MatrixChaos
