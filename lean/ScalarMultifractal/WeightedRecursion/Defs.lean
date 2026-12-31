module

public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! # Good cells of the weighted recursion (Section 5.4)

Source: `sections/05-dimension.tex:95-105, 177-199`. A cell of scale `l` is given by its index
`v ∈ ℤ^d`: it is `3^l v + □_l`. The ancestor of scale `l` of a cell with centre `x` is the cell of
scale `l` which contains `x`, of index `cellOf l x`; so the functions of a leaf `P` are written as
functions of its centre `x`. Everything is defined for a fixed sample `ω`.

The parameters keep the names of the source: `q` the order, `Λ` and `ϖ` of (P2), `b` of (P3), `ε₂`
of (P4), `δ = δ_b` of (P1), `Mdep` the block depth `M` and `Mb = Mdep + b + 2` the block length of
(P6), `n0` and `z` the scale `-n0` and the index of the root cell `I₀`, `K` the number of blocks,
`ι` the shift. -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.WeightedRecursion

variable {d : ℕ}

/-- `ϖ = (2Λ/(d+2)) q (1 - q)`, the exponent of (P2). -/
@[expose] noncomputable def decayExponent (d : ℕ) (Λ q : ℝ) : ℝ := 2 * Λ / (d + 2) * q * (1 - q)

/-- `ρ = C_tot e^{-ϖ}` with `C_tot = 6 · 3^d C_cmp C_loc` and `C_loc = 2d`. -/
@[expose] noncomputable def recursionRate (d : ℕ) (Ccmp Λ q : ℝ) : ℝ :=
  6 * 3 ^ d * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q)

/-- `p_test = exp(-40(Λ + 1)/δ_b)` with `δ_b = ε/10`, the failure probability of (P5). -/
@[expose] noncomputable def testProbability (ε Λ : ℝ) : ℝ := Real.exp (-(40 * (Λ + 1) / (ε / 10)))

/-- The scale `l^ι_j = -n₀ - ι - j M_b`. -/
@[expose] def outerScale (n0 : ℤ) (Mb ι j : ℕ) : ℤ := -n0 - ι - j * Mb

/-- The scale `l'^ι_j = l^ι_j - b - 2`. -/
@[expose] def innerScale (n0 : ℤ) (b Mb ι j : ℕ) : ℤ := outerScale n0 Mb ι j - b - 2

/-- The cell `J'` of condition (i): the root cell `I₀` if `j = 1`, and the ancestor
`Q'^ι_{j-1}(I')` if `j ≥ 2`, for the cell `I'` of scale `l'^ι_j` and index `v`. -/
@[expose] noncomputable def enclosingCell (n0 : ℤ) (z : Fin d → ℤ) (b Mb ι j : ℕ)
    (v : Fin d → ℤ) : Set (Vec d) :=
  if j = 1 then cube (latticePt (-n0) z) (-n0) else
    cube (latticePt (innerScale n0 b Mb ι (j - 1))
        (cellOf (innerScale n0 b Mb ι (j - 1)) (latticePt (innerScale n0 b Mb ι j) v)))
      (innerScale n0 b Mb ι (j - 1))

/-- Condition (i), *Interior*, for the cell `I'` of scale `l'^ι_j` and index `v`:
`x_I + □_{l^ι_j + 1} ⊆ J'`, where `I` is the ancestor of `I'` of scale `l^ι_j`. -/
@[expose] def IsInterior (n0 : ℤ) (z : Fin d → ℤ) (b Mb ι j : ℕ) (v : Fin d → ℤ) : Prop :=
  cube (latticePt (outerScale n0 Mb ι j)
      (cellOf (outerScale n0 Mb ι j) (latticePt (innerScale n0 b Mb ι j) v)))
    (outerScale n0 Mb ι j + 1) ⊆ enclosingCell n0 z b Mb ι j v

/-- Condition (ii), *(T1)*, for the cell `3^l v + □_l`: `e(x + □_r; m'') ≤ ε₂` for all
`r ∈ [l + 2, l + 2 + b]` and all `m'' ≥ r`. -/
@[expose] def HasSmallErrors (M : ABKModel d) (ε₂ : ℝ) (b : ℕ) (l : ℤ) (v : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  ∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∀ m'' : ℤ, r ≤ m'' →
    cubeError M m'' (latticePt l v) r (1 / 32) ω ≤ ε₂

/-- Condition (iii), *(T2)*, for the cell `3^l v + □_l`: `Z⁺ ≤ γ^{-3/8}`. -/
@[expose] def HasSmallUpperShells (γ : ℝ) (l : ℤ) (v : Fin d → ℤ) (ω : ℤ → ShellField d) : Prop :=
  upperShellSize γ (latticePt l v) l ω ≤ γ ^ (-(3 / 8) : ℝ)

/-- Condition (iv), *Bottom*, the event `G_bot` for the cell `I' = 3^l v + □_l` with the window
`W = 3^l v + □_{l+2}`: the average of `(tr 𝕐^{(W)}_Q)^q` over the cells `Q` of `I'` of scale
`l - M` is at most `3 C_loc e^{-ϖ}`, `C_loc = 2d`. For `l = l'^ι_j` the scale `l - M` is
`l^ι_{j+1}` (`innerScale_sub`). -/
@[expose] def HasSmallBottom (M : ABKModel d) (q Λ : ℝ) (Mdep : ℕ) (l : ℤ) (v : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  ((cubeCells v l (l - Mdep) (sub_le_self l (Int.natCast_nonneg Mdep))).card : ℝ)⁻¹ *
      ∑ Q ∈ cubeCells v l (l - Mdep) (sub_le_self l (Int.natCast_nonneg Mdep)),
        Matrix.trace (windowEnergyTensor M (latticePt l v) (l + 2) Q ω) ^ q ≤
    3 * (2 * d) * Real.exp (-decayExponent d Λ q)

/-- The cell `I'` of scale `l'^ι_j` and index `v` is *good*: the conditions (i)-(iv). -/
@[expose] def IsGood (M : ABKModel d) (γ q Λ ε₂ : ℝ) (b Mdep : ℕ) (n0 : ℤ) (z : Fin d → ℤ)
    (ι j : ℕ) (v : Fin d → ℤ) (ω : ℤ → ShellField d) : Prop :=
  IsInterior n0 z b (Mdep + b + 2) ι j v ∧
  HasSmallErrors M ε₂ b (innerScale n0 b (Mdep + b + 2) ι j) v ω ∧
  HasSmallUpperShells γ (innerScale n0 b (Mdep + b + 2) ι j) v ω ∧
  HasSmallBottom M q Λ Mdep (innerScale n0 b (Mdep + b + 2) ι j) v ω

open Classical in
/-- `g^ι(P) = #{1 ≤ j ≤ K - 2 : Q'^ι_j(P) is good}`, for the cell `P` with centre `x`. -/
@[expose] noncomputable def goodCount (M : ABKModel d) (γ q Λ ε₂ : ℝ) (b Mdep : ℕ) (n0 : ℤ)
    (z : Fin d → ℤ) (K ι : ℕ) (x : Vec d) (ω : ℤ → ShellField d) : ℕ :=
  {j ∈ Finset.Icc 1 (K - 2) | IsGood M γ q Λ ε₂ b Mdep n0 z ι j
    (cellOf (innerScale n0 b (Mdep + b + 2) ι j) x) ω}.card

/-- `P ∈ E^ι_good`: `g^ι(P) ≥ (1 - δ)(K - 2)`, for the cell `P` with centre `x`. -/
@[expose] def IsGoodForShift (M : ABKModel d) (γ q Λ ε₂ δ : ℝ) (b Mdep : ℕ) (n0 : ℤ)
    (z : Fin d → ℤ) (K ι : ℕ) (x : Vec d) (ω : ℤ → ShellField d) : Prop :=
  (1 - δ) * ((K : ℝ) - 2) ≤ goodCount M γ q Λ ε₂ b Mdep n0 z K ι x ω

open Classical in
/-- `P ∈ E_good`: `P` lies in `E^ι_good` for at least `M_b/2` of the shifts `0 ≤ ι < M_b`, for the
leaf `P` with centre `x`. The set `E_bad` consists of the other leaves. -/
@[expose] def IsGoodLeaf (M : ABKModel d) (γ q Λ ε₂ δ : ℝ) (b Mdep : ℕ) (n0 : ℤ) (z : Fin d → ℤ)
    (K : ℕ) (x : Vec d) (ω : ℤ → ShellField d) : Prop :=
  ((Mdep + b + 2 : ℕ) : ℝ) / 2 ≤
    {ι ∈ Finset.range (Mdep + b + 2) | IsGoodForShift M γ q Λ ε₂ δ b Mdep n0 z K ι x ω}.card

/-- `l'^ι_j - M = l^ι_{j+1}`. -/
theorem innerScale_sub (n0 : ℤ) (b Mdep ι j : ℕ) :
    innerScale n0 b (Mdep + b + 2) ι j - Mdep = outerScale n0 (Mdep + b + 2) ι (j + 1) := by
  simp only [innerScale, outerScale]
  push_cast
  ring

/-- `l'^ι_j + 2 + b = l^ι_j`. -/
theorem innerScale_add (n0 : ℤ) (b Mb ι j : ℕ) :
    innerScale n0 b Mb ι j + 2 + b = outerScale n0 Mb ι j := by
  rw [innerScale]
  ring

/-- The scales `l^ι_j` decrease in `j`. -/
theorem outerScale_anti (n0 : ℤ) (Mb ι : ℕ) : Antitone (outerScale n0 Mb ι) := fun i j h ↦ by
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) (Int.natCast_nonneg Mb)
  simp only [outerScale]
  linarith only [this]

/-- `l^ι_j ≤ -n₀`. -/
theorem outerScale_le (n0 : ℤ) (Mb ι j : ℕ) : outerScale n0 Mb ι j ≤ -n0 := by
  have := outerScale_anti n0 Mb ι j.zero_le
  simp only [outerScale, Nat.cast_zero, zero_mul] at this ⊢
  lia

/-- `l^ι_j ≤ l'^ι_i` for `i < j`. -/
theorem outerScale_le_innerScale (n0 : ℤ) (b Mdep ι : ℕ) {i j : ℕ} (h : i < j) :
    outerScale n0 (Mdep + b + 2) ι j ≤ innerScale n0 b (Mdep + b + 2) ι i := by
  have := outerScale_anti n0 (Mdep + b + 2) ι (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, ← innerScale_sub] at this
  lia

/-- `ϖ ≥ 0`. -/
theorem decayExponent_nonneg (d : ℕ) {Λ q : ℝ} (hΛ : 0 ≤ Λ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ decayExponent d Λ q :=
  mul_nonneg (mul_nonneg (by positivity) hq.1.le) (sub_nonneg.2 hq.2.le)

end ScalarMultifractal.WeightedRecursion
