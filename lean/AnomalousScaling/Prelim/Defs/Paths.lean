module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Error

/-!
# Paths with marked scales and the count of bad scales

AZ `sections/05-preliminaries.tex:213-222`: the centres `x_l` of a path with marked scales `𝒯`, the
cubes `U_l(x)`, the errors `e_l(x;m)` and the count `𝒳`. The effective diffusivities `σ̄_l` enter as
variables.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- `x_l`: each coordinate of `x` rounded to a nearest multiple of `3^{t+1}`, halves up, where `t`
is the largest element of `𝒯` with `t + 2 ≤ l`; `x_l = x` if there is none. -/
@[expose] noncomputable def pathCentre (T : Finset ℤ) (l : ℤ) (x : Vec d) : Vec d :=
  if h : (T.filter fun t ↦ t + 2 ≤ l).Nonempty then
    fun i ↦ (3 : ℝ) ^ ((T.filter fun t ↦ t + 2 ≤ l).max' h + 1) *
      (⌊x i / (3 : ℝ) ^ ((T.filter fun t ↦ t + 2 ≤ l).max' h + 1) + 1 / 2⌋ : ℝ)
  else x

/-- Without marked scales the centre does not move: `U_l(x) = x + □_l`. -/
@[simp] theorem pathCentre_empty (l : ℤ) (x : Vec d) : pathCentre ∅ l x = x := by
  simp [pathCentre]

/-- The centre moves by at most `3^{l-1}/2` in each coordinate. -/
theorem abs_pathCentre_sub_le (T : Finset ℤ) (l : ℤ) (x : Vec d) (i : Fin d) :
    |pathCentre T l x i - x i| ≤ (3 : ℝ) ^ (l - 1) / 2 := by
  unfold pathCentre
  split_ifs with h
  · set t := (T.filter fun t ↦ t + 2 ≤ l).max' h with ht
    have htl : t + 1 ≤ l - 1 := by
      have := (Finset.mem_filter.1 ((T.filter fun t ↦ t + 2 ≤ l).max'_mem h)).2
      lia
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (t + 1) := zpow_pos three_pos _
    have hround : ∀ q : ℝ, |(⌊q + 1 / 2⌋ : ℝ) - q| ≤ 1 / 2 := fun q ↦ by
      have h1 := Int.floor_le (q + 1 / 2)
      have h2 := Int.lt_floor_add_one (q + 1 / 2)
      rw [abs_le]
      constructor <;> linarith only [h1, h2]
    have key : (3 : ℝ) ^ (t + 1) * (⌊x i / (3 : ℝ) ^ (t + 1) + 1 / 2⌋ : ℝ) - x i =
        (3 : ℝ) ^ (t + 1) *
          ((⌊x i / (3 : ℝ) ^ (t + 1) + 1 / 2⌋ : ℝ) - x i / (3 : ℝ) ^ (t + 1)) := by
      rw [mul_sub, mul_div_cancel₀ _ h3.ne']
    rw [key, abs_mul, abs_of_pos h3]
    refine (mul_le_mul (zpow_le_zpow_right₀ (by norm_num) htl) (hround _) (abs_nonneg _)
      (zpow_nonneg (by norm_num) _)).trans_eq ?_
    ring
  · rw [sub_self, abs_zero]
    positivity

/-- `e_l(x;m) = ℰ_{1/32}(R U_l(x); a_m - (k_m - k_l)_{R U_l(x)}, σ̄_l)`, with `U_l(x) = x_l + □_l`
(`R = I` in `05:215`). Since `a_m = ν I + k_m`, `k_m - k_l = a_m - a_l`. -/
@[expose] noncomputable def pathError [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ) (R : Mat d)
    (ω : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) (x : Vec d) (l m : ℤ) : ℝ :=
  homogErrorS (1 / 32) R (pathCentre T l x) l
    (fun y ↦ coeffField ν m ω y -
      volumeAverageMat (rotCube R (pathCentre T l x) l)
        (fun z ↦ coeffField ν m ω z - coeffField ν l ω z))
    (σbar l)

open Classical in
/-- The count of bad scales
`𝒳 = sup_{l₀ ≤ l₁} sup_{x ∈ 3^{l₀-1}ℤ^d ∩ 𝒵} (#{l ∈ [l₀,l₁] : e_l(x;m) > ε_l} - ϑ(l₁-l₀+1))_+`. -/
@[expose] noncomputable def badScaleCount [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (R : Mat d) (ω : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) (l₁ m : ℤ)
    (Z : Set (Vec d)) (ϑ : ℝ) (ε : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (l₀ : ℤ) (_ : l₀ ≤ l₁) (z : Fin d → ℤ)
    (_ : ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (z i : ℝ)) ∈ Z),
    ENNReal.ofReal
      ((((Finset.Icc l₀ l₁).filter fun l ↦
          ε l < pathError ν σbar T R ω ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (z i : ℝ)) l m).card : ℝ) -
        ϑ * ((l₁ : ℝ) - l₀ + 1))

end AnomalousScaling
