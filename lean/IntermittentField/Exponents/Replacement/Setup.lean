module

public import IntermittentField.Exponents.Replacement.Identity
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The geometry of Lemma 8.3

The annulus `𝒜`, the index set of the cubes `𝒯`, and the cutoff `η` of the proof of Lemma 8.3
(`sections/08-exponents.tex:100–131`). Cubes `x + □_i` are centred at `x`, of side `3^i`; the cutoff is a
smooth bump of the sup-norm balls, equal to `1` on `|x - x₀|_∞ ≤ (5/4) 3^i` and supported in
`|x - x₀|_∞ ≤ (7/4) 3^i`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The annulus `𝒜 = {x : 9/10 · 3^i < |x - x₀|_∞ < 21/10 · 3^i}` of Lemma 8.3. -/
@[expose] def exreplAnnulus (x₀ : Vec d) (i : ℤ) : Set (Vec d) :=
  {x | 9 / 10 * (3 : ℝ) ^ i < ‖x - x₀‖ ∧ ‖x - x₀‖ < 21 / 10 * (3 : ℝ) ^ i}

/-- The indices `k ∈ ℤ^d` with `27 ≤ |k|_∞ ≤ 54` of the cubes of the family `𝒯`. -/
@[expose] def exreplIdx (d : ℕ) : Set (Fin d → ℤ) :=
  {k | 27 ≤ ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ∧ ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ≤ 54}

/-- The centre `x₀ + 3^{i-3} k` of the cube of `𝒯` of index `k`; it has scale `i - 2`. -/
@[expose] noncomputable def exreplCentre (x₀ : Vec d) (i : ℤ) (k : Fin d → ℤ) : Vec d :=
  x₀ + (3 : ℝ) ^ (i - 3) • (fun a ↦ (k a : ℝ) : Vec d)

/-- The bump of Lemma 8.3: `1` on `|x - x₀|_∞ ≤ (5/4) 3^i`, supported in `|x - x₀|_∞ ≤ (7/4) 3^i`. -/
@[expose] noncomputable def exreplBump (x₀ : Vec d) (i : ℤ) : ContDiffBump x₀ :=
  ⟨5 / 4 * (3 : ℝ) ^ i, 7 / 4 * (3 : ℝ) ^ i, by positivity,
    by have := zpow_pos (three_pos : (0 : ℝ) < 3) i; linarith⟩

/-- The cutoff `η(x) = ∏_a χ(3^{-i} (x - x₀)_a)` of Lemma 8.3, as a bump of sup-norm balls. -/
@[expose] noncomputable def exreplCutoff (x₀ : Vec d) (i : ℤ) : Vec d → ℝ := exreplBump x₀ i

/-- `𝒜` is open. -/
theorem isOpen_exreplAnnulus (x₀ : Vec d) (i : ℤ) : IsOpen (exreplAnnulus x₀ i) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- `𝒜` lies in the cube `x₀ + □_{i+2}`. -/
theorem exreplAnnulus_subset (x₀ : Vec d) (i : ℤ) : exreplAnnulus x₀ i ⊆ cube x₀ (i + 2) := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have := zpow_pos (three_pos : (0 : ℝ) < 3) i
  norm_num
  linarith [hx.2]

/-- The cutoff is smooth. -/
theorem exreplCutoff_contDiff (x₀ : Vec d) (i : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (exreplCutoff x₀ i) :=
  (exreplBump x₀ i).contDiff

/-- The cutoff has compact support. -/
theorem exreplCutoff_hasCompactSupport (x₀ : Vec d) (i : ℤ) : HasCompactSupport (exreplCutoff x₀ i) :=
  (exreplBump x₀ i).hasCompactSupport

/-- The cutoff takes values in `[0, 1]`. -/
theorem exreplCutoff_mem_Icc (x₀ : Vec d) (i : ℤ) (x : Vec d) :
    exreplCutoff x₀ i x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(exreplBump x₀ i).nonneg, (exreplBump x₀ i).le_one⟩

/-- The support of the cutoff lies in `x₀ + □_{i+2}`. -/
theorem tsupport_exreplCutoff_subset (x₀ : Vec d) (i : ℤ) :
    tsupport (exreplCutoff x₀ i) ⊆ cube x₀ (i + 2) := by
  intro x hx
  rw [exreplCutoff, (exreplBump x₀ i).tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
  rw [mem_cube_iff_norm_sub_lt, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have := zpow_pos (three_pos : (0 : ℝ) < 3) i
  have h7 : ‖x - x₀‖ ≤ 7 / 4 * (3 : ℝ) ^ i := hx
  norm_num
  linarith

/-- The cutoff equals `1` on the open sup-norm ball of radius `(5/4) 3^i`, which contains `x₀ + □_i`. -/
theorem exreplCutoff_eq_one (x₀ : Vec d) (i : ℤ) {x : Vec d}
    (hx : x ∈ Metric.ball x₀ (5 / 4 * (3 : ℝ) ^ i)) : exreplCutoff x₀ i x = 1 :=
  (exreplBump x₀ i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

/-- The cube `x₀ + □_i` lies in the ball where the cutoff is `1`. -/
theorem cube_subset_ball (x₀ : Vec d) (i : ℤ) :
    cube x₀ i ⊆ Metric.ball x₀ (5 / 4 * (3 : ℝ) ^ i) := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  have := zpow_pos (three_pos : (0 : ℝ) < 3) i
  linarith

/-- The gradient of the cutoff is supported in `𝒜`. -/
theorem exreplGrad_cutoff_eq_zero (x₀ : Vec d) (i : ℤ) {x : Vec d}
    (hx : x ∉ exreplAnnulus x₀ i) : exreplGrad (exreplCutoff x₀ i) x = 0 := by
  have h3 := zpow_pos (three_pos : (0 : ℝ) < 3) i
  by_cases h : ‖x - x₀‖ ≤ 9 / 10 * (3 : ℝ) ^ i
  · exact exreplGrad_eq_zero Metric.isOpen_ball (fun y hy ↦ exreplCutoff_eq_one x₀ i hy)
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  · have h2 : 21 / 10 * (3 : ℝ) ^ i ≤ ‖x - x₀‖ := by
      by_contra h'
      exact hx ⟨not_le.1 h, not_le.1 h'⟩
    have hx' : x ∉ tsupport (exreplCutoff x₀ i) := by
      rw [exreplCutoff, (exreplBump x₀ i).tsupport_eq, Metric.mem_closedBall, dist_eq_norm]
      change ¬ ‖x - x₀‖ ≤ 7 / 4 * (3 : ℝ) ^ i
      linarith
    have : exreplCutoff x₀ i =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    funext j
    simp [exreplGrad, this.fderiv_eq]

end IntermittentField
