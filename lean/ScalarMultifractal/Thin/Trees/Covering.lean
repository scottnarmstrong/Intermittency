module

public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Partition.Scales
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Levels.Upper.HeavyCells

/-! # Covering (Lemma 9.10)

Source: `sections/09-thin.tex:116-122`. The compact subcubes of `A_*` exhaust it. For one of them the
cells which meet it are cells of `A_*`, so the sums of `μ(Q)^q` have the rate `T̲(q; μ, A_*)`, and the
covering by the cells of large mass (`dims_le_of_sum_rpow_le`) bounds the dimensions. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField MatrixChaos
open ScalarMultifractal.Oscillation.Recursion ScalarMultifractal.Levels.Upper
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ}

/-- The compact cubes which exhaust `A_*`. -/
private def centralBall (d ι : ℕ) : Set (Vec d) :=
  Metric.closedBall 0 ((3 : ℝ) ^ (-2 : ℤ) / 2 - 1 / ((ι : ℝ) + 19))

/-- For `τ < T̲(q; μ, A_*)` the dimensions are at most `q t - τ`. -/
private theorem dims_le_of_lt_lowerRate {μ : Measure (Vec d)}
    (hnull : ∀ (n : ℤ) (y : Fin d → ℤ), μ (frontier (cube (latticePt n y) n)) = 0) {q : ℝ} (hq : 0 < q)
    {τ : ℝ} (h : ∀ᶠ N : ℕ in atTop, ∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), μ Q ^ q ≤
      (3 : ℝ≥0∞) ^ (-((N + 2 : ℕ) : ℝ) * τ)) (t : ℝ) :
    hausdorffDim {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim μ x ≤ t} ≤ ((q * t - τ : ℝ) : EReal) ∧
      packingDim {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim μ x ≤ t} ≤ ((q * t - τ : ℝ) : EReal) := by
  classical
  have h0 : latticePt (-2) (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have hsubA (ι : ℕ) : centralBall d ι ⊆ cube 0 (-2) := by
    rw [Dimension.cube_eq_ball]
    have : (0 : ℝ) < 1 / ((ι : ℝ) + 19) := by positivity
    exact Metric.closedBall_subset_ball (by linarith)
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := by
    rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball (by norm_num)
  have key (ι : ℕ) : hausdorffDim {x | x ∈ centralBall d ι ∧ lowerLocalDim μ x ≤ t} ≤ ((q * t - τ : ℝ) : EReal) ∧
      packingDim {x | x ∈ centralBall d ι ∧ upperLocalDim μ x ≤ t} ≤ ((q * t - τ : ℝ) : EReal) := by
    refine dims_le_of_sum_rpow_le (S := centralBall d ι) ((hsubA (ι + 1)).trans hAD) hnull
      (δ := 1 / ((ι : ℝ) + 19) - 1 / ((ι : ℝ) + 20))
      (sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (by linarith))) (fun x hx ↦ ?_) hq
      (fun ε hε ↦ ?_) t
    · refine Metric.closedBall_subset_closedBall' ?_
      have h := Metric.mem_closedBall.1 hx
      push_cast
      rw [show (ι : ℝ) + 1 + 19 = ι + 20 by ring]
      linarith
    · filter_upwards [(tendsto_sub_atTop_nat 2).eventually h, eventually_ge_atTop 2] with N hN hN2
      have e : N - 2 + 2 = N := Nat.sub_add_cancel hN2
      have e' : -(((N - 2 : ℕ) : ℤ) + 2) = -(N : ℤ) := by omega
      simp only [e, e'] at hN
      calc _ = ∑ Q ∈ (finite_cellsNear N (centralBall d (ι + 1))).toFinset.image
              fun y ↦ cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)), μ Q ^ q :=
            (Finset.sum_image fun _ _ _ _ h ↦ Cells.cube_latticePt_injective _ h).symm
        _ ≤ ∑ Q ∈ cubeCells (d := d) 0 (-2) (-(N : ℤ)) (by omega), μ Q ^ q := by
            refine Finset.sum_le_sum_of_subset fun Q hQ ↦ ?_
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hQ
            obtain ⟨-, x, hx, hxK⟩ := (Set.Finite.mem_toFinset _).1 hy
            refine Cells.mem_cubeCells_iff_subset.2 ⟨y, rfl, Cells.cube_subset_of_mem (by omega) ?_ hx⟩
            rw [h0]
            exact hsubA _ hxK
        _ ≤ _ := hN.trans (by
            rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
            refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : 0 ≤ (N : ℝ) * ε := by positivity
            linarith)
  have hsub (p : Vec d → Prop) : {x | x ∈ cube (0 : Vec d) (-2) ∧ p x} ⊆ ⋃ ι, {x | x ∈ centralBall d ι ∧ p x} := by
    intro x hx
    have hx1 := hx.1
    rw [Dimension.cube_eq_ball, Metric.mem_ball] at hx1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx1)
    refine Set.mem_iUnion.2 ⟨n, Metric.mem_closedBall.2 ?_, hx.2⟩
    have : 1 / ((n : ℝ) + 19) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  constructor
  · refine (hausdorffDim_mono (hsub _)).trans ?_
    rw [hausdorffDim_iUnion]
    exact iSup_le fun ι ↦ (key ι).1
  · refine (packingDim_mono (hsub _)).trans ?_
    rw [packingDim_iUnion]
    exact iSup_le fun ι ↦ (key ι).2

/-- Lemma 9.10 (covering, `09-thin.tex:116–122`), deterministic. Let `μ` be a finite Borel measure on `D̄`
which vanishes on the faces of all cells, `q ∈ (0, 1]` and `T_* = T̲(q; μ, A_*)`. For every `t ∈ ℝ`,
`dim_H {x ∈ A_* : dim_loc(μ, x) ≤ t}` and `dim_P {x ∈ A_* : Dim_loc(μ, x) ≤ t}` are at most `qt − T_*` (in
`EReal`). -/
theorem covering_partition (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ], μ (closure (cube 0 0))ᶜ = 0 →
      (∀ (n : ℤ) (y : Fin d → ℤ), μ (frontier (cube (latticePt n y) n)) = 0) →
      ∀ q : ℝ, ∀ hq : 0 < q, q ≤ 1 →
      let Tstar : EReal := liminf (fun N : ℕ ↦ partitionExponent μ q
        (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
        (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
      ∀ t : ℝ,
        hausdorffDim {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim μ x ≤ t} ≤
          ((q * t : ℝ) : EReal) - Tstar ∧
        packingDim {x | x ∈ cube (0 : Vec d) (-2) ∧ upperLocalDim μ x ≤ t} ≤
          ((q * t : ℝ) : EReal) - Tstar := by
  have : NeZero d := ⟨by omega⟩
  intro μ _ _ hnull q hq _ Tstar t
  have key (τ : ℝ) (hτ : (τ : EReal) < Tstar) := dims_le_of_lt_lowerRate hnull hq (τ := τ)
    ((eventually_lt_of_lt_liminf hτ).mono fun N hN ↦
      (le_partitionExponent_iff μ _ (by omega) hq.ne' _ _ τ).1 hN.le) t
  have fin {D : EReal} (h : ∀ τ : ℝ, (τ : EReal) < Tstar → D ≤ ((q * t - τ : ℝ) : EReal)) :
      D ≤ ((q * t : ℝ) : EReal) - Tstar := by
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    have h1 : ((q * t - z : ℝ) : EReal) < Tstar := by
      rw [EReal.coe_sub]
      apply (EReal.sub_lt_iff (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2
      exact (add_comm (z : EReal) Tstar) ▸
        (EReal.sub_lt_iff (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).1 hz
    simpa using h _ h1
  exact ⟨fin fun τ hτ ↦ (key τ hτ).1, fin fun τ hτ ↦ (key τ hτ).2⟩

end ScalarMultifractal
