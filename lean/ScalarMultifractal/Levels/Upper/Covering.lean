module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.Convex.Continuous
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.ExactDimension.Restriction
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Levels.Upper.HeavyCells
import ScalarMultifractal.Levels.Upper.RateCompact

/-!
# Covering (Lemma 7.2)

`sections/07-levels.tex:26-32`. The bounds of Lemma 7.1 hold on one event for a countable exhaustion of `D` by compact sets, a
countable dense set of orders and `ε = 1/(n+1)`. There `dims_le_of_sum_rpow_le` bounds the dimensions of the level sets for
these orders, and the continuity of `T` gives all orders.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal

namespace ScalarMultifractal.Levels.Upper

variable {d : ℕ}

/-- The orders: the rational ones and the endpoints. -/
private def orders (a b : ℝ) : Set ℝ := {a, b} ∪ Set.range ((↑) : ℚ → ℝ)

/-- A bound for the orders in `orders p q` holds for all the orders of `[p, q]`, by continuity. -/
private theorem le_of_orders {p q : ℝ} {T : ℝ → ℝ} (hT : ContinuousOn T (Set.Ioo p q)) {D : EReal} {t : ℝ}
    (h : ∀ b ∈ orders p q, b ∈ Set.Icc p q → D ≤ ((b * t - T b : ℝ) : EReal)) {b : ℝ} (hb : b ∈ Set.Icc p q) :
    D ≤ ((b * t - T b : ℝ) : EReal) := by
  rcases hb.1.eq_or_lt with rfl | h1
  · exact h _ (.inl (.inl rfl)) hb
  rcases hb.2.eq_or_lt with rfl | h2
  · exact h _ (.inl (.inr rfl)) hb
  have hc : ContinuousAt (fun b ↦ ((b * t - T b : ℝ) : EReal)) b :=
    continuous_coe_real_ereal.continuousAt.comp
      ((continuousAt_id.mul_const t).sub (hT.continuousAt (Ioo_mem_nhds h1 h2)))
  refine ge_of_tendsto_of_frequently hc (((mem_closure_iff_frequently.1 (Rat.denseRange_cast b)).and_eventually
    (Ioo_mem_nhds h1 h2)).mono fun c hc ↦ h c (.inr hc.1) (Set.Ioo_subset_Icc_self hc.2))

/-- The compact sets which exhaust `D`. -/
private def ball' (d ι : ℕ) : Set (Vec d) := Metric.closedBall 0 (1 / 2 - 1 / ((ι : ℝ) + 3))

private theorem ball'_subset (ι : ℕ) : ball' d ι ⊆ cube 0 0 := by
  rw [Dimension.cube_eq_ball, zpow_zero]
  have : (0 : ℝ) < 1 / ((ι : ℝ) + 3) := by positivity
  exact Metric.closedBall_subset_ball (by linarith)

private theorem exists_mem_ball' {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) : ∃ ι, x ∈ ball' d ι := by
  rw [Dimension.cube_eq_ball, zpow_zero, Metric.mem_ball] at hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  refine ⟨n, Metric.mem_closedBall.2 ?_⟩
  have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    gcongr
    norm_num
  linarith

private theorem exists_closedBall_subset_ball' (ι : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball' d ι, Metric.closedBall x δ ⊆ ball' d (ι + 1) := by
  refine ⟨1 / ((ι : ℝ) + 3) - 1 / ((ι : ℝ) + 4), sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (by linarith)), fun x hx ↦ ?_⟩
  refine Metric.closedBall_subset_closedBall' ?_
  have h := Metric.mem_closedBall.1 hx
  push_cast
  rw [show (ι : ℝ) + 1 + 3 = ι + 4 by ring]
  linarith

/-- The dimensions of the level sets in `V ⊆ D`, for one realization. -/
private theorem dims_le {μ : Measure (Vec d)} (hnull : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0)
    {b τ : ℝ} (hb : 0 < b) (h : ∀ ι n : ℕ, ∀ᶠ N : ℕ in atTop, ∑ y ∈ (finite_cellsNear N (ball' d ι)).toFinset,
      μ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ b ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (τ - 1 / ((n : ℝ) + 1))))))
    {V : Set (Vec d)} (hV : V ⊆ cube 0 0) (t : ℝ) :
    hausdorffDim {x | x ∈ V ∧ lowerLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) ∧
      packingDim {x | x ∈ V ∧ upperLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) := by
  have key (ι : ℕ) : hausdorffDim {x | x ∈ ball' d ι ∧ lowerLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) ∧
      packingDim {x | x ∈ ball' d ι ∧ upperLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) := by
    obtain ⟨δ, hδ, hS⟩ := exists_closedBall_subset_ball' (d := d) ι
    refine dims_le_of_sum_rpow_le (S := ball' d ι) (ball'_subset (ι + 1)) hnull hδ hS hb (τ := τ) (fun ε hε ↦ ?_) t
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine (h (ι + 1) n).mono fun N hN ↦ hN.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have hsub (p : Vec d → Prop) : {x | x ∈ V ∧ p x} ⊆ ⋃ ι, {x | x ∈ ball' d ι ∧ p x} := fun x hx ↦ by
    obtain ⟨ι, hι⟩ := exists_mem_ball' (hV hx.1)
    exact Set.mem_iUnion.2 ⟨ι, hι, hx.2⟩
  constructor
  · refine (hausdorffDim_mono (hsub _)).trans ?_
    rw [hausdorffDim_iUnion]
    exact iSup_le fun ι ↦ (key ι).1
  · refine (packingDim_mono (hsub _)).trans ?_
    rw [packingDim_iUnion]
    exact iSup_le fun ι ↦ (key ι).2

/-- A dimension which is at most `b t - T(b)` for every `b ∈ [q₀, q₁]` is at most the infimum. -/
private theorem packingDim_le_iInf {G : Set (Vec d)} {q0 q1 : ℝ} (hq : q0 ≤ q1) {f : ℝ → ℝ}
    (h : ∀ b ∈ Set.Icc q0 q1, packingDim G ≤ (f b : EReal)) : packingDim G ≤ ((⨅ b : Set.Icc q0 q1, f b : ℝ) : EReal) := by
  have : Nonempty (Set.Icc q0 q1) := ⟨⟨q0, le_rfl, hq⟩⟩
  rcases G.eq_empty_or_nonempty with rfl | hG
  · refine (packingDim_mono (Set.empty_subset (⋃ i : Empty, i.elim))).trans ?_
    rw [packingDim_iUnion]
    simp
  have h0 := packingDim_nonneg hG
  have h1 := h q0 ⟨le_rfl, hq⟩
  lift packingDim G to ℝ using ⟨(h1.trans_lt (EReal.coe_lt_top _)).ne, (EReal.bot_lt_zero.trans_le h0).ne'⟩ with r
  exact EReal.coe_le_coe_iff.2 (le_ciInf fun b ↦ EReal.coe_le_coe_iff.1 (h b b.2))

end ScalarMultifractal.Levels.Upper

namespace ScalarMultifractal

noncomputable section

open Levels.Upper

/-- **Lemma 7.2 (covering).** `γ₀` as in Lemma 7.1 (data, `p₀`, `P`). Almost surely, for every `μ ∈ {τ} ∪ {μ_ξ}`, every open
`V ⊆ D`, every `t ∈ ℝ` and every `b ∈ [p₀/2, P/2]`, `dim_H {x ∈ V : dim_loc(μ, x) ≤ t} ≤ bt − T(b)` and
`dim_P {x ∈ V : Dim_loc(μ, x) ≤ t} ≤ bt − T(b)`; in particular, for `1/2 < q₀ < 1 < q₁` in the pressure window and
`F(t) = inf_{b ∈ [q₀, q₁]} (bt − T(b))`, `dim_H E_μ(t; V) ≤ dim_P E_μ(t; V) ≤ F(t)` for every `t`. -/
theorem covering_levels (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 → ∀ t : ℝ, ∀ b ∈ Set.Icc (p0 / 2) (P / 2),
              hausdorffDim {x | x ∈ V ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
                ((b * t - T b : ℝ) : EReal) ∧
              packingDim {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
                ((b * t - T b : ℝ) : EReal)) ∧
          ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 → p0 / 2 ≤ q0 → q1 ≤ P / 2 →
            let F : ℝ → ℝ := fun t ↦ ⨅ b : Set.Icc q0 q1, ((b : ℝ) * t - T b)
            ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            ∀ (V : Set (Vec d)) (hV : IsOpen V), V ⊆ cube 0 0 → ∀ t : ℝ,
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ≤
                packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ≤ (F t : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP2
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ae_sum_energyMeasureOf_le d hd cstar hcstar κ hκ p0 P hp0 hp02 hP2
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨ξe, hval, hconv, H₁⟩ := H₁ γ hγ hle.1 M hM hrot
  refine ⟨ξe, hval, ?_⟩
  intro T μ hμ
  have hT : ContinuousOn T (Set.Ioo (p0 / 2) (P / 2)) := by
    have h1 : ContinuousOn ξe (Set.Ioo p0 P) := by
      have := hconv.continuousOn_interior
      rwa [interior_Icc] at this
    have h2 : ContinuousOn (fun b ↦ ξe (2 * b)) (Set.Ioo (p0 / 2) (P / 2)) :=
      h1.comp (by fun_prop) fun b hb ↦ ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact (by fun_prop : ContinuousOn (fun b : ℝ ↦ (d : ℝ) * (b - 1)) _).sub
      (h2.sub (by fun_prop : ContinuousOn (fun b : ℝ ↦ γ * b) _))
  have hcount : (orders (p0 / 2) (P / 2) ∩ Set.Icc (p0 / 2) (P / 2)).Countable :=
    ((Set.toFinite _).countable.union (Set.countable_range _)).mono Set.inter_subset_left
  have key : ∀ᵐ ω ∂M.P.toMeasure, ∀ b ∈ orders (p0 / 2) (P / 2) ∩ Set.Icc (p0 / 2) (P / 2), ∀ ι n : ℕ,
      ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ᶠ N : ℕ in atTop, ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∑ y ∈ (finite_cellsNear N (ball' d ι)).toFinset,
            energyMeasureOf s (μ ω) hA (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ b ≤
              ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (T b - 1 / ((n : ℝ) + 1))))) :=
    (ae_ball_iff hcount).2 fun b hb ↦ ae_all_iff.2 fun ι ↦ ae_all_iff.2 fun n ↦
      H₁ μ hμ _ (isCompact_closedBall _ _) (ball'_subset ι) b hb.2 _ (by positivity)
  filter_upwards [key, H₂ γ hγ hle.2 M hM hrot μ hμ] with ω hω ⟨hA, hface⟩
  have main (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (V : Set (Vec d)) (hV : V ⊆ cube 0 0) (t : ℝ)
      (b : ℝ) (hb : b ∈ Set.Icc (p0 / 2) (P / 2)) := by
    have h (b : ℝ) (hb : b ∈ orders (p0 / 2) (P / 2)) (hb' : b ∈ Set.Icc (p0 / 2) (P / 2)) :=
      dims_le (hface s).2.1 (τ := T b) (by linarith [hb'.1]) (fun ι n ↦ (hω b ⟨hb, hb'⟩ ι n hA).mono fun N hN ↦ hN s) hV t
    exact And.intro (le_of_orders hT (fun b hb hb' ↦ (h b hb hb').1) hb) (le_of_orders hT (fun b hb hb' ↦ (h b hb hb').2) hb)
  refine ⟨hA, fun s V _ hV t b hb ↦ main s V hV t b hb, ?_⟩
  intro q0 q1 _ hq01 hq11 hq0 hq1 F s V hV hVD t
  refine ⟨hausdorffDim_le_packingDim _, packingDim_le_iInf (f := fun b ↦ b * t - T b) (by linarith) fun b hb ↦ ?_⟩
  exact (packingDim_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ ⟨hx.1, hx.2.2.le⟩)).trans
    (main s V hVD t b ⟨hq0.trans hb.1, hb.2.trans hq1⟩).2

end

end ScalarMultifractal
