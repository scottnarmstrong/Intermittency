module

public import AnomalousScaling.Weighted.Defs.Decomposition
import AnomalousScaling.Weighted.Tree.ConditionalSum
import AnomalousScaling.Weighted.Tree.Selection
import Mathlib.Algebra.BigOperators.Option

/-!
# Distinct free and branch budgets for the affine term

In the good-shell part of the affine estimate, the free term uses the
robust conditional bound while the selected branches use the tree induction
(AZ, `sections/08-weighted.tex:609–615`).
-/

public section

open MeasureTheory AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω Atom : Type*} {m g selectors multipliers : MeasurableSpace Ω}
  {μ : @Measure Ω m} [IsFiniteMeasure μ]

/-- The good-shell affine moment retains separate coefficients for the free term and the branches. -/
theorem tree_split_affine_at_child_of_one_le [Countable Atom] (hg : g ≤ m) (hsel : selectors ≤ g)
    (hmul : multipliers ≤ m) {p CX : ℝ} (hp : 1 ≤ p)
    {ρ : ℕ → ℝ≥0∞} {ς t : ℝ≥0∞} {Qbar : Fin 3 → ℝ≥0∞}
    {cnt S : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}
    {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ k, ChildDecomposition μ selectors multipliers cnt err D aStar (Y k))
    (hS : AEMeasurable S μ) (heval : ∀ i : PureIndex Atom, Measurable[m] (i.eval cnt err))
    (k : Fin 3) {Kfree Kbranch : Ω → ℝ≥0∞}
    (hfree : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (E k).free η ^ p * S η | g] ω ^ (1 / p) ≤
      Kfree ω * μ⁻[fun η ↦ (E k).free η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hbranch : ∀ b (i : PureIndex Atom), i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ᵐ ω ∂μ,
        μ⁻[fun η ↦ ((E k).mult b η * i.eval cnt err η) ^ p * S η | g] ω ^ (1 / p) ≤
          Kbranch ω * i.profile CX ρ * μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hQ : Qbar k * t ≠ ∞) (hQt : Qbar k * t ≠ 0) (hς : ς ≠ ∞)
    (hzero : ς = 0 → ∀ᵐ ω ∂μ, ∑ b, (E k).selectedProfile CX ρ b ω *
        μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ = 0) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y k η ^ p * S η | g] ω ^ (1 / p) ≤
      (Kfree ω + Kbranch ω * ς) * (Qbar k * t) * childSize μ g p CX ρ ς t Qbar E ω ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  let L := E k
  let F : Option (Fin L.branches) → Ω → ℝ≥0∞
    | none => fun η ↦ L.free η ^ p * S η
    | some b => fun η ↦ (L.mult b η * (L.index b η).eval cnt err η) ^ p * S η
  have : Countable (PureIndex Atom) :=
    Function.Injective.countable (f := fun i : PureIndex Atom ↦ (i.rate, i.factors))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rfl
  have hm (b : Fin L.branches) : Measurable[m] (L.mult b) :=
    (L.measurable_mult b).mono hmul le_rfl
  have hI (b : Fin L.branches) (i : PureIndex Atom) :
      MeasurableSet[g] {ω | L.index b ω = i} := hsel _ (L.measurableSet_index b i)
  have hF (a : Option (Fin L.branches)) : AEMeasurable (F a) μ := by
    cases a with
    | none => exact (((L.measurable_free.mono hmul le_rfl).pow_const p).aemeasurable).mul hS
    | some b =>
      have hY : Measurable[m] (fun η ↦ (L.index b η).eval cnt err η) := by
        intro s hs
        have hpre : (fun η ↦ (L.index b η).eval cnt err η) ⁻¹' s =
            ⋃ i, {η | L.index b η = i} ∩ (i.eval cnt err) ⁻¹' s := by
          ext η
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨i, e, h⟩ ↦ e.symm ▸ h⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun i ↦ (hg _ (hI b i)).inter (heval i hs)
      exact (((hm b).mul hY).pow_const p).aemeasurable.mul hS
  have hpow (x s : ℝ≥0∞) : (x ^ p * s) ^ (1 / p) = x * s ^ (1 / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr, one_div, ENNReal.rpow_rpow_inv hp0.ne']
  let s := (Finset.univ : Finset (Fin L.branches)).insertNone
  have hdom : ∀ᵐ ω ∂μ, (Y k ω ^ p * S ω) ^ (1 / p) ≤
      ∑ a ∈ s, F a ω ^ (1 / p) := by
    filter_upwards [L.dominates] with ω h
    rw [show s = Finset.insertNone Finset.univ from rfl, Finset.sum_insertNone]
    simp only [F, hpow]
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_left h _
  have hsum := tree_condLExp_rpow_le_of_le_sum_of_one_le hp hg s (fun a _ ↦ hF a) hdom
  have hb (b : Fin L.branches) :
      ∀ᵐ ω ∂μ, μ⁻[F (some b) | g] ω ^ (1 / p) ≤
        Kbranch ω * L.selectedProfile CX ρ b ω *
          μ⁻[fun η ↦ L.mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ := by
    have H := tree_condLExp_select hg (hI b) (F := fun i η ↦
      (L.mult b η * i.eval cnt err η) ^ p * S η)
      (fun i ↦ (((hm b).mul (heval i)).pow_const p).aemeasurable.mul hS)
    have hB (i : PureIndex Atom) :
        ∀ᵐ ω ∂μ, i.factors.length ≤ D → i.rate ≤ aStar →
          μ⁻[fun η ↦ (L.mult b η * i.eval cnt err η) ^ p * S η | g] ω ^ (1 / p) ≤
            Kbranch ω * i.profile CX ρ *
              μ⁻[fun η ↦ L.mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ := by
      by_cases h : i.factors.length ≤ D ∧ i.rate ≤ aStar
      · exact (hbranch b i h.1 h.2).mono fun _ hb _ _ ↦ hb
      · exact ae_of_all _ fun _ hd ha ↦ (h ⟨hd, ha⟩).elim
    filter_upwards [H, ae_all_iff.2 hB] with ω h hB
    change μ⁻[fun η ↦ (L.mult b η * (L.index b η).eval cnt err η) ^ p * S η | g] ω ^ (1 / p) ≤ _
    rw [h]
    exact hB (L.index b ω) (L.degree_le b ω) (L.rate_le b ω)
  let A (ω : Ω) := μ⁻[fun η ↦ L.free η ^ (4 * p) | g] ω ^ (4 * p)⁻¹
  let B (ω : Ω) := ∑ b, L.selectedProfile CX ρ b ω *
    μ⁻[fun η ↦ L.mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹
  let X := childSize μ g p CX ρ ς t Qbar E
  have hbudget (ω : Ω) :
      (A ω / (Qbar k * t)) ^ p ≤ X ω ∧ (B ω / (ς * (Qbar k * t))) ^ p ≤ X ω := by
    have H := (Finset.le_sup (f := fun a ↦ max
      ((μ⁻[fun η ↦ (E a).free η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ / (Qbar a * t)) ^ p)
      (((∑ b, (E a).selectedProfile CX ρ b ω *
        μ⁻[fun η ↦ (E a).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹) / (ς * Qbar a * t)) ^ p))
      (Finset.mem_univ k)).trans (le_max_right 1 _)
    change _ ≤ X ω at H
    exact ⟨(le_max_left _ _).trans H, by simpa only [mul_assoc] using (le_max_right _ _).trans H⟩
  have normalize {a b x : ℝ≥0∞} (hb₀ : b = 0 → a = 0) (hb₁ : b ≠ ∞)
      (h : (a / b) ^ p ≤ x) : a ≤ b * x ^ (1 / p) := by
    have H := ENNReal.rpow_le_rpow h hr
    rw [one_div, ENNReal.rpow_rpow_inv hp0.ne'] at H
    exact (ENNReal.div_mul_cancel' hb₀ (fun hb ↦ (hb₁ hb).elim)).ge.trans
      ((mul_le_mul_left H b).trans_eq (by rw [one_div, mul_comm]))
  have hBz : ∀ᵐ ω ∂μ, ς * (Qbar k * t) = 0 → B ω = 0 := by
    by_cases h : ς = 0
    · exact (hzero h).mono fun _ hz _ ↦ hz
    · exact ae_of_all _ fun _ hz ↦ ((mul_ne_zero h hQt) hz).elim
  filter_upwards [hsum, hfree, ae_all_iff.2 hb, hBz] with ω hs hU hM hz
  have hA := normalize (fun h ↦ (hQt h).elim) hQ (hbudget ω).1
  have hB := normalize hz (ENNReal.mul_ne_top hς hQ) (hbudget ω).2
  calc
    _ ≤ μ⁻[F none | g] ω ^ (1 / p) + ∑ b, μ⁻[F (some b) | g] ω ^ (1 / p) := by
      simpa only [s, Finset.sum_insertNone] using hs
    _ ≤ Kfree ω * A ω + Kbranch ω * B ω := by
      dsimp only [B]
      rw [Finset.mul_sum]
      exact add_le_add hU (Finset.sum_le_sum fun b _ ↦ by
        simpa only [mul_assoc] using hM b)
    _ ≤ _ := (add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)).trans_eq (by
      rw [add_mul, add_mul]
      congr 1 <;> ac_rfl)

/-- The order specialization of `tree_split_affine_at_child_of_one_le`. -/
theorem tree_split_affine_at_child [Countable Atom] (hg : g ≤ m) (hsel : selectors ≤ g)
    (hmul : multipliers ≤ m) {p CX : ℝ} (hp : 1 < p)
    {ρ : ℕ → ℝ≥0∞} {ς t : ℝ≥0∞} {Qbar : Fin 3 → ℝ≥0∞}
    {cnt S : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}
    {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ k, ChildDecomposition μ selectors multipliers cnt err D aStar (Y k))
    (hS : AEMeasurable S μ) (heval : ∀ i : PureIndex Atom, Measurable[m] (i.eval cnt err))
    (k : Fin 3) {Kfree Kbranch : Ω → ℝ≥0∞}
    (hfree : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ (E k).free η ^ p * S η | g] ω ^ (1 / p) ≤
      Kfree ω * μ⁻[fun η ↦ (E k).free η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hbranch : ∀ b (i : PureIndex Atom), i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ᵐ ω ∂μ,
        μ⁻[fun η ↦ ((E k).mult b η * i.eval cnt err η) ^ p * S η | g] ω ^ (1 / p) ≤
          Kbranch ω * i.profile CX ρ * μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹)
    (hQ : Qbar k * t ≠ ∞) (hQt : Qbar k * t ≠ 0) (hς : ς ≠ ∞)
    (hzero : ς = 0 → ∀ᵐ ω ∂μ, ∑ b, (E k).selectedProfile CX ρ b ω *
        μ⁻[fun η ↦ (E k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ = 0) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y k η ^ p * S η | g] ω ^ (1 / p) ≤
      (Kfree ω + Kbranch ω * ς) * (Qbar k * t) * childSize μ g p CX ρ ς t Qbar E ω ^ (1 / p) :=
  tree_split_affine_at_child_of_one_le hg hsel hmul hp.le E hS heval k hfree hbranch hQ hQt hς hzero

end AnomalousScaling.Weighted
