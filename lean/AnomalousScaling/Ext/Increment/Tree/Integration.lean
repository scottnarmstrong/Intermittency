module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Weighted.Recursion.ChildMoment
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Tree.Numerics
import AnomalousScaling.Weighted.Tree.ShellWeight
import AnomalousScaling.Weighted.TreeBottom.Estimate
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import AnomalousScaling.Weighted.Tree.Average
import AnomalousScaling.Weighted.Tree.Child
import AnomalousScaling.Weighted.Tree.Close
import AnomalousScaling.Weighted.Tree.ConditionalSum
import AnomalousScaling.Weighted.Tree.SplitAffine
import AnomalousScaling.Weighted.Tree.ZeroBudget
import AnomalousScaling.Weighted.Tree.RecursionMoments
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Radius
import AnomalousScaling.Weighted.Shells.Transfer
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integration over the tree, for a general observable

The induction of AZ Proposition `p.wt.tree` (`sections/08-weighted.tex:566–629`) uses four
properties of the observables `S^♭` and `S^{°♭}`: the one-level recursion, the domination of the
affine observable, the mean of the affine observable on the good-shell event, and the estimate at
the bottom windows. AZ Lemma `l.inc.tree` (`sections/14-increments.tex`) applies the same induction
to other observables. This file proves it for any families with these properties.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The windows of the tree of `V` have scales between `n + 2` and the scale of `V`. -/
theorem IsTreeWindow.scale_bounds {d : ℕ} {n : ℤ} {h r b : ℕ} {V w : Window d}
    (hw : IsTreeWindow n h r V w) (hV : V.scale = residueScale n h r b) :
    n + 2 ≤ w.scale ∧ w.scale ≤ V.scale := by
  obtain ⟨⟨j, _, hjb, hj⟩, _⟩ := hw.exists_scale hV
  have h1 : (0 : ℤ) ≤ j * (h : ℤ) := by positivity
  have h2 : (j : ℤ) * h ≤ b * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hjb) (by positivity)
  unfold residueScale at hj hV
  omega

/-- Hölder's inequality for the free factor of a child, given the conditional mean of `A` on an
event. -/
private theorem tree_free_condLExp_le {Ω : Type*} {g m : MeasurableSpace Ω} (hg : g ≤ m)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) {U A : Ω → ℝ≥0∞} {G : Set Ω}
    {R : ℝ≥0∞} (hUm : AEMeasurable U μ)
    (H : ∀ᵐ ω ∂μ, μ⁻[G.indicator fun η ↦ U η ^ p * A η | g] ω ≤ R * μ⁻[fun η ↦ U η ^ p | g] ω) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ U η ^ p * G.indicator A η | g] ω ^ (1 / p) ≤
      R ^ (1 / p) * μ⁻[fun η ↦ U η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ := by
  have hstep (q : ℝ) :
      ∀ᵐ ω ∂μ, μ⁻[fun η ↦ U η ^ q | g] ω ≤
        μ⁻[fun η ↦ U η ^ (2 * q) | g] ω ^ (1 / 2 : ℝ) := by
    have H := wtCondLExp_holder hg (hUm.pow_const q) (aemeasurable_const (b := (1 : ℝ≥0∞)))
      Real.HolderConjugate.two_two
    simpa only [mul_one, ENNReal.one_rpow, condLExp_const hg μ, ← ENNReal.rpow_mul,
      mul_comm q 2] using H
  have he : (fun η ↦ U η ^ p * G.indicator A η) = G.indicator fun η ↦ U η ^ p * A η := by
    funext η
    by_cases hη : η ∈ G
    · simp only [Set.indicator_of_mem hη]
    · simp only [Set.indicator_of_notMem hη, mul_zero]
  rw [he]
  filter_upwards [H, hstep p, hstep (2 * p)] with ω hR h₁ h₂
  have h₂' := ENNReal.rpow_le_rpow h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (2 : ℝ) * (2 * p) = 4 * p by ring] at h₂'
  have H := ENNReal.rpow_le_rpow (hR.trans (mul_le_mul_right (h₁.trans h₂') _)) (one_div_pos.mpr hp).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    show (1 / 4 : ℝ) * (1 / p) = (4 * p)⁻¹ by ring] at H

/-- On the child shell event, a dominated observable is bounded by the dominating one, with the
event charged either to the fresh band or to the parent. -/
private theorem tree_dominated_child_split {d : ℕ} [NeZero d] {h : ℕ} {w : Window d}
    {top : ℤ} {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h)
    (htop : w.scale ≤ top) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h) {p : ℝ}
    (γ ν : ℝ) (σ : ℤ → ℝ) (cb : ℝ) {θ₀ θ₁ : ℝ}
    (hθ : shellRatio γ h * θ₀ ≤ θ₁ / 2) {A S : (ℤ → ShellField d) → ℝ≥0∞}
    (hAS : ∀ ω, A ω ≤ ENNReal.ofReal (chiConstant d) ^ p * S ω)
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (ω : ℤ → ShellField d) :
    let v := childWindow h w z
    let A' := fun η ↦ Y η ^ p * A η
    A' ω ≤ {η | windowShellSum γ top v η ≤ θ₁}.indicator A' ω +
      ENNReal.ofReal (chiConstant d) ^ p *
        (Y ω * childWeight ν γ σ cb θ₁ h v 1 ω) ^ p * S ω +
      {η | θ₀ < windowShellSum γ top w η}.indicator
        (fun η ↦ ENNReal.ofReal (chiConstant d) ^ p * Y η ^ p * S η) ω := by
  intro v A'
  have hAS' : A' ω ≤ ENNReal.ofReal (chiConstant d) ^ p * Y ω ^ p * S ω :=
    (mul_le_mul_right (hAS ω) (Y ω ^ p)).trans_eq (by ac_rfl)
  by_cases hv : windowShellSum γ top v ω ≤ θ₁
  · rw [Set.indicator_of_mem (s := {η | windowShellSum γ top v η ≤ θ₁}) hv]
    exact (le_self_add).trans le_self_add
  by_cases hw : θ₀ < windowShellSum γ top w ω
  · rw [Set.indicator_of_mem (s := {η | θ₀ < windowShellSum γ top w η}) hw]
    exact hAS'.trans le_add_self
  have hband : θ₁ / 2 < windowShellSum γ (v.scale + h) v ω := by
    by_contra! hband
    have hq : 0 ≤ shellRatio γ h := Real.rpow_nonneg (by norm_num) _
    apply hv
    exact (windowShellSum_child_le γ htop hh hz ω).trans
      ((add_le_add hband ((mul_le_mul_of_nonneg_left (le_of_not_gt hw) hq).trans hθ)).trans
        (by ring_nf; rfl))
  have hQ : childWeight ν γ σ cb θ₁ h v 1 ω = 1 := by
    simpa [childWeight] using (Set.indicator_of_mem (s :=
      {η | θ₁ / 2 < windowShellSum γ (v.scale + h) v η})
      (f := fun _ ↦ (1 : ℝ≥0∞)) (a := ω) hband)
  rw [hQ, mul_one]
  exact hAS'.trans (le_add_self.trans le_self_add)

/-- The full moment of a dominated observable at a child is bounded by the good-shell moment and
the two exceptional contributions of (08:608). -/
private theorem tree_dominated_child_condLExp_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {γ θ₀ θ : ℝ} {top : ℤ} {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) (htop : w.scale ≤ top)
    (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h) (hθ : shellRatio γ h * θ₀ ≤ θ / 2)
    (σ : ℤ → ℝ) (cb : ℝ) {p : ℝ} (hp : 1 ≤ p) {A S : (ℤ → ShellField d) → ℝ≥0∞}
    (hAS : ∀ ω, A ω ≤ ENNReal.ofReal (chiConstant d) ^ p * S ω)
    {Y : (ℤ → ShellField d) → ℝ≥0∞} (hY : Measurable[completedSigma M] Y)
    (hQ : Measurable[completedSigma M] (childWeight M.nu γ σ cb θ h (childWindow h w z) 1))
    (hS : Measurable[completedSigma M] S) (hA : Measurable[completedSigma M] A) :
    let v := childWindow h w z
    let Ag := {η | windowShellSum γ top v η ≤ θ}.indicator A
    let Q := childWeight M.nu γ σ cb θ h v
    let μ := completedLaw M
    let g := outsideSigma M w
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y η ^ p * A η | g] ω ^ (1 / p) ≤
      μ⁻[fun η ↦ Y η ^ p * Ag η | g] ω ^ (1 / p) +
      ENNReal.ofReal (chiConstant d) * μ⁻[fun η ↦ (Y η * Q 1 η) ^ p * S η | g] ω ^ (1 / p) +
      (if θ₀ < windowShellSum γ top w ω then ENNReal.ofReal (chiConstant d) else 0) *
        μ⁻[fun η ↦ Y η ^ p * S η | g] ω ^ (1 / p) := by
  classical
  intro v Ag Q μ g
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpi : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hpi₁ : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
  let χ := ENNReal.ofReal (chiConstant d)
  let c : (ℤ → ShellField d) → ℝ≥0∞ := fun η ↦ if θ₀ < windowShellSum γ top w η then χ else 0
  have hg := outsideSigma_le_completedSigma M w
  have hXv := (measurable_windowShellSum_outsideSigma M γ top v).mono
    (outsideSigma_le_completedSigma M v) le_rfl
  have hcM : Measurable[g] c := Measurable.ite
    (measurableSet_lt measurable_const (measurable_windowShellSum_outsideSigma M γ top w))
    measurable_const measurable_const
  let F₀ := fun η ↦ Y η ^ p * Ag η
  let F₁ := fun η ↦ (Y η * Q 1 η) ^ p * S η
  let F₂ := fun η ↦ Y η ^ p * S η
  have h₀ : AEMeasurable F₀ μ :=
    ((hY.pow_const p).mul (hA.indicator (measurableSet_le hXv measurable_const))).aemeasurable
  have h₁ : AEMeasurable F₁ μ := (((hY.mul hQ).pow_const p).mul hS).aemeasurable
  have h₂ : AEMeasurable F₂ μ := ((hY.pow_const p).mul hS).aemeasurable
  let F : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞ :=
    ![F₀, fun η ↦ χ ^ p * F₁ η, fun η ↦ c η ^ p * F₂ η]
  have hF (k : Fin 3) : AEMeasurable (F k) μ := by
    fin_cases k
    · exact h₀
    · exact (aemeasurable_const (b := χ ^ p)).mul h₁
    · exact (((hcM.mono hg le_rfl).pow_const p).aemeasurable).mul h₂
  have hdom : ∀ᵐ ω ∂μ, (Y ω ^ p * A ω) ^ (1 / p) ≤
      ∑ k : Fin 3, F k ω ^ (1 / p) := by
    refine ae_of_all _ fun ω ↦ ?_
    have H := tree_dominated_child_split hz htop hh γ M.nu σ cb hθ hAS Y ω
    have hsplit : Y ω ^ p * A ω ≤ F 0 ω + F 1 ω + F 2 ω := by
      change _ ≤ F₀ ω + χ ^ p * F₁ ω + c ω ^ p * F₂ ω
      have h₀' : {η | windowShellSum γ top v η ≤ θ}.indicator (fun η ↦ Y η ^ p * A η) ω =
          F₀ ω := by
        by_cases H : ω ∈ {η | windowShellSum γ top v η ≤ θ}
        · simp only [F₀, Ag, Set.indicator_of_mem H]
        · simp only [F₀, Ag, Set.indicator_of_notMem H, mul_zero]
      have h₂' : {η | θ₀ < windowShellSum γ top w η}.indicator
          (fun η ↦ χ ^ p * Y η ^ p * S η) ω = c ω ^ p * F₂ ω := by
        by_cases H : θ₀ < windowShellSum γ top w ω
        · rw [Set.indicator_of_mem (s := {η | θ₀ < windowShellSum γ top w η}) H]
          simp only [c, ite_eq_left H, F₂, mul_assoc]
        · rw [Set.indicator_of_notMem (s := {η | θ₀ < windowShellSum γ top w η}) H]
          simp only [c, ite_eq_right H, ENNReal.zero_rpow_of_pos hp0, zero_mul]
      exact H.trans_eq (by rw [h₀', h₂']; simp only [F₁, Q, v, χ, mul_assoc])
    rw [Fin.sum_univ_three]
    refine (ENNReal.rpow_le_rpow hsplit hpi).trans ?_
    exact (ENNReal.rpow_add_le_add_rpow _ _ hpi hpi₁).trans
      (add_le_add_left (ENNReal.rpow_add_le_add_rpow _ _ hpi hpi₁) _)
  filter_upwards [tree_condLExp_rpow_le_of_le_sum_of_one_le hp hg Finset.univ (fun k _ ↦ hF k) hdom,
    tree_condLExp_rpow_mul hp0 hg (measurable_const (a := χ)) h₁,
    tree_condLExp_rpow_mul hp0 hg hcM h₂] with ω H hχ hcω
  rw [Fin.sum_univ_three] at H
  change _ ≤ μ⁻[F₀ | g] ω ^ (1 / p) +
    μ⁻[fun η ↦ χ ^ p * F₁ η | g] ω ^ (1 / p) +
    μ⁻[fun η ↦ c η ^ p * F₂ η | g] ω ^ (1 / p) at H
  rwa [hχ, hcω] at H

/-- The induction over the tree of AZ Proposition `p.wt.tree`, for any family `S`, `A` of
observables of the windows: `S` obeys the one-level recursion at the windows above the bottom and
the bottom estimate, `A` is dominated by `S`, and on the good-shell event the conditional mean of
`A` at a child is at most `R`. The orders are those with `√(pγ) ≤ γ ^ β`. -/
theorem tree_conditional_estimate_of_rarePower (D₀ K₀ B₀ pmin : ℝ)
    (hD₀ : 48 ≤ D₀) (hK : K₀ ∈ Set.Icc 1 5) (hBnonneg : 0 ≤ B₀)
    (hKB : 2 * B₀ ≤ 4 * K₀) (hpmin : 1 ≤ pmin) (hB : (9 : ℝ) ^ (1 / pmin) ≤ B₀)
    (hsmall : 1 / 8 + B₀ * (7 / 512 + 4 / D₀) ≤ 1) :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ csg₀ > (0 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {Csl Cex cb Ctr : ℝ}, 1 ≤ Csl → 1 ≤ Cex → cb ∈ Set.Ioc (0 : ℝ) 1 → 8 * Csl ≤ Ctr →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar D aStar : ℕ), 1 ≤ Nstar → ∀ {β : ℝ}, 0 < β →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg C' b' : ℝ}, D₀ * Cex ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ → 0 < C' → 0 < b' →
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → pmin ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ ς : ℝ, 0 ≤ ς → ς ≤ C' * γ ^ b' →
  ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + K₀ * badConstant d h)
    let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
    ∀ (S A : Window d → (ℤ → ShellField d) → ℝ≥0∞) (R : ℤ → ℝ≥0∞), Monotone R →
    (∀ v, IsTreeWindow n h r V v →
      Measurable[completedSigma M] (S v) ∧ Measurable[completedSigma M] (A v)) →
    (∀ v, IsTreeWindow n h r V v → ∀ ω, A v ω ≤ ENNReal.ofReal (chiConstant d) ^ p * S v ω) →
    (∀ w, IsTreeWindow n h r V w → ∀ z ∈ cellIndex d 0 h, ∀ a : ℤ, 1 ≤ a →
      (childWindow h w z).scale = residueScale n h r a →
      ∀ U : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M (childWindow h w z)] U →
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
          ({η | windowShellSum γ top (childWindow h w z) η ≤ θ₁}.indicator
            fun η ↦ U η ^ p * A (childWindow h w z) η) ω ≤
        R a * condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ U η ^ p) ω) →
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ ω,
      S w ω ^ (1 / p) ≤
        ENNReal.ofReal Csl *
          ((∑ z ∈ children, A (childWindow h w z) ω) / (children.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ z ∈ children, ENNReal.ofReal
            (recursionWeight M.nu σ γ cstar cT cb ε h top w (childWindow h w z) ω) ^ p *
              S (childWindow h w z) ω) / (children.card : ℝ≥0∞)) ^ (1 / p)) →
    (∀ w, IsTreeWindow n h r V w → w.scale = bottomScale n h r b → ∀ (a : ℤ)
      (i : PureIndex RootAtom) (Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞),
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Y w i η ^ p * S w η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p * R (a - 1) *
            windowSize (completedLaw M) (outsideSigma M w) p (i.profile CX ρ) (Y w i) ∅ Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω))) →
    ∀ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) →
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let J := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) J fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * S w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * R (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨csg₀, hcsg₀, _, hGauss⟩ := windowShellSum_gaussian d
  refine ⟨csg₀, hcsg₀, fun M w top ↦ ((hGauss M w).2 top).1, ?_⟩
  intro Csl Cex cb Ctr hsl hex hcb hCtr₈
  have hCtr : 1 ≤ Ctr := le_trans (by linarith only [hsl]) hCtr₈
  have hCδ₀ : 1 ≤ D₀ * Cex :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hD₀]) hex
  intro κ hκ s₀ CX δcnt ε₀ hs₀ hCX hδcnt hε₀ Nstar D aStar _ β hβ
  obtain ⟨Cfr, γZ, hCfr, hγZ, hsizes⟩ :=
    exists_weighted_conditional_sizes_of_rarePower d hd hcstar.1 hκ.1 hβ hs₀
      (ε₀ := ε₀) ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδcnt (zero_le_one.trans hCX) D aStar
  refine ⟨Cfr, hCfr, ?_⟩
  intro Cδ cT Ct csg C' b' hCδ hcT hCt hcsg hC' hb'
  obtain ⟨γH, hγH, _, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  obtain ⟨Rn, hRn, γN, hγN, hnum⟩ := exists_tree_numerics_of_weight_budget (K := K₀) (D := D₀) d
    hκ.1 hcstar.1 hcT.1 hcsg.1 hsl hex le_rfl hC' hb' (zero_le_one.trans hK.1) hK.2 hD₀ hCδ
  obtain ⟨γP, hγP, hbudget⟩ := exists_rarePower_budget_threshold hκ.1 hβ
    (div_pos (mul_pos hcsg.1 (mul_pos (pow_pos hcT.1 2) hcstar.1)) hRn)
  refine ⟨min γN (min γZ (min γH γP)), ⟨lt_min hγN.1 (lt_min hγZ.1 (lt_min hγH hγP.1)),
    (min_le_left _ _).trans hγN.2⟩, ?_⟩
  intro γ p hrange hpmin' hpow M hM hrot h hh ς hς0 hς n r hr b V hV cV top T hroot _ htop
    σ θ₁ rs ρ q cut Y Q Qbar children CΦ ε S A₀ R hRmono hmeas hdomA hfreeA hone hbottom E hE
  have hp : 1 ≤ p := hpmin.trans hpmin'
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ : 0 < γ := hrange.1
  obtain ⟨hγN', hγZ', hγH', hγP'⟩ : γ ≤ γN ∧ γ ≤ γZ ∧ γ ≤ γH ∧ γ ≤ γP := by
    simpa only [le_min_iff] using hrange.2
  have hh₀ : 0 < h := lt_of_le_of_lt (Nat.zero_le r) hr
  obtain ⟨hhex, hhpos, hθ, hqh, hqh₄, hΦ, hRare, hLarge, _, _, hς1, hΓ⟩ :=
    hnum hγ hγN' hp hh (mul_height_le_thetaOne_sq hRn hcstar.1.le hγ hh₀
      (hbudget ⟨hγ, hγP'⟩ hp0.le hpow hh).2.2) hς0 hς
  have hgeom := hheight γ hγ hγH' h hh
  have hCδ1 := hCδ₀.trans hCδ
  have hCt0 : 0 < Ct := zero_lt_one.trans_le (hCfr.trans hCt)
  have hcut (w : Window d) : w.scale ≤ cut w := by
    unfold cut treeCutoff
    split_ifs with e
    · exact e ▸ hroot.1
    · exact le_add_of_nonneg_right (Int.natCast_nonneg h)
  let Ξ (w : Window d) (i : PureIndex RootAtom) :=
    windowSize (completedLaw M) (outsideSigma M w) p (i.profile CX ρ) (Y w i)
      (if w.scale = bottomScale n h r b then ∅ else children) fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς)
          (i.profile CX ρ) Qbar (E w z i)
  let Φ (w : Window d) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω))
  let Claim (a : ℤ) := ∀ w, IsTreeWindow n h r V w → w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Y w i η ^ p * S w η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p * R (a - 1) * Ξ w i ω * Φ w ω
  suffices H : ∀ a : ℕ, Claim a by
    intro w hw a ha
    obtain ⟨⟨j, _, _, hj⟩, _⟩ := hw.exists_scale hV
    have e : a = (j : ℤ) := by
      have heq := ha.symm.trans hj
      unfold residueScale at heq
      exact mul_right_cancel₀ (by exact_mod_cast hhpos.ne') (by omega : a * (h : ℤ) = j * (h : ℤ))
    subst a
    exact H j w hw hj
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro w hw ha i hi haStar
    obtain ⟨⟨j, hjmin, hjb, hj⟩, _⟩ := hw.exists_scale hV
    have hj' : a = j := by
      have H := ha.symm.trans hj
      unfold residueScale at H
      exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast hhpos.ne' : (h : ℤ) ≠ 0)
        (by omega : (a : ℤ) * h = (j : ℤ) * h))
    subst j
    have hwtop : w.scale ≤ top := by
      rw [ha]
      refine le_trans ?_ (hV ▸ htop)
      unfold residueScale
      gcongr
    have hn : n + 2 ≤ w.scale := by
      rw [ha]
      unfold residueScale
      have : (0 : ℤ) ≤ a * (h : ℤ) := by positivity
      omega
    by_cases hbot : w.scale = bottomScale n h r b
    · simpa only [Ξ, Φ, ite_eq_left hbot] using hbottom w hw hbot a i _
    have ha₂ : 2 ≤ a := by
      have : a ≠ min b 1 := fun e ↦ hbot (by rw [ha, bottomScale, e])
      omega
    have hvscale (z : Fin d → ℤ) : (childWindow h w z).scale = residueScale n h r (a - 1 : ℕ) := by
      change w.scale - (h : ℤ) = _
      rw [ha, residueScale, residueScale, Nat.cast_sub (by omega : 1 ≤ a)]
      push_cast
      ring
    have hnv : n + 2 ≤ w.scale - (h : ℤ) := by
      rw [← show (childWindow h w 0).scale = w.scale - (h : ℤ) from rfl, hvscale, residueScale]
      have : (0 : ℤ) ≤ (a - 1 : ℕ) * (h : ℤ) := by positivity
      omega
    have hchild (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) :
        IsTreeWindow n h r V (childWindow h w z) :=
      .child hw (by exact_mod_cast ha₂) ha hz
    have hiH (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) :=
      ih (a - 1) (by omega) (childWindow h w z) (hchild z hz) (hvscale z)
    let μ := completedLaw M
    let m := completedSigma M
    let g := outsideSigma M w
    let v := childWindow h w
    let θ₀ := thetaZero cT cstar γ h
    let t := i.profile CX ρ
    let ξ z := childSize μ g p CX ρ (ENNReal.ofReal ς) t Qbar (E w z i)
    let B ω := ENNReal.ofReal (phiBarWeight csg θ₀ θ₁ CΦ p (windowShellSum γ top w ω))
    let Υ ω := ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * B ω) ^ (1 / p)
    let Mroot := R ((a : ℤ) - 1) ^ (1 / p)
    let K ω := ENNReal.ofReal Ctr * Mroot * Υ ω
    have hg : g ≤ m := outsideSigma_le_completedSigma M w
    have hpi : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
    have hR : R ((↑(a - 1 : ℕ) : ℤ) - 1) ≤ R ((a : ℤ) - 1) := hRmono (by omega)
    have hσ (l : ℤ) : 0 < σ l := Provider.Orlicz.sigmaBar_pos M l
    have hmY (u : Window d) (j : PureIndex RootAtom) : Measurable[m] (Y u j) :=
      (measurable_pureFactor M M.nu_pos M.gamma hσ CX δcnt ε₀ h T u (hcut u) s₀ rs j).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl
    have hmS (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) : Measurable[m] (S (v z)) :=
      (hmeas _ (hchild z hz)).1
    have hmΞ (u : Window d) (j : PureIndex RootAtom) : Measurable[outsideSigma M u] (Ξ u j) :=
      measurable_windowSize μ _ p _ _ fun z _ ↦
        measurable_childSize μ inf_le_left p CX ρ (ENNReal.ofReal ς) (j.profile CX ρ) Qbar (E u z j)
    have hmem (z : Fin d → ℤ) : z ∈ children ↔ z ∈ cellIndex d 0 h :=
      Set.Finite.mem_toFinset _
    have hSize (u : Window d) (hu : IsTreeWindow n h r V u) (j : PureIndex RootAtom)
        (hj : j.factors.length ≤ D) (hja : j.rate ≤ aStar) :=
      (hsizes ⟨hγ, hγZ'⟩ hp hpow M hM hrot hcT.1 hCt h hh T u (cut u) (hcut u)
        j hj hja (ENNReal.ofReal ς) Qbar (if u.scale = bottomScale n h r b then ∅ else children)
        id (E u · j)
        (fun z hz k ↦ by
          by_cases hb : u.scale = bottomScale n h r b
          · simp only [hb, ite_eq_left, Finset.notMem_empty] at hz
          · exact (hE u hu hb z ((hmem z).1 (by simpa only [ite_eq_right hb] using hz)) j hj hja k).1)
        (fun z hz k ↦ by
          by_cases hb : u.scale = bottomScale n h r b
          · simp only [hb, ite_eq_left, Finset.notMem_empty] at hz
          · exact (hE u hu hb z ((hmem z).1 (by simpa only [ite_eq_right hb] using hz)) j hj hja k).2)).2
    have hEdge (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) :
        ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Φ (v z) η ^ (8 : ℝ) | g] ω ^ (1 / 8 : ℝ) ≤ B ω := by
      have H := tree_edge_phiWeight_le M hM.2.2 hroot.1 hw hwtop hgeom hz hcsg.1.le hcsg.2
        hθ hΦ hp0.le (hM.1.symm ▸ hqh₄) (θ₀ := θ₀)
        (by rw [hM.1]; rfl) hRare (fun u k ↦ ((hGauss M u).2 k).1)
      simpa only [hM.1, Φ, B, v, g, μ] using H
    have hStep (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h)
        (j : PureIndex RootAtom) (hj : j.factors.length ≤ D) (hja : j.rate ≤ aStar)
        (G : (ℤ → ShellField d) → ℝ≥0∞) (hG : Measurable[outsideSigma M (v z)] G) :
        ∀ᵐ ω ∂μ,
          μ⁻[fun η ↦ (G η * Y (v z) j η) ^ p * S (v z) η | g] ω ^ (1 / p) ≤
            K ω * j.profile CX ρ * μ⁻[fun η ↦ G η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ := by
      obtain ⟨hcv, hgv, _⟩ := treeWindow_child_sigma M hM.2.2 hroot.1 hw hgeom hz
      have hIH := (hiH z hz j hj hja).mono fun ω hω ↦ hω.trans
        (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hR _) _) _)
      have HS := hSize (v z) (hchild z hz) j hj hja w z hz rfl hcv
      have H := tree_child_condLExp_le (μ := μ) hgv (outsideSigma_le_completedSigma M (v z))
        (p := p) (K := (ENNReal.ofReal Ctr * j.profile CX ρ) ^ p * R ((a : ℤ) - 1))
        hG (((hmY (v z) j).pow_const p).mul (hmS z hz)).aemeasurable (hmΞ (v z) j)
        (measurable_tree_phiWeight M (v z) γ csg θ₁ CΦ p top) hIH HS (hEdge z hz)
      filter_upwards [H] with ω hω
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
      have hω' := ENNReal.rpow_le_rpow hω hpi
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, ENNReal.mul_rpow_of_nonneg _ _ hpi,
        ENNReal.mul_rpow_of_nonneg _ _ hpi, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul _ (1 / 4) (1 / p),
        show (1 / 4 : ℝ) * (1 / p) = (4 * p)⁻¹ by ring,
        show p * (1 / p) = 1 by exact mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hω'
      exact (by simpa only [Pi.mul_apply, mul_assoc] using hω' :
        _ ≤ _).trans_eq (by dsimp only [K, Υ, Mroot]; ac_rfl)
    let χ := ENNReal.ofReal (chiConstant d)
    let ςE := ENNReal.ofReal ς
    let A z := A₀ (v z)
    let Ag z := {η | windowShellSum γ top (v z) η ≤ θ₁}.indicator (A z)
    let F z k η := (Y w i η * Q w z k η) ^ p * S (v z) η
    let M₀ ω := if θ₀ < windowShellSum γ top w ω then (1 : ℝ≥0∞) else 0
    have hχ0 : 0 ≤ chiConstant d := by unfold chiConstant; positivity
    have hmA (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) : Measurable[m] (A z) :=
      (hmeas _ (hchild z hz)).2
    have hmQ (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) (k : Fin 3) : Measurable[m] (Q w z k) := by
      fin_cases k
      · exact measurable_const
      · exact measurable_const.indicator (measurableSet_lt measurable_const
          ((measurable_windowShellSum_outsideSigma M M.gamma ((v z).scale + h) (v z)).mono
            (outsideSigma_le_completedSigma M (v z)) le_rfl))
      · exact measurable_const.indicator
          ((sigmaLE_le_completedSigma M _ _) _ (measurableSet_badEvent M M.nu_pos hσ cb hz))
    have hmF (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) (k : Fin 3) : AEMeasurable (F z k) μ :=
      ((((hmY w i).mul (hmQ z hz k)).pow_const p).mul (hmS z hz)).aemeasurable
    have hQbar (k : Fin 3) : Qbar k * t ≠ 0 ∧ Qbar k * t ≠ ∞ := by
      have ht := wtProfile_ne_zero_ne_top i CX hCt0 hp0 hγ rs
      have hCh := badConstant_pos d h
      refine ⟨mul_ne_zero ?_ ht.1, ENNReal.mul_ne_top ?_ ht.2⟩ <;> fin_cases k
      · exact one_ne_zero
      · exact (ENNReal.ofReal_pos.mpr (div_pos hγ hCh)).ne'
      · exact (ENNReal.ofReal_pos.mpr hγ).ne'
      · exact ENNReal.one_ne_top
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.ofReal_ne_top
    have hzero (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) (k : Fin 3) (hz0 : ςE = 0) :
        ∀ᵐ ω ∂μ, ∑ b, (E w z i k).selectedProfile CX ρ b ω *
          μ⁻[fun η ↦ (E w z i k).mult b η ^ (4 * p) | g] ω ^ (4 * p)⁻¹ = 0 := by
      apply tree_conditional_branch_budget_eq_zero (by positivity)
      · exact fun b ω ↦ (wtProfile_ne_zero_ne_top ((E w z i k).index b ω) CX hCt0 hp0 hγ rs).1
      · have H := (hE w hw hbot z hz i hi haStar k).2
        change _ ≤ ςE * Qbar k * t at H
        simpa only [hz0, zero_mul, nonpos_iff_eq_zero] using H
    have hT (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) (k : Fin 3) :
        ∀ᵐ ω ∂μ, μ⁻[F z k | g] ω ^ (1 / p) ≤
          (1 + ςE) * Qbar k * K ω * t * ξ z ω ^ (1 / p) := by
      let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T (v z) w.scale
      let err := rootError M.nu M.gamma σ (v z) w.scale s₀ rs
      have hcv : cut (v z) = w.scale := (treeWindow_child_sigma M hM.2.2 hroot.1 hw hgeom hz).1
      have heval (j : PureIndex RootAtom) : Measurable[m] (j.eval cnt err) := by
        simpa only [Y, hcv] using hmY (v z) j
      have hfree := hStep z hz ⟨0, []⟩ (Nat.zero_le _) (Nat.zero_le _) (E w z i k).free
        ((E w z i k).measurable_free.mono inf_le_left le_rfl)
      have H := tree_split_affine_at_child_of_one_le hg inf_le_left
        (inf_le_left.trans (outsideSigma_le_completedSigma M (v z))) hp
        (E w z i) (hmS z hz).aemeasurable heval k (Kfree := K) (Kbranch := K)
        (by simpa [Y, PureIndex.eval, PureIndex.profile] using hfree)
        (fun j I hId hIr ↦ by
          simpa only [Y, hcv] using
            (hStep z hz I hId hIr ((E w z i k).mult j)
              (((E w z i k).measurable_mult j).mono inf_le_left le_rfl)))
        (hQbar k).2 (hQbar k).1 ENNReal.ofReal_ne_top (hzero z hz k)
      filter_upwards [H] with ω hω
      refine hω.trans_eq ?_
      rw [show K ω + K ω * ςE = K ω * (1 + ςE) by rw [mul_add, mul_one]]
      ac_rfl
    have hΘ : shellRatio γ h * θ₀ ≤ θ₁ / 2 := by
      change shellRatio γ h * (θ₁ / (2 * shellRatio γ h)) ≤ θ₁ / 2
      exact le_of_eq (by field_simp [hqh.ne'])
    have hAff (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) :
        ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y w i η ^ p * A z η | g] ω ^ (1 / p) ≤
          (Mroot + χ * K ω * (ςE + (1 + ςE) * (Qbar 1 + M₀ ω))) * t * ξ z ω ^ (1 / p) := by
      let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T (v z) w.scale
      let err := rootError M.nu M.gamma σ (v z) w.scale s₀ rs
      have hcv : cut (v z) = w.scale := (treeWindow_child_sigma M hM.2.2 hroot.1 hw hgeom hz).1
      have heval (j : PureIndex RootAtom) : Measurable[m] (j.eval cnt err) := by
        simpa only [Y, hcv] using hmY (v z) j
      have hmAg : AEMeasurable (Ag z) μ :=
        ((hmA z hz).indicator (measurableSet_le
          ((measurable_windowShellSum_outsideSigma M γ top (v z)).mono
            (outsideSigma_le_completedSigma M (v z)) le_rfl) measurable_const)).aemeasurable
      have ha₁ : (v z).scale = residueScale n h r ((a : ℤ) - 1) := by
        rw [hvscale, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one]
      have hfm := (E w z i 0).measurable_free.mono
        (inf_le_left : _ ≤ outsideSigma M (v z)) le_rfl
      have Hfree := tree_free_condLExp_le hg hp0 ((hfm.mono
        (outsideSigma_le_completedSigma M (v z)) le_rfl).aemeasurable)
        (hfreeA w hw z hz _ (by omega) ha₁ _ hfm)
      have hc0 : Qbar 0 = 1 := rfl
      have cq0 (η : ℤ → ShellField d) : Q w z 0 η = 1 := rfl
      have Hclip := tree_split_affine_at_child_of_one_le hg inf_le_left
        (inf_le_left.trans (outsideSigma_le_completedSigma M (v z))) hp
        (E w z i) (S := Ag z) hmAg heval 0 (Kfree := fun _ ↦ Mroot) (Kbranch := fun ω ↦ χ * K ω)
        Hfree
        (by
          intro b I hId hIr
          let G := (E w z i 0).mult b
          let P η := (G η * Y (v z) I η) ^ p * S (v z) η
          have hG := ((E w z i 0).measurable_mult b).mono
            (inf_le_left : _ ≤ outsideSigma M (v z)) le_rfl
          have hPm : AEMeasurable P μ := (((hG.mono
            (outsideSigma_le_completedSigma M (v z)) le_rfl).mul (hmY (v z) I)).pow_const p).aemeasurable.mul
              (hmS z hz).aemeasurable
          have hle (η : ℤ → ShellField d) : Ag z η ≤ χ ^ p * S (v z) η := by
            exact (Set.indicator_le_self' (fun _ _ ↦ zero_le) _).trans (hdomA _ (hchild z hz) η)
          have H := condLExp_mono (mΩ := g) (P := μ)
            (X := fun η ↦ (G η * I.eval cnt err η) ^ p * Ag z η)
            (Y := fun η ↦ χ ^ p * P η) (ae_of_all _ fun η ↦ by
              have he : I.eval cnt err η = Y (v z) I η := by simp only [Y, hcv, cnt, err]
              change (G η * I.eval cnt err η) ^ p * Ag z η ≤ χ ^ p * P η
              rw [he]
              exact (mul_le_mul_right (hle η) _).trans_eq (by dsimp only [P]; ac_rfl))
          filter_upwards [H, tree_condLExp_rpow_mul hp0 hg (measurable_const (a := χ)) hPm,
            hStep z hz I hId hIr G hG] with ω h₁ h₂ h₃
          exact ((ENNReal.rpow_le_rpow h₁ hpi).trans_eq h₂).trans
            ((mul_le_mul_right h₃ χ).trans_eq (by ac_rfl)))
        (hQbar 0).2 (hQbar 0).1 ENNReal.ofReal_ne_top (hzero z hz 0)
      have H := tree_dominated_child_condLExp_le M hz hwtop hgeom hΘ σ cb hp (hdomA _ (hchild z hz)) (hmY w i)
        (by simpa only [Q, hM.1] using hmQ z hz 1) (hmS z hz) (hmA z hz)
      have hFull : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Y w i η ^ p * A z η | g] ω ^ (1 / p) ≤
          μ⁻[fun η ↦ Y w i η ^ p * Ag z η | g] ω ^ (1 / p) +
          χ * μ⁻[F z 1 | g] ω ^ (1 / p) +
          (χ * M₀ ω) * μ⁻[F z 0 | g] ω ^ (1 / p) := by
        have hI (ω : ℤ → ShellField d) :
            (if θ₀ < windowShellSum γ top w ω then χ else 0) = χ * M₀ ω := by
          unfold M₀
          split_ifs <;> simp only [mul_zero, mul_one]
        have hF0 : F z 0 = fun η ↦ Y w i η ^ p * S (v z) η := by
          funext η
          change (Y w i η * Q w z 0 η) ^ p * S (v z) η = _
          rw [cq0, mul_one]
        rw [hF0]
        simpa only [F, Q, hM.1, hI, χ] using H
      filter_upwards [hFull, Hclip, hT z hz 0, hT z hz 1] with ω hfull hclip ht₀ ht₁
      simp only [cq0, mul_one, hc0, one_mul] at hclip ht₀
      refine hfull.trans ((add_le_add (add_le_add hclip (mul_le_mul_right ht₁ χ))
        (mul_le_mul_right ht₀ (χ * M₀ ω))).trans_eq ?_)
      simp only [ξ, ςE, mul_add, add_mul]
      ac_rfl
    let Ch := badConstant d h
    let ChE := ENNReal.ofReal Ch
    let M₁ ω := if θ₁ < windowShellSum γ top w ω then (1 : ℝ≥0∞) else 0
    let C : Option (Fin 3) → (ℤ → ShellField d) → ℝ≥0∞
      | none => fun _ ↦ ENNReal.ofReal Csl
      | some k => ![fun ω ↦ ENNReal.ofReal ε + ChE * M₁ ω, fun _ ↦ ChE, fun _ ↦ 1] k
    let FA z η := Y w i η ^ p * A z η
    let Dens : Option (Fin 3) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞
      | none => FA
      | some k => fun z ↦ F z k
    let P η := Y w i η ^ p * S w η
    let Rw z η := recursionWeight M.nu σ γ cstar cT cb ε h top w (v z) η
    have hε : 0 ≤ ε := by dsimp only [ε]; positivity
    have hCh : 0 < Ch := badConstant_pos d h
    have hCh₁ : 1 ≤ Ch := by
      have H : 1 ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      dsimp only [Ch, badConstant]
      linarith only [H]
    have hX := measurable_windowShellSum_outsideSigma M γ top w
    have hC (k : Option (Fin 3)) : Measurable[g] (C k) := by
      cases k with
      | none => exact measurable_const
      | some k =>
        fin_cases k
        · exact measurable_const.add ((Measurable.ite (measurableSet_lt measurable_const hX)
            measurable_const measurable_const).const_mul ChE)
        · exact measurable_const
        · exact measurable_const
    have hD (k : Option (Fin 3)) (z : Fin d → ℤ) (hz : z ∈ children) :
        AEMeasurable (Dens k z) μ := by
      cases k with
      | none => exact (((hmY w i).pow_const p).mul (hmA z ((hmem z).1 hz))).aemeasurable
      | some k => exact hmF z ((hmem z).1 hz) k
    have hRecWeight (z : Fin d → ℤ) (η : ℤ → ShellField d) :
        ENNReal.ofReal (Rw z η) = ∑ k : Fin 3, C (some k) η * Q w z k η := by
      rw [Fin.sum_univ_three]
      change _ = (ENNReal.ofReal ε + ChE * M₁ η) * Q w z 0 η +
        ChE * Q w z 1 η + 1 * Q w z 2 η
      simpa only [Rw, Q, hM.1, one_mul] using
        tree_recursionWeight_split (h := h) w z M.nu σ γ cstar cT cb ε hε top η
    have rpow_cancel (x : ℝ≥0∞) : (x ^ p) ^ (1 / p) = x := by
      rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
    have hrpow (x s : ℝ≥0∞) : (x ^ p * s) ^ (1 / p) = x * s ^ (1 / p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, rpow_cancel]
    have havg_mul (f : (Fin d → ℤ) → ℝ≥0∞) (x : ℝ≥0∞) :
        ((∑ z ∈ children, x ^ p * f z) / children.card) ^ (1 / p) =
          x * ((∑ z ∈ children, f z) / children.card) ^ (1 / p) := by
      rw [← Finset.mul_sum, mul_div_assoc, hrpow]
    have hPoint (η : ℤ → ShellField d) :
        P η ^ (1 / p) ≤ C none η * ((∑ z ∈ children, FA z η) / children.card) ^ (1 / p) +
          ∑ k : Fin 3, C (some k) η * ((∑ z ∈ children, F z k η) / children.card) ^ (1 / p) := by
      have H := hone w hw hbot η
      change S w η ^ (1 / p) ≤ ENNReal.ofReal Csl *
        ((∑ z ∈ children, A z η) / children.card) ^ (1 / p) +
        ((∑ z ∈ children, ENNReal.ofReal (Rw z η) ^ p * S (v z) η) / children.card) ^ (1 / p) at H
      let Fw z := (Y w i η * ENNReal.ofReal (Rw z η)) ^ p * S (v z) η
      have hW z : Fw z ^ (1 / p) = ∑ k : Fin 3, C (some k) η * F z k η ^ (1 / p) := by
        dsimp only [Fw, F]
        rw [hrpow, hRecWeight, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hrpow]; ac_rfl
      have hWp z : (∑ k : Fin 3, C (some k) η * F z k η ^ (1 / p)) ^ p = Fw z := by
        rw [← hW, one_div, ENNReal.rpow_inv_rpow hp0.ne']
      have hNorm := tree_rpow_average_sum_le children Finset.univ hp
        (fun k z ↦ C (some k) η * F z k η ^ (1 / p))
      simp only [hWp, ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hNorm
      have hTail :
          ((∑ z ∈ children, Fw z) / children.card) ^ (1 / p) ≤
            ∑ k : Fin 3, C (some k) η * ((∑ z ∈ children, F z k η) / children.card) ^ (1 / p) := by
        refine hNorm.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        have he (z : Fin d → ℤ) : (F z k η ^ (1 / p)) ^ p = F z k η := by
          rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
        simp only [he]
        exact havg_mul (fun z ↦ F z k η) (C (some k) η)
      have H' := mul_le_mul_right H (Y w i η)
      rw [mul_add, mul_left_comm (Y w i η), ← havg_mul (fun z ↦ A z η),
        ← havg_mul (fun z ↦ ENNReal.ofReal (Rw z η) ^ p * S (v z) η)] at H'
      have hWavg :
          (∑ z ∈ children, Y w i η ^ p * (ENNReal.ofReal (Rw z η) ^ p * S (v z) η)) =
            ∑ z ∈ children, Fw z :=
        Finset.sum_congr rfl fun z _ ↦ by
          dsimp only [Fw]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
      rw [hWavg] at H'
      exact (hrpow _ _).le.trans (H'.trans (add_le_add_right hTail _))
    let ids := (Finset.univ : Finset (Fin 3)).insertNone
    have hCond := tree_conditional_combination_of_one_le hg children ids hp Dens C
      (fun k _ z hz ↦ hD k z hz) (fun k _ ↦ hC k)
      (ae_of_all _ fun η ↦ by simpa only [ids, Finset.sum_insertNone, Dens] using hPoint η)
    have hξ : Ξ w i = windowSize μ g p t (Y w i) children ξ := by
      simp only [Ξ, ite_eq_right hbot]
      rfl
    have hAavg :
        ∀ᵐ ω ∂μ, ((∑ z ∈ children, μ⁻[FA z | g] ω) / children.card) ^ (1 / p) ≤
          (Mroot + χ * K ω * (ςE + (1 + ςE) * (Qbar 1 + M₀ ω))) * t * Ξ w i ω ^ (1 / p) := by
      rw [hξ]
      exact tree_average_child_condLExp_le hp0 children FA ξ
        (fun ω ↦ (Mroot + χ * K ω * (ςE + (1 + ςE) * (Qbar 1 + M₀ ω))) * t)
        (Y w i) t (fun z hz ↦ hAff z ((hmem z).1 hz))
    have hTavg (k : Fin 3) :
        ∀ᵐ ω ∂μ, ((∑ z ∈ children, μ⁻[F z k | g] ω) / children.card) ^ (1 / p) ≤
          (1 + ςE) * Qbar k * K ω * t * Ξ w i ω ^ (1 / p) := by
      rw [hξ]
      exact tree_average_child_condLExp_le hp0 children (fun z ↦ F z k) ξ
        (fun ω ↦ (1 + ςE) * Qbar k * K ω * t) (Y w i) t (fun z hz ↦ hT z ((hmem z).1 hz) k)
    filter_upwards [hCond, hAavg, ae_all_iff.2 hTavg] with ω hCond hAc hTc
    simp only [ids, Finset.sum_insertNone, Dens, Fin.sum_univ_three] at hCond
    have hBound := hCond.trans (add_le_add (mul_le_mul_right hAc (C none ω))
      (add_le_add (add_le_add (mul_le_mul_right (hTc 0) (C (some 0) ω))
        (mul_le_mul_right (hTc 1) (C (some 1) ω))) (mul_le_mul_right (hTc 2) (C (some 2) ω))))
    have hΓ₀ : Csl * chiConstant d * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 1 / 4 :=
      hΓ.trans (by
        have hInv := inv_anti₀ (by norm_num : (0 : ℝ) < 48) hD₀
        rw [div_eq_mul_inv (4 : ℝ) D₀]
        linarith only [hInv])
    have hB' : (9 : ℝ) ^ (1 / p) ≤ B₀ :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (one_div_le_one_div_of_le (zero_lt_one.trans_le hpmin) hpmin')).trans hB
    exact tree_recursion_close_of_budgets (zero_lt_one.trans_le hCtr) (zero_le_one.trans hsl)
      hCtr₈ hχ0 hCh₁ hε hς0 hς1 hγ.le hcsg.1.le hθ hqh hqh₄
      (θ₀ := θ₀) rfl hp hK.1 hKB hB' hΓ₀
      ((add_le_add_right (mul_le_mul_of_nonneg_left hΓ hBnonneg) _).trans hsmall)
      hLarge (x := windowShellSum γ top w ω) t (R ((a : ℤ) - 1)) (Ξ w i ω) (μ⁻[P | g] ω) hBound

/-- `tree_conditional_estimate_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem tree_conditional_estimate_of_budgets (D₀ K₀ B₀ pmin : ℝ)
    (hD₀ : 48 ≤ D₀) (hK : K₀ ∈ Set.Icc 1 5) (hBnonneg : 0 ≤ B₀)
    (hKB : 2 * B₀ ≤ 4 * K₀) (hpmin : 1 ≤ pmin) (hB : (9 : ℝ) ^ (1 / pmin) ≤ B₀)
    (hsmall : 1 / 8 + B₀ * (7 / 512 + 4 / D₀) ≤ 1) :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ csg₀ > (0 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {Csl Cex cb Ctr : ℝ}, 1 ≤ Csl → 1 ≤ Cex → cb ∈ Set.Ioc (0 : ℝ) 1 → 8 * Csl ≤ Ctr →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar D aStar : ℕ), 1 ≤ Nstar →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg C' b' : ℝ}, D₀ * Cex ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ → 0 < C' → 0 < b' →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → pmin ≤ p →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ ς : ℝ, 0 ≤ ς → ς ≤ C' * γ ^ b' →
  ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + K₀ * badConstant d h)
    let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
    ∀ (S A : Window d → (ℤ → ShellField d) → ℝ≥0∞) (R : ℤ → ℝ≥0∞), Monotone R →
    (∀ v, IsTreeWindow n h r V v →
      Measurable[completedSigma M] (S v) ∧ Measurable[completedSigma M] (A v)) →
    (∀ v, IsTreeWindow n h r V v → ∀ ω, A v ω ≤ ENNReal.ofReal (chiConstant d) ^ p * S v ω) →
    (∀ w, IsTreeWindow n h r V w → ∀ z ∈ cellIndex d 0 h, ∀ a : ℤ, 1 ≤ a →
      (childWindow h w z).scale = residueScale n h r a →
      ∀ U : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M (childWindow h w z)] U →
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
          ({η | windowShellSum γ top (childWindow h w z) η ≤ θ₁}.indicator
            fun η ↦ U η ^ p * A (childWindow h w z) η) ω ≤
        R a * condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ U η ^ p) ω) →
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ ω,
      S w ω ^ (1 / p) ≤
        ENNReal.ofReal Csl *
          ((∑ z ∈ children, A (childWindow h w z) ω) / (children.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ z ∈ children, ENNReal.ofReal
            (recursionWeight M.nu σ γ cstar cT cb ε h top w (childWindow h w z) ω) ^ p *
              S (childWindow h w z) ω) / (children.card : ℝ≥0∞)) ^ (1 / p)) →
    (∀ w, IsTreeWindow n h r V w → w.scale = bottomScale n h r b → ∀ (a : ℤ)
      (i : PureIndex RootAtom) (Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞),
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Y w i η ^ p * S w η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p * R (a - 1) *
            windowSize (completedLaw M) (outsideSigma M w) p (i.profile CX ρ) (Y w i) ∅ Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω))) →
    ∀ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) →
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let J := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) J fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * S w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * R (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨csg₀, hcsg₀, hGauss, H⟩ := tree_conditional_estimate_of_rarePower D₀ K₀ B₀ pmin
    hD₀ hK hBnonneg hKB hpmin hB hsmall d hd hcstar
  refine ⟨csg₀, hcsg₀, hGauss, ?_⟩
  intro Csl Cex cb Ctr hsl hex hcb hCtr κ hκ s₀ CX δcnt ε₀ hs₀ hCX hδcnt hε₀ Nstar D aStar hN
  obtain ⟨Cfr, hCfr, H⟩ := H hsl hex hcb hCtr hκ hs₀ hCX hδcnt hε₀ Nstar D aStar hN
    (β := 1 / 4) (by norm_num)
  refine ⟨Cfr, hCfr, fun hCδ hcT hCt hcsg hC' hb' ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hCδ hcT hCt hcsg hC' hb'
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun c hc ↦ ⟨γ₀, hg, fun hr hp ↦ ?_⟩⟩
  obtain ⟨hγ, -, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hg.2 hr
  exact H hγ hp hpow

end AnomalousScaling.Weighted
