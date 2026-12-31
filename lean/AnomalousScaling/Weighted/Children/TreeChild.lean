module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Weighted.Tree.Numerics
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.HighOrder.Child.Weight
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Children.Minkowski
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Split.Lemma
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Proposition p.wt.tree at a child regarded as the root of its own tree

AZ `sections/08-weighted.tex:723-727`: for a window `v` of scale `m_b`, the tree of `v` with a
root cutoff `c_v`, the top `m_b + h` and `Y ≥ 0` with an expansion at `(v, c_v)`,
`E[Y^p S^♭_v] ≤ (9 C_tr 𝖬_{b-1}^{1/p} 𝔫_{4p}(Y))^p`. Proposition p.wt.tree enters as the
interface statement `AnomalousScaling.Interfaces.wtTreeStmt`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- Integrals of measurable functions do not see the completion. -/
theorem wtChildren_lintegral_completedLaw (M : ABKModel d) {f : (ℤ → ShellField d) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f ω ∂completedLaw M = ∫⁻ ω, f ω ∂M.P.toMeasure := by
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  conv_rhs => rw [← htrim]
  exact (lintegral_trim (pi_le_completedSigma M) hf).symm

/-- The `L^m` norm and the large-deviation estimate for the tree weight at the orders with
`√(pγ) ≤ γ ^ β`. The coefficient `csg` of the weight and the coefficient `csg₀` of the Gaussian
moment are separate: only `m csg / 128 ≤ csg₀` is needed. -/
theorem wtChildren_weight_moment_and_rare_of_rarePower (d : ℕ) {cstar κ β cT csg csg₀ Csl K m : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hβ : 0 < β) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hCsl : 1 ≤ Csl) (hK : K ∈ Set.Icc (0 : ℝ) 5) (hm : 2 ≤ m) (hcoef : m * (csg / 128) ≤ csg₀) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω : Type} {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ},
        Measurable X → (∀ ω, 0 ≤ X ω) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * X ω ^ 2)) ∂μ ≤ 2 →
        eLpNorm (fun ω ↦ ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
          (4 * (1 + Csl * chiConstant d + K * badConstant d h)) p (X ω))) (ENNReal.ofReal m) μ ≤ 3 ∧
        (4 * (1 + Csl * chiConstant d + K * badConstant d h)) ^ (m * p) *
          Real.exp (-(csg * thetaOne cT cstar γ h ^ 2 / 2)) ≤ 1 := by
  have hm₀ : 0 < m := zero_lt_two.trans_le hm
  have hcsg₀ : 0 < csg₀ := lt_of_lt_of_le (by positivity) hcoef
  -- the numerics at a coefficient so small that they pay for `C_Φ ^ (m p)`
  let a := min csg csg₀ / m
  have ha : 0 < a := div_pos (lt_min hcsg hcsg₀) hm₀
  obtain ⟨R, hR, γ₁, hγ₁, H⟩ := exists_tree_numerics_of_weight_budget
    (Cex := 1) (Cbw := 1) (Cδ := 48) (C' := 1) (b' := 1) (D := 48)
    d hκ hcstar hcT ha hCsl le_rfl le_rfl one_pos one_pos hK.1 hK.2 le_rfl (by norm_num)
  obtain ⟨γ₂, hγ₂, hbudget⟩ := exists_rarePower_budget_threshold hκ hβ
    (show 0 < a * (cT ^ 2 * cstar) / R by positivity)
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ p hγ hp hpow h hh Ω _ μ X hX hX0 hmom
  have hγ₁' := hγ.2.trans (min_le_left ..)
  have hh₀ : 0 < h := zero_lt_four.trans_le
    (Range.four_le_block_length hγ.1 (hγ₁'.trans hγ₁.2) hκ hh)
  obtain ⟨-, -, hθ, -, -, hC1, -, hLarge, -⟩ := H hγ.1 hγ₁' hp hh
    (mul_height_le_thetaOne_sq hR hcstar.le hγ.1 hh₀
      (hbudget ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ (zero_le_one.trans hp) hpow hh).2.2)
    (ς := 0) le_rfl (mul_nonneg zero_le_one (Real.rpow_nonneg hγ.1.le _))
  set CΦ := 4 * (1 + Csl * chiConstant d + K * badConstant d h)
  set θ := thetaOne cT cstar γ h
  have hCpos : 0 < CΦ := zero_lt_one.trans_le hC1
  have hlog := (Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hCpos (3 * p))).2
    ((le_mul_of_one_le_left (Real.rpow_nonneg hCpos.le _) (by norm_num : (1 : ℝ) ≤ 4)).trans hLarge)
  rw [Real.log_rpow hCpos] at hlog
  have hpay {c : ℝ} (hc : min csg csg₀ ≤ c) : CΦ ^ (m * p) ≤ Real.exp (c * θ ^ 2 / 2) := by
    apply (Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hCpos _)).1
    rw [Real.log_rpow hCpos]
    calc
      _ = m / 3 * (3 * p * Real.log CΦ) := by ring
      _ ≤ m / 3 * (a / 128 * θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = min csg csg₀ * θ ^ 2 / 768 := by simp only [a]; field_simp; ring
      _ ≤ c * θ ^ 2 / 2 := by
        have hmin : 0 ≤ min csg csg₀ := (lt_min hcsg hcsg₀).le
        nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg θ),
          mul_nonneg hmin (sq_nonneg θ)]
  refine ⟨eLpNorm_phiWeight_le_of_order hcsg.le hθ.le hCpos.le hm hcoef
    ((hpay (min_le_right ..)).trans (Real.exp_le_exp.2 (half_le_self (by positivity)))) hX hX0 hmom, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hpay (min_le_left ..)

/-- The fourth moment and the large-deviation estimate for the tree weight at positive order. -/
theorem wtChildren_weight_moment_and_rare_of_one_le (d : ℕ) {cstar κ cT csg Csl K : ℝ} (hcstar : 0 < cstar)
    (hκ : 2 / 3 < κ) (hcT : 0 < cT) (hcsg : 0 < csg) (hCsl : 1 ≤ Csl)
    (hK : K ∈ Set.Icc (0 : ℝ) 5) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω : Type} {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ},
        Measurable X → (∀ ω, 0 ≤ X ω) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * X ω ^ 2)) ∂μ ≤ 2 →
        ∫⁻ ω, ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
          (4 * (1 + Csl * chiConstant d + K * badConstant d h)) p (X ω)) ^ (4 : ℝ) ∂μ ≤ 81 ∧
        (4 * (1 + Csl * chiConstant d + K * badConstant d h)) ^ (20 * p) *
          Real.exp (-(csg * thetaOne cT cstar γ h ^ 2 / 2)) ≤ 1 := by
  obtain ⟨γ₀, hγ₀, H⟩ := wtChildren_weight_moment_and_rare_of_rarePower (β := 1 / 4) (m := 20)
    (csg₀ := csg) d hcstar hκ (by norm_num) hcT hcsg hCsl hK (by norm_num) (by linarith only [hcsg])
  refine ⟨γ₀, hγ₀.1, ?_⟩
  intro c γ p hc hr h hh Ω _ μ _ X hX hX0 hmom
  obtain ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ hc hγ₀.2 hr
  obtain ⟨hnorm, hrare⟩ := H hγ hp hpow h hh hX hX0 hmom
  exact ⟨lintegral_rpow_four_le_of_eLpNorm_le
    ((measurable_phiWeight ..).comp hX).ennreal_ofReal (by norm_num) hnorm, hrare⟩

/-- Range-uniform fourth-moment bound for the weight `Φ` of AZ §8 (Lemma l.wt.weights(a),
`sections/08-weighted.tex`). For the positive constants `c*`, `c_T`, `c_sg`, `κ > 2/3` and
`C_sl ≥ 1` there is `γ₀ > 0` such that, for every `c ≤ 1`, every `(γ, p)` in the admissible range
`admissibleRange κ c γ₀` and every block length `h = blockLength κ γ`, any nonnegative measurable
`X` on a probability space with the sub-Gaussian bound `∫ exp (c_sg X²) ≤ 2` satisfies
`∫ Φ(X)⁴ ≤ 81`, where `Φ = phiWeight c_sg θ₁ C_Φ p` is the weight with
`θ₁ = thetaOne c_T c* γ h` and `C_Φ = phiCoefficient C_sl χ_d (badConstant d h)`.
The integrals are lower integrals in `ℝ≥0∞`, so finiteness is part of the claim. -/
theorem wtChildren_weight_moment (d : ℕ) {cstar κ cT csg Csl : ℝ} (hcstar : 0 < cstar)
    (hκ : 2 / 3 < κ) (hcT : 0 < cT) (hcsg : 0 < csg) (hCsl : 1 ≤ Csl) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω : Type} {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ},
        Measurable X → (∀ ω, 0 ≤ X ω) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * X ω ^ 2)) ∂μ ≤ 2 →
        ∫⁻ ω, ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
          (phiCoefficient Csl (chiConstant d) (badConstant d h)) p (X ω)) ^ (4 : ℝ) ∂μ ≤ 81 := by
  obtain ⟨γ₀, hγ₀, H⟩ := wtChildren_weight_moment_and_rare_of_one_le (K := 2) d hcstar hκ hcT hcsg hCsl (by norm_num [Set.mem_Icc])
  refine ⟨γ₀, hγ₀, ?_⟩
  intro c γ p hc hr h hh Ω _ μ _ X hX hX0 hmom
  exact (H hc (admissibleRange_subset_pressureRange _ _ _ hr) h hh hX hX0 hmom).1

/-- The child decompositions used by Proposition p.wt.tree (AZ §8, `sections/08-weighted.tex`),
at the root and at a child regarded as the root of its own tree. Given the hypothesis `hsplit`
(Lemma l.wt.split at every root window `w` of the tree `T`, every cell `z` of `w`, every pure
index `i` with at most `D` factors and rate at most `a*`, and every weight index `k : Fin 3`), for
each tree window `w` of the tree of `v` (not at the bottom scale), each cell `z`, each pure index
`i` within the bounds, and each `k`, there is a decomposition `F` of the product
`i.eval(rootCountExp, rootError) · childWeight k` at the cutoff `treeCutoff h v cv w` (the root
cutoff `c_v` of `v` transported to `w`) whose free part has `L^q(completedLaw M)` norm at most
`childWeightBound d γ h k · i.profile` and whose selected multiplicative parts sum to at most
`ς · childWeightBound d γ h k · i.profile`. -/
theorem wtChildren_decomposition [NeZero d] {Nstar : ℕ} (hN : 1 ≤ Nstar) (M : ABKModel d)
    {CX δcnt ε₀ s₀ : ℝ} {D aStar : ℕ} (h : ℕ) (n : ℤ) (r b : ℕ) (v : Window d)
    (hv : v.scale = residueScale n h r b) (cv : ℤ) (T : Finset ℤ) (hroot : IsRoot h Nstar v cv T)
    (hadapt : IsAdapted n h r b T) (γ ς cb θ rs : ℝ) (ρ : ℕ → ℝ≥0∞) (q : ℝ≥0∞)
    (hsplit : ∀ (w : Window d) (cw : ℤ), IsRoot h Nstar w cw T → ∀ z ∈ cellIndex d 0 h,
      (childWindow h w z).scale ∈ T → n + 2 ≤ w.scale - h →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k : Fin 3,
      ∃ F : RootDecomposition M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T w cw z s₀ rs D aStar
          (fun ω ↦ i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
            (rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs) ω *
            childWeight M.nu M.gamma (sigmaBar M) cb θ h (childWindow h w z) k ω),
        (k = 2 → F.free = (fun _ ↦ 0)) ∧
        eLpNorm F.free q (completedLaw M) ≤ childWeightBound d γ h k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ F.mult j ω * F.selectedProfile CX ρ j ω) q (completedLaw M) ≤
          ENNReal.ofReal ς * childWeightBound d γ h k * i.profile CX ρ)
    (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3) :
    ∃ F : RootDecomposition M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T w (treeCutoff h v cv w) z
        s₀ rs D aStar
        (fun ω ↦ i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w (treeCutoff h v cv w))
          (rootError M.nu M.gamma (sigmaBar M) w (treeCutoff h v cv w) s₀ rs) ω *
          childWeight M.nu M.gamma (sigmaBar M) cb θ h (childWindow h w z) k ω),
      IsTreeWindow n h r v w → w.scale ≠ bottomScale n h r b → z ∈ cellIndex d 0 h →
      i.factors.length ≤ D → i.rate ≤ aStar →
      eLpNorm F.free q (completedLaw M) ≤ childWeightBound d γ h k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ F.mult j ω * F.selectedProfile CX ρ j ω) q (completedLaw M) ≤
          ENNReal.ofReal ς * childWeightBound d γ h k * i.profile CX ρ := by
  by_cases hw : IsTreeWindow n h r v w ∧ w.scale ≠ bottomScale n h r b ∧
      z ∈ cellIndex d 0 h ∧ i.factors.length ≤ D ∧ i.rate ≤ aStar
  swap
  · exact ⟨⟨0, fun _ ↦ ⊤, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, measurable_const,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      Filter.Eventually.of_forall fun _ ↦ by simp⟩,
      fun h1 h2 h3 h4 h5 ↦ (hw ⟨h1, h2, h3, h4, h5⟩).elim⟩
  obtain ⟨htree, hbot, hz, hi, ha⟩ := hw
  obtain ⟨⟨a, ha1, hab, hws⟩, -⟩ := htree.exists_scale hv
  have ha2 : 2 ≤ a := by
    have hne : a ≠ min b 1 := fun e ↦ hbot (by rw [hws, e]; rfl)
    omega
  have hwT : w.scale ∈ T := hws ▸ hadapt.1 a (by omega) hab
  have hchild : w.scale - (h : ℤ) = residueScale n h r ((a - 1 : ℕ) : ℤ) := by
    rw [hws, residueScale, residueScale, Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast
    ring
  have hwroot : IsRoot h Nstar w (treeCutoff h v cv w) T := by
    by_cases hwv : w = v
    · have e : treeCutoff h v cv w = cv := by simp only [treeCutoff, ite_eq_left hwv]
      rw [e, hwv]
      exact hroot
    · have e : treeCutoff h v cv w = w.scale + h := by simp only [treeCutoff, ite_eq_right hwv]
      rw [e]
      refine ⟨le_add_of_nonneg_right (Int.natCast_nonneg h), ?_, hwT, hroot.2.2.2⟩
      have : (h : ℤ) ≤ (Nstar : ℤ) * h :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hN)
      omega
  have hn : n + 2 ≤ w.scale - h := by
    rw [hchild, residueScale]
    have : (0 : ℤ) ≤ ((a - 1 : ℕ) : ℤ) * h :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hzT : (childWindow h w z).scale ∈ T := by
    change w.scale - (h : ℤ) ∈ T
    rw [hchild]
    exact hadapt.1 (a - 1) (by omega) (by omega)
  obtain ⟨F, -, hF⟩ := hsplit w _ hwroot z hz hzT hn i hi ha k
  exact ⟨F, fun _ _ _ _ _ ↦ hF⟩

/-- The maximal observable `S^♭_V` of a window of scale at least `L₀ + 2` is measurable for the
product σ-algebra of the shell fields. -/
theorem wtChildren_measurable_flatObservable [NeZero d] (M : ABKModel d) (Cδ : ℝ) {n : ℤ} {p : ℝ}
    (e' : Vec d) (top : ℤ) {v : Window d} (hn : n + 2 ≤ v.scale) (hp : 0 ≤ p) :
    Measurable (flatObservable (sigmaBar M) Cδ M.nu n e' p top v) :=
  measurable_flatObservable (mΩ := MeasurableSpace.pi) M.nu_pos (sigmaBar M) Cδ e' hn hp
    fun l _ x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)

/-- Proposition p.wt.tree at the root of the tree of `v` (AZ §8, lines 560–570),
for any top at least `v.scale`. The chosen root decompositions give the explicit size `Ξ`
for each pure index, together with the norm bounds used to control its conditional second moment.
The estimate is almost sure and conditions on the window's outside σ-algebra.
The Gaussian and rare-event bounds use the same coefficient `csg` as `Φ`. -/
theorem exists_wtChildren_child_pointwise_gaussian_of_if_top (hTree : AnomalousScaling.Interfaces.wtTreeStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    let cut := treeCutoff h v cv v
    let σ := sigmaBar M
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let θ₁ := thetaOne cT cstar γ h
    let q := ENNReal.ofReal (4 * p)
    let S := if v.scale = bottomScale n h r b then ∅
      else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let Qbar := childWeightBound d γ h
    let Φ := fun ω ↦ ENNReal.ofReal
      (phiWeight csg θ₁ (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
        (windowShellSum γ top v ω))
    let Z := fun (i : PureIndex RootAtom) ↦ i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cut)
      (rootError M.nu M.gamma σ v cut s₀ rs)
    Measurable[outsideSigma M v] Φ ∧ (∫⁻ ω, Φ ω ^ (4 : ℝ) ∂completedLaw M) ≤ 81 ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum γ top v ω ^ 2)) ∂completedLaw M) ≤ 2 ∧
    (phiCoefficient Csl (chiConstant d) (badConstant d h)) ^ (20 * p) *
      Real.exp (-(csg * θ₁ ^ 2 / 2)) ≤ 1 ∧
    ∃ ς : ℝ, ∃ F : ∀ (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cut z s₀ rs D aStar
        (fun ω ↦ Z i ω * childWeight M.nu M.gamma σ cbT θ₁ h (childWindow h v z) k ω),
      ∀ (i : PureIndex RootAtom), i.factors.length ≤ D → i.rate ≤ aStar →
        let P := i.profile CX ρ
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P (Z i) S fun z ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ (ENNReal.ofReal ς) P Qbar (F z i)
        (∀ z ∈ S, ∀ k, eLpNorm (F z i k).free q (completedLaw M) ≤ Qbar k * P ∧
          ∑ j, eLpNorm (fun ω ↦ (F z i k).mult j ω * (F z i k).selectedProfile CX ρ j ω)
            q (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * P) ∧
        Measurable[completedSigma M] (Z i) ∧ Measurable[outsideSigma M v] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M v) (completedLaw M)
            (fun η ↦ Z i η ^ p * flatObservable σ Cδ M.nu n e' p top v η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p *
            robustMax M M.nu γ θ₁ n h r e' p ((b : ℤ) - 1) * Ξ ω * Φ ω := by
  obtain ⟨Ctr, hCtr, Csl, hCsl, cb, hcb, Cδ₀, hCδ₀, csg₀, hcsg₀, H⟩ := hTree d hd hcstar hκ
  obtain ⟨csg₁, hcsg₁, -, htail⟩ := windowShellSum_gaussian d
  set csg : ℝ := min csg₀ csg₁ with hcsgdef
  have hcsg : 0 < csg := lt_min hcsg₀ hcsg₁
  refine ⟨Ctr, hCtr, Csl, hCsl, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, fun Cδ hCδ cT hcT ↦ ?_⟩
  intro s₀ CX δcnt ε₀ hs₀ hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  have hcT1 : cT ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcT.1, hcT.2.trans hcb.2⟩
  obtain ⟨CfrS, -, hsplit⟩ := exists_weighted_child_split d hd hcstar hκ hs₀ hCX hδ hε Nstar
    aStar D N hN hND hcap hNs hN4
  obtain ⟨CfrZ, γZ, -, hγZ, hsizes⟩ := exists_weighted_conditional_sizes d hd hcstar.1 hκ.1 hs₀
    (ε₀ := ε₀) ⟨hε.1, hε.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hCX) D aStar
  obtain ⟨CfrT, hCfrT, H⟩ := H hs₀ hCX hδ hε Nstar D aStar hN
  refine ⟨max CfrT (max CfrS CfrZ), hCfrT.trans (le_max_left ..), fun Ct hCt ↦ ?_⟩
  have hCtT : CfrT ≤ Ct := (le_max_left ..).trans hCt
  have hCtS : CfrS ≤ Ct := ((le_max_left ..).trans (le_max_right ..)).trans hCt
  have hCtZ : CfrZ ≤ Ct := ((le_max_right ..).trans (le_max_right ..)).trans hCt
  obtain ⟨C', b', cS, hC', hb', hcS, hsplit⟩ := hsplit hCtS hcT1 hcb
  obtain ⟨cR, hcR, H⟩ := H (Cδ := Cδ) (cT := cT) (Ct := Ct) (csg := csg) (C' := C') (b' := b')
    hCδ hcT hCtT ⟨hcsg, min_le_left ..⟩ hC' hb'
  obtain ⟨γW, hγW, hweight⟩ := wtChildren_weight_moment_and_rare_of_one_le (K := 2) d hcstar.1 hκ.1 hcT.1 hcsg hCsl (by norm_num [Set.mem_Icc])
  refine ⟨min cR cS, ⟨lt_min hcR.1 hcS.1, (min_le_left ..).trans hcR.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γR, hγR, H⟩ := H c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  obtain ⟨γS, hγS, hsplit⟩ := hsplit c ⟨hc.1, hc.2.trans (min_le_right ..)⟩
  have hc1 : c ≤ 1 := hc.2.trans ((min_le_left ..).trans hcR.2)
  refine ⟨min (min γR γS) (min γZ γW), ⟨lt_min (lt_min hγR.1 hγS.1) (lt_min hγZ.1 hγW),
    (min_le_left ..).trans ((min_le_left ..).trans hγR.2)⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt top htop
  have hγ : 0 < γ := hr.1
  have hrange : ∀ g, min (min γR γS) (min γZ γW) ≤ g → (γ, p) ∈ admissibleRange κ c g :=
    fun g hg ↦ ⟨hγ, hr.2.1.trans hg, hr.2.2⟩
  obtain ⟨ς, hς0, hς, hsplit⟩ := hsplit
    (hrange γS ((min_le_left ..).trans (min_le_right ..))) h hh
  have Htree := H (hrange γR ((min_le_left ..).trans (min_le_left ..))) M hM hrot h hh ς hς0 hς
    n r hrh e' he' b v hv cv top T hroot hadapt htop
  clear H
  dsimp only at Htree
  choose F hF using fun w z i k ↦ wtChildren_decomposition hN M h n r b v hv cv T hroot hadapt
    γ ς cb (thetaOne cT cstar γ h) (rStar cT cstar γ h) (radiusProfile Ct p γ (rStar cT cstar γ h))
    (ENNReal.ofReal (4 * p))
    (fun w cw hw z hz hzT hn i hi ha ↦ (hsplit M hM hrot T w cw hw n hn z hz hzT i hi ha).2.2)
    w z i k
  have Htree' := Htree F
    (fun w hw hbot z hz i hi ha k ↦ hF w z i k hw hbot hz hi ha) v .root (b : ℤ) hv
  clear Htree
  have hcutv : treeCutoff h v cv v = cv := by simp only [treeCutoff, ite_true]
  let Φ : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (phiWeight csg
    (thetaOne cT cstar γ h) (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
    (windowShellSum γ top v ω))
  have hvcv : v.scale ≤ treeCutoff h v cv v := hcutv.symm ▸ hroot.1
  have hU : outsideSigma M v ≤ completedSigma M := outsideSigma_le_completedSigma M v
  -- the weight
  have hXout := measurable_windowShellSum_outsideSigma M γ top v
  have hΦout : Measurable[outsideSigma M v] Φ := by
    let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M v
    refine Measurable.ennreal_ofReal ?_
    unfold phiWeight psiWeight
    exact (by fun_prop : Measurable fun ω ↦ Real.exp (csg / 128 *
      max (windowShellSum γ top v ω ^ 2 - thetaOne cT cstar γ h ^ 2) 0)).add
      (Measurable.ite (measurableSet_lt measurable_const hXout) measurable_const
        measurable_const)
  have hgauss :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum γ top v ω ^ 2)) ∂completedLaw M ≤ 2 := by
    obtain rfl : M.gamma = γ := hM.1
    have hm : Measurable fun ω ↦ windowShellSum M.gamma top v ω :=
      measurable_windowShellSum _ (ω := id) fun k _ ↦
        (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    rw [wtChildren_lintegral_completedLaw M (((hm.pow_const 2).const_mul csg).exp.ennreal_ofReal)]
    exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)))).trans ((htail M v).2 _).1
  obtain ⟨hΦ4, hrare⟩ := hweight hc1
    (admissibleRange_subset_pressureRange _ _ _ (hrange γW ((min_le_right ..).trans (min_le_right ..)))) h hh
    (Ω := ℤ → ShellField d) (μ := completedLaw M) (hXout.mono hU le_rfl)
    (fun ω ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) (windowShellSize_nonneg _ _ _ _)) hgauss
  refine ⟨hΦout, hΦ4, hgauss, hrare, ς, F v, fun i hi ha ↦ ?_⟩
  have hb : ∀ z ∈ (if v.scale = bottomScale n h r b then ∅
      else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset), ∀ k,
      _ := fun z hz k ↦ by
    split_ifs at hz with hbot
    · simp at hz
    · exact hF v z i k .root hbot ((Set.Finite.mem_toFinset _).1 hz) hi ha
  refine ⟨hb, ?_, ?_, ?_, Htree' i hi ha⟩
  · exact (measurable_pureFactor M M.nu_pos M.gamma (σbar := sigmaBar M)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T v hvcv s₀ (rStar cT cstar γ h)
      i).mono (sigmaLE_le_completedSigma M _ _) le_rfl
  · exact measurable_windowSize _ _ _ _ _ fun z _ ↦
      measurable_childSize (completedLaw M) inf_le_left _ _ _ _ _ _ _
  · exact (hsizes hc1 (hrange γZ ((min_le_right ..).trans (min_le_left ..))) M hM hrot hcT.1
      hCtZ h hh T v (treeCutoff h v cv v) hvcv i hi ha (ENNReal.ofReal ς)
      (childWeightBound d γ h) _ (fun z ↦ z) (fun z k ↦ F v z i k)
      (fun z hz k ↦ (hb z hz k).1) (fun z hz k ↦ (hb z hz k).2)).1

/-- Proposition p.wt.tree at the root of the tree of `v` (AZ §8, lines 560–570),
for any top at least `v.scale`. The chosen root decompositions give the explicit size `Ξ`
for each pure index, together with the norm bounds used to control its conditional second moment.
The estimate is almost sure and conditions on the window's outside σ-algebra. -/
theorem exists_wtChildren_child_pointwise_of_if_top (hTree : AnomalousScaling.Interfaces.wtTreeStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    let cut := treeCutoff h v cv v
    let σ := sigmaBar M
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let θ₁ := thetaOne cT cstar γ h
    let q := ENNReal.ofReal (4 * p)
    let S := if v.scale = bottomScale n h r b then ∅
      else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let Qbar := childWeightBound d γ h
    let Φ := fun ω ↦ ENNReal.ofReal
      (phiWeight csg θ₁ (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
        (windowShellSum γ top v ω))
    let Z := fun (i : PureIndex RootAtom) ↦ i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cut)
      (rootError M.nu M.gamma σ v cut s₀ rs)
    Measurable[outsideSigma M v] Φ ∧ (∫⁻ ω, Φ ω ^ (4 : ℝ) ∂completedLaw M) ≤ 81 ∧
    ∃ ς : ℝ, ∃ F : ∀ (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cut z s₀ rs D aStar
        (fun ω ↦ Z i ω * childWeight M.nu M.gamma σ cbT θ₁ h (childWindow h v z) k ω),
      ∀ (i : PureIndex RootAtom), i.factors.length ≤ D → i.rate ≤ aStar →
        let P := i.profile CX ρ
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P (Z i) S fun z ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ (ENNReal.ofReal ς) P Qbar (F z i)
        (∀ z ∈ S, ∀ k, eLpNorm (F z i k).free q (completedLaw M) ≤ Qbar k * P ∧
          ∑ j, eLpNorm (fun ω ↦ (F z i k).mult j ω * (F z i k).selectedProfile CX ρ j ω)
            q (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * P) ∧
        Measurable[completedSigma M] (Z i) ∧ Measurable[outsideSigma M v] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M v) (completedLaw M)
            (fun η ↦ Z i η ^ p * flatObservable σ Cδ M.nu n e' p top v η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p *
            robustMax M M.nu γ θ₁ n h r e' p ((b : ℤ) - 1) * Ξ ω * Φ ω := by
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top hTree d hd hcstar hκ
  refine ⟨Ctr, hCtr, Csl, hCsl, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro Cδ hCδ cT hcT s₀ CX δcnt ε₀ hs₀ hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H Cδ hCδ cT hcT hs₀ hCX hδ hε Nstar aStar D N hN hND hcap hNs hN4
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  obtain ⟨c₀, hc₀, hsmall⟩ := H Ct hCt
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc
  obtain ⟨γ₀, hγ₀, hwindow⟩ := hsmall c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt top htop
  obtain ⟨hΦ, hΦ4, -, -, hpointwise⟩ :=
    hwindow hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt top htop
  exact ⟨hΦ, hΦ4, hpointwise⟩

/-- **Proposition p.wt.tree at a child with a general top** (`08:723-727`): the statement of
`exists_wtChildren_child_bound_of_if` for every top `l̄ ≥ m_b` of the maximal observable instead of
`m_b + h`, and for every `C_δ ≥ C_δ₀`. -/
theorem exists_wtChildren_child_bound_of_if_top (hTree : AnomalousScaling.Interfaces.wtTreeStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  obtain ⟨Ctr, hCtr, Csl, -, csg, -, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_pointwise_of_if_top hTree d hd hcstar hκ
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro Cδ hCδ cT hcT s₀ CX δcnt ε₀ hs₀ hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  rcases H Cδ hCδ cT hcT hs₀ hCX hδ hε Nstar aStar D N hN hND hcap hNs hN4 with
    ⟨Cfr, hCfr, hlarge⟩
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  rcases hlarge Ct hCt with ⟨c₀, hc₀, hsmall⟩
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  rcases hsmall c hc with ⟨γ₀, hγ₀, hwindow⟩
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt top htop Y ι _ E hE
  obtain ⟨hΦ, hΦ4, ς, F, H⟩ :=
    hwindow hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt top htop
  have hp1 : 1 ≤ p := one_le_two.trans hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hn : n + 2 ≤ v.scale := by
    rw [hv, residueScale]
    have : (0 : ℤ) ≤ (b : ℤ) * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hSflat : Measurable[completedSigma M]
      (flatObservable (sigmaBar M) Cδ M.nu n e' p top v) :=
    (wtChildren_measurable_flatObservable M Cδ e' top hn hp0.le).mono (pi_le_completedSigma M) le_rfl
  let Z : ι → (ℤ → ShellField d) → ℝ≥0∞ := fun α ↦ (E.index α).eval
    (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v (treeCutoff h v cv v))
    (rootError M.nu M.gamma (sigmaBar M) v (treeCutoff h v cv v) s₀ (rStar cT cstar γ h))
  have hdom : ∀ᵐ ω ∂completedLaw M, Y ω ≤ ∑' α, E.coeff α ω * Z α ω := by
    simpa only [Z, treeCutoff, ite_true] using E.dominates
  have hIndex := fun α ↦ (H (E.index α) (hE α).1 (hE α).2).2
  exact wtChildren_lintegral_rpow_mul_le (μ := completedLaw M) (outsideSigma_le_completedSigma M v)
    hp1 hSflat hΦ hΦ4 E.measurable_coeff (fun α ↦ (hIndex α).1) (fun α ↦ (hIndex α).2.1)
    (fun α ↦ (hIndex α).2.2.1)
    (A := ENNReal.ofReal Ctr *
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p))
    (t := fun α ↦ (E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    hdom fun α ↦ ((hIndex α).2.2.2).mono fun ω hω ↦ by
      refine hω.trans_eq ?_
      have e : ∀ x t : ℝ≥0∞, (ENNReal.ofReal Ctr * x ^ (1 / p) * t) ^ p =
          (ENNReal.ofReal Ctr * t) ^ p * x := fun x t ↦ by
        rw [mul_right_comm, ENNReal.mul_rpow_of_nonneg _ (x ^ (1 / p)) hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      rw [e]

/-- **Proposition p.wt.tree at a child**, integrated (`08:723-727`). -/
theorem exists_wtChildren_child_bound_of_if (hTree : AnomalousScaling.Interfaces.wtTreeStmt) (d : ℕ)
    [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ ≥ (1 : ℝ), ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p (v.scale + h) v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_bound_of_if_top hTree d hd hcstar hκ
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, fun cT hcT ↦ ?_⟩
  intro s₀ CX δcnt ε₀ hs₀ hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H Cδ₀ le_rfl cT hcT hs₀ hCX hδ hε Nstar aStar D N hN hND hcap hNs hN4
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, fun hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt Y ι _ E hE ↦ ?_⟩
  exact H hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hadapt (v.scale + h)
    (le_add_of_nonneg_right (Int.natCast_nonneg h)) Y ι E hE

end AnomalousScaling.Weighted
