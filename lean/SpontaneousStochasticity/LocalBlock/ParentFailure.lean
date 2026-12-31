module

public import SpontaneousStochasticity.LocalBlock.ParentGood
import SpontaneousStochasticity.LocalBlock.ChildFailure

/-! # The failure tail of the parent event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Interfaces.Common

/-- At fixed cell spacings, the two extra parent tests and a bounded
number of good-child tests retain the same small failure probability. -/
theorem localBlock_parentGood_tail (d : ℕ) [NeZero d] (cstar Creg δ : ℝ)
    (hcs : 0 < cstar) (hreg : isCutoffPairingRegularityConstant d cstar Creg)
    (hδ : 0 < δ) (k : ℤ) (hk : 2 ≤ k) (s J : ℕ) :
    ∃ γ₀ C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (Z : Finset (Vec d)),
        Z.card ≤ J →
        (∀ y ∈ Z, ∃ l : Fin d → ℤ, y = (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)) →
        P.toMeasure.real (localBlock_parentGood hP ν Creg δ 40 m k hk (m + (s : ℤ)) z Z)ᶜ ≤
          C * Real.exp (-c / Real.sqrt γ) := by
  obtain ⟨gD, cδ, cΛ, hgD, hcδ, hcΛ, hcoarse⟩ :=
    localBlock_goodCoarseSets_tail d cstar δ hcs hδ
  obtain ⟨gZ, CZ, cZ, hgZ, hgZ₁, hCZ, hcZ, hchild⟩ :=
    localBlock_childGood_tail d cstar Creg δ hcs hreg hδ k hk
  let c := min cZ (min cδ cΛ)
  let CD : ℝ := 4 * Real.exp 1 * (3 : ℝ) ^ (d * (s + 1))
  let CA : ℝ := 8 * Real.exp 1 * (3 : ℝ) ^ (d * (s + 3))
  let C := CD + CA + J * CZ
  have hc : 0 < c := lt_min hcZ (lt_min hcδ hcΛ)
  have hC : 0 < C := by dsimp only [C, CD, CA]; positivity
  refine ⟨min gD gZ, C, c, lt_min hgD hgZ, (min_le_right _ _).trans hgZ₁, hC, hc, ?_⟩
  intro γ hγ hsmall P hP ν m z Z hcard hZ
  let n := m + (s : ℤ)
  let W := openCube z ((3 : ℝ) ^ (n + 3))
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n + 3) z)
  let σ := effectiveDiffusivity P hP m ν
  let F := Real.exp (-c / Real.sqrt γ)
  have hg₁ : γ ≤ 1 := hsmall.trans ((min_le_right _ _).trans (hgZ₁.trans (by norm_num)))
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hγs : γ ≤ Real.sqrt γ := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_of_le_one_right hγ.le hg₁
  have hrate (r : ℝ) (hr : c ≤ r) : Real.exp (-r / γ) ≤ F := by
    dsimp only [F]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact (div_le_div_of_nonneg_left hc.le hγ hγs).trans
      (div_le_div_of_nonneg_right hr hγ.le)
  have h₁ : m + ((s + 1 : ℕ) : ℤ) = n + 1 := by dsimp only [n]; push_cast; omega
  have h₃ : m + ((s + 3 : ℕ) : ℤ) = n + 3 := by dsimp only [n]; push_cast; omega
  have hsD : openCube z ((3 : ℝ) ^ (m + ((s + 1 : ℕ) : ℤ))) ⊆ W := by
    rw [h₁]
    exact localBlock_parent_inner_window z n
  have hsA : openCube z ((3 : ℝ) ^ (m + ((s + 3 : ℕ) : ℤ))) ⊆ W := by rw [h₃]
  let ED := localBlock_goodDefectSet W (n + 1) z (localBlock_parent_inner_window z n) m ν σ δ
  let EA := localBlock_goodEllipticitySet W (n + 3) z le_rfl m ν σ 40
  have eqDefect (q : ℤ) (hq : openCube z ((3 : ℝ) ^ q) ⊆ W) (heq : q = n + 1) :
      localBlock_goodDefectSet W q z hq m ν σ δ = ED := by
    subst q
    rfl
  have eqElliptic (q : ℤ) (hq : openCube z ((3 : ℝ) ^ q) ⊆ W) (heq : q = n + 3) :
      localBlock_goodEllipticitySet W q z hq m ν σ 40 = EA := by
    subst q
    rfl
  have hD : P.toMeasure.real EDᶜ ≤ CD * F := by
    have hh := (hcoarse hγ (hsmall.trans (min_le_left _ _)) hP ν m (s + 1) z W hsD).1
    rw [eqDefect _ hsD h₁] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_of_right_le (min_le_left _ _)))
      (by positivity))
  have hA : P.toMeasure.real EAᶜ ≤ CA * F := by
    have hh := (hcoarse hγ (hsmall.trans (min_le_left _ _)) hP ν m (s + 3) z W hsA).2
    rw [eqElliptic _ hsA h₃] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_of_right_le (min_le_right _ _)))
      (by positivity))
  let EZ (y : Z) := (localBlock_childGood hP ν Creg δ 40 m k hk y.1)ᶜ
  have hE (y : Z) : P.toMeasure.real (EZ y) ≤ CZ * F := by
    obtain ⟨l, hl⟩ := hZ y.1 y.2
    have hh := hchild hγ (hsmall.trans (min_le_right _ _)) hP ν m l
    dsimp only [EZ]
    rw [hl]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hCZ.le)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hs.le
  have hset : (localBlock_parentGood hP ν Creg δ 40 m k hk n z Z)ᶜ = EDᶜ ∪ EAᶜ ∪ ⋃ y : Z, EZ y := by
    ext ω
    simp only [localBlock_parentGood, ED, EA, EZ, W, σ, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.mem_union, not_and_or, Set.mem_iInter, not_forall, Set.mem_iUnion, Subtype.exists]
  change P.toMeasure.real (localBlock_parentGood hP ν Creg δ 40 m k hk n z Z)ᶜ ≤ _
  rw [hset]
  refine ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le EZ))).trans ?_
  have hZsum : (∑ y : Z, P.toMeasure.real (EZ y)) ≤ J * (CZ * F) := by
    refine (Finset.sum_le_sum (fun y _ => hE y)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by dsimp only [F]; positivity)
  exact (add_le_add (add_le_add hD hA) hZsum).trans_eq (by dsimp only [C]; ring)

end SpontaneousStochasticity.LocalBlock
