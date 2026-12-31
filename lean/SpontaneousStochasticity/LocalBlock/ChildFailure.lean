module

public import SpontaneousStochasticity.LocalBlock.GoodTestTails
import SpontaneousStochasticity.LocalBlock.NeighborCounts
import SpontaneousStochasticity.LocalBlock.NeighborTranslation

/-! # A uniform failure bound for the good-child event -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Holderlocal Interfaces.Common

/-- At fixed (k) the combined lower-shell failure probability is
exponentially small in the inverse square root of the shell exponent.
The tail applies to every center on the fine lattice, including the
child centers at spacing (3^{m+k-1}). -/
theorem localBlock_childGood_tail (d : ℕ) [NeZero d] (cstar Creg δ : ℝ)
    (hcs : 0 < cstar) (hreg : isCutoffPairingRegularityConstant d cstar Creg)
    (hδ : 0 < δ) (k : ℤ) (hk : 2 ≤ k) :
    ∃ γ₀ C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (l : Fin d → ℤ),
        P.toMeasure.real (localBlock_childGood hP ν Creg δ 40 m k hk
          ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)))ᶜ ≤ C * Real.exp (-c / Real.sqrt γ) := by
  obtain ⟨gD, cδ, cΛ, hgD, hcδ, hcΛ, hcoarse⟩ :=
    localBlock_goodCoarseSets_tail d cstar δ hcs hδ
  obtain ⟨gN, hgN, hgN₁, hdepth⟩ := localBlock_goodTileDepth_tail d cstar Creg hreg
  have hCreg : 0 < Creg := by
    obtain ⟨_, _, _, _, _, hC, _⟩ := hreg
    exact zero_lt_one.trans_le hC
  let cN : ℝ := Real.log 2 / Real.log 3
  let c := min cN (min cδ cΛ)
  let a := (3 : ℝ) ^ (d * (k + 2).toNat)
  let b := 8 * Real.exp 1 * (3 : ℝ) ^ (d * 2)
  let bN := (3 : ℝ) ^ (2 * d) * (Creg * Real.exp (Creg ^ 2))
  let C := (4 * Real.exp 1 * a + 8 * Real.exp 1 * a) + (7 * (3 : ℝ) ^ k) ^ d * (b + bN)
  have hc : 0 < c := lt_min (by dsimp only [cN]; positivity) (lt_min hcδ hcΛ)
  have hC : 0 < C := by dsimp only [C, a, b, bN]; positivity
  refine ⟨min gD gN, C, c, lt_min hgD hgN, (min_le_right _ _).trans hgN₁, hC, hc, ?_⟩
  intro γ hγ hsmall P hP ν m l
  let z : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let j := m + k + 2
  let W := openCube z ((3 : ℝ) ^ j)
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  let σ := effectiveDiffusivity P hP m ν
  let S := localBlock_fineNeighbors m k z
  let y (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (a i : ℝ)
  let h (a : S) : openCube (y a.1) ((3 : ℝ) ^ (m + 2)) ⊆ W :=
    localBlock_fineNeighbor_window_subset m k hk z (y a.1)
      ((localBlock_mem_fineNeighbors m k z a.1).mp a.2)
  let F : ℝ := Real.exp (-c / Real.sqrt γ)
  have hg₁ : γ ≤ 1 := hsmall.trans ((min_le_right _ _).trans (hgN₁.trans (by norm_num)))
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hγs : γ ≤ Real.sqrt γ :=
    Real.le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_right hγ.le hg₁)
  have hrate (r : ℝ) (hr : c ≤ r) : Real.exp (-r / γ) ≤ F := by
    dsimp only [F]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact (div_le_div_of_nonneg_left hc.le hγ hγs).trans
      (div_le_div_of_nonneg_right hr hγ.le)
  have hrateN : Real.exp (-cN / Real.sqrt γ) ≤ F := by
    dsimp only [F]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hs.le
  have hj : m + ((k + 2).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (by omega)]
    dsimp only [j]
    omega
  have hself : openCube z ((3 : ℝ) ^ (m + ((k + 2).toNat : ℤ))) ⊆ W := by rw [hj]
  have eqDefect (q : ℤ) (hq : openCube z ((3 : ℝ) ^ q) ⊆ W) (heq : q = j) :
      localBlock_goodDefectSet W q z hq m ν σ δ =
        localBlock_goodDefectSet W j z le_rfl m ν σ δ := by
    subst q
    rfl
  have eqElliptic (q : ℤ) (hq : openCube z ((3 : ℝ) ^ q) ⊆ W) (heq : q = j) :
      localBlock_goodEllipticitySet W q z hq m ν σ 40 =
        localBlock_goodEllipticitySet W j z le_rfl m ν σ 40 := by
    subst q
    rfl
  have hco := hcoarse hγ (hsmall.trans (min_le_left _ _)) hP ν m (k + 2).toNat z W hself
  have hD : P.toMeasure.real (localBlock_goodDefectSet W j z le_rfl m ν σ δ)ᶜ ≤
      4 * Real.exp 1 * a * F := by
    have hh := hco.1
    rw [eqDefect _ hself hj] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_of_right_le (min_le_left _ _)))
      (by positivity))
  have hA : P.toMeasure.real (localBlock_goodEllipticitySet W j z le_rfl m ν σ 40)ᶜ ≤
      8 * Real.exp 1 * a * F := by
    have hh := hco.2
    rw [eqElliptic _ hself hj] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrate _ (min_le_of_right_le (min_le_right _ _)))
      (by positivity))
  let E (a : S) := (localBlock_goodEllipticitySet W (m + 2) (y a.1) (h a) m ν σ 40)ᶜ ∪
    {ω | 2 < holderTileDepthFactor hP ν Creg m (y a.1) ω}
  have hE (a : S) : P.toMeasure.real (E a) ≤ (b + bN) * F := by
    have hF := (hcoarse hγ (hsmall.trans (min_le_left _ _)) hP ν m 2 (y a.1) W (h a)).2
    have hN := hdepth hγ (hsmall.trans (min_le_right _ _)) hP ν m (y a.1)
    rw [holderTiles_card, Nat.cast_pow, Nat.cast_ofNat] at hN
    refine (measureReal_union_le _ _).trans ?_
    have hb : (0 : ℝ) ≤ b := by dsimp only [b]; positivity
    have hbN : (0 : ℝ) ≤ bN := by dsimp only [bN]; positivity
    have hF' := hF.trans (mul_le_mul_of_nonneg_left
      (hrate _ (min_le_of_right_le (min_le_right _ _))) hb)
    have hN' := hN.trans ((le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hrateN hbN))
    exact (add_le_add hF' hN').trans_eq (add_mul b bN F).symm
  have hset : (localBlock_childGood hP ν Creg δ 40 m k hk z)ᶜ =
      (localBlock_goodDefectSet W j z le_rfl m ν σ δ)ᶜ ∪
        (localBlock_goodEllipticitySet W j z le_rfl m ν σ 40)ᶜ ∪ ⋃ a : S, E a := by
    ext ω
    simp only [Set.mem_compl_iff, localBlock_childGood, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, not_and_or, not_forall, not_le, Set.mem_union, Set.mem_iUnion, E, W, j, σ, S, y]
  have hn : (S.card : ℝ) ≤ (7 * (3 : ℝ) ^ k) ^ d := by
    have eq := localBlock_fineNeighbors_translate m k (0 : Vec d) l
    rw [zero_add] at eq
    dsimp only [S, z]
    rw [eq, Finset.card_map]
    exact localBlock_card_fineNeighbors m k (by omega)
  change P.toMeasure.real (localBlock_childGood hP ν Creg δ 40 m k hk z)ᶜ ≤ _
  rw [hset]
  refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le E)) |>.trans ?_
  have hsum : (∑ a : S, P.toMeasure.real (E a)) ≤ (7 * (3 : ℝ) ^ k) ^ d * ((b + bN) * F) := by
    calc
      _ ≤ ∑ _ : S, (b + bN) * F := Finset.sum_le_sum fun a _ => hE a
      _ = (S.card : ℝ) * ((b + bN) * F) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by dsimp only [b, bN, F]; positivity)
  exact (add_le_add (add_le_add hD hA) hsum).trans_eq (by dsimp only [C]; ring)

end SpontaneousStochasticity.LocalBlock
