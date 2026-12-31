module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.TransferB.Lemma
import AnomalousScaling.Root.CountBC.Holder
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of canonical errors seen from a child

Step 1 of AZ Lemma `l.wt.split` (sections/08-weighted.tex:495–497). Each subset of
the original list specifies the factors kept at the child. Its random radii are
selected jointly and contribute just their selected profiles.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

open Classical in
/-- Expanding the factors of the parent pure index produces one term per subset of retained
errors. The count exponential is handled separately, so these child indices have rate zero. The orders are those
with `√(pγ) ≤ γ ^ β`. -/
theorem exists_errorBranches_child_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ β : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hβ : 0 < β) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (D : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → cT ≤ 1 → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (L : List (RootAtom × ℕ)), L.length ≤ D →
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let t := radiusProfile Ct p γ rs
      let parent := rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs
      let child := rootError M.nu M.gamma (sigmaBar M) v w.scale s₀ rs
      let ι := Fin L.length
      ∃ (F : Finset ι → (ℤ → ShellField d) → ℝ≥0∞)
        (J : Finset ι → (ℤ → ShellField d) → PureIndex RootAtom),
        (∀ S, Measurable[outsideSigma M v ⊓ localSigma M w cw] (F S)) ∧
        (∀ S j, MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] {ω | J S ω = j}) ∧
        (∀ S ω, (J S ω).rate = 0 ∧ (J S ω).factors.length = S.card) ∧
        (∀ ω, (∏ j : ι, parent L[j.val] ω) ≤
          ∑ S : Finset ι, F S ω * (J S ω).eval (fun _ ↦ 1) child ω) ∧
        ∀ S : Finset ι, eLpNorm (fun ω ↦ F S ω * (J S ω).profile 0 t)
            (ENNReal.ofReal (32 * p)) (completedLaw M) ≤
          (1 / 4 : ℝ≥0∞) ^ (L.length - S.card) *
            ENNReal.ofReal (Cfr * (3 : ℝ) ^ (-s₀ * (h : ℝ))) ^ S.card *
            (∏ j : ι, t L[j.val].2) := by
  obtain ⟨Cfr, K, γa, hCfr, hK, hγa, htransfer⟩ :=
    exists_canonicalError_child_split_of_budgets d hd cstar hcstar κ hκ s₀ hs₀.1 (16 * ((D : ℝ) + 3))
  obtain ⟨γb, hγb, hbudget⟩ :=
    exists_rarePower_budget_threshold hκ hβ (lt_min one_pos (inv_pos.2 hK))
  refine ⟨Cfr, min γa γb, hCfr, ⟨lt_min hγa.1 hγb.1, (min_le_left ..).trans hγa.2⟩, ?_⟩
  intro γ p hγ hp hpow M hM hrot cT Ct hcT hcT' hCt h hh w cw hw z hz L hL v rs t parent child ι
  let s (j : ι) : ℝ := if L[j.val].1.2 then s₀ else 1 / 32
  have hs (j : ι) : s₀ ≤ s j ∧ s j ≤ 1 / 32 := by
    dsimp only [s]
    split <;> exact ⟨by first | exact le_rfl | exact hs₀.2, by first | exact le_rfl | exact hs₀.2⟩
  have hrs : 0 ≤ rs := by dsimp [rs, rStar]; exact by positivity
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨hb₁, hb₂, -⟩ := hbudget ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ hp₀ hpow hh
  have hshift : Real.sqrt (p * γ) * h ≤ 1 := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) h), ← Real.sqrt_mul (mul_nonneg hp₀ hγ.1.le),
      Real.sqrt_le_one, mul_assoc]
    exact hb₂.trans (min_le_left ..)
  have hdata (j : ι) := htransfer γ p hγ.1 (hγ.2.trans (min_le_left ..)) hp
    ((mul_le_mul_of_nonneg_left (hb₁.trans (min_le_right ..)) hK.le).trans_eq (mul_inv_cancel₀ hK.ne'))
    M hM hrot cT hcT hcT' Ct hCt h hh hshift w cw hw z hz
    L[j.val].1.1 (s j) (2 ^ L[j.val].2 * rs) (hs j).1 (hs j).2 (by positivity)
  choose N u G hN hu hG hpoint hmoment using hdata
  let dil : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-s₀ * (h : ℝ)))
  let B (S : Finset ι) (j : ι) (ω : ℤ → ShellField d) := if j ∈ S then dil * G j ω else u j ω
  let A (j : ι) (ω : ℤ → ShellField d) : RootAtom × ℕ := ((.pl, L[j.val].1.2), N j ω)
  let F (S : Finset ι) (ω : ℤ → ShellField d) := ∏ j, B S j ω
  let J (S : Finset ι) (ω : ℤ → ShellField d) : PureIndex RootAtom :=
    ⟨0, S.toList.map fun j ↦ A j ω⟩
  have hB (S : Finset ι) (j : ι) : Measurable[outsideSigma M v ⊓ localSigma M w cw] (B S j) := by
    by_cases hj : j ∈ S
    · simpa only [B, ite_eq_left hj] using
        (hG j).const_mul dil
    · simpa only [B, ite_eq_right hj] using hu j
  have hJ (S : Finset ι) (i : PureIndex RootAtom) :
      MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] {ω | J S ω = i} := by
    let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M w ⊓ localSigma M w cw
    have H : Measurable (fun ω ↦ fun j : ι ↦ N j ω) := Measurable.of_eval hN
    let N' : (ι → ℕ) → PureIndex RootAtom :=
      fun x ↦ ⟨0, S.toList.map fun j ↦ ((.pl, L[j.val].1.2), x j)⟩
    change MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] ((fun ω ↦ fun j : ι ↦ N j ω) ⁻¹' {x | N' x = i})
    exact H ((Set.to_countable _).measurableSet)
  refine ⟨F, J, fun S ↦ Finset.measurable_fun_prod _ fun j _ ↦ hB S j, hJ,
    fun S ω ↦ ⟨rfl, by simp only [J, List.length_map, Finset.length_toList]⟩, ?_, ?_⟩
  · intro ω
    have hpt (j : ι) : parent L[j.val] ω ≤ u j ω + dil * G j ω * child (A j ω) ω := by
      refine (hpoint j ω).trans (add_le_add_right (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl) _)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right (hs j).1 (Nat.cast_nonneg h))))
    refine (Finset.prod_le_prod fun j _ ↦ hpt j).trans_eq ?_
    rw [show (fun j : ι ↦ u j ω + dil * G j ω * child (A j ω) ω) =
      (fun j ↦ dil * G j ω * child (A j ω) ω + u j ω) from funext fun _ ↦ add_comm _ _,
      Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [J, PureIndex.eval, pow_zero, one_mul, List.map_map, Finset.prod_map_toList, F]
    rw [Finset.prod_mul_distrib]
    have hsplit : (∏ j, B S j ω) = (∏ j ∈ S, dil * G j ω) * ∏ j ∈ Sᶜ, u j ω := by
      rw [← Finset.prod_mul_prod_compl (s := S) (f := fun j ↦ B S j ω)]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ ite_eq_left hj
      · exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_compl.1 hj)
    rw [hsplit]
    ac_rfl
  · intro S
    let b (j : ι) (ω : ℤ → ShellField d) :=
      B S j ω * (if j ∈ S then t (N j ω) else 1)
    have hEq : (fun ω ↦ F S ω * (J S ω).profile 0 t) = (fun ω ↦ ∏ j, b j ω) := by
      funext ω
      simp only [F, J, PureIndex.profile, Nat.zero_min, pow_zero, one_mul, List.map_map,
        Finset.prod_map_toList, b, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_mul_prod_compl (s := S) (f := fun j ↦ if j ∈ S then t (N j ω) else 1)]
      rw [show (∏ j ∈ Sᶜ, if j ∈ S then t (N j ω) else 1) = 1 from
        Finset.prod_eq_one fun j hj ↦ ite_eq_right (Finset.mem_compl.1 hj), mul_one]
      exact Finset.prod_congr rfl fun j hj ↦ (ite_eq_left hj).symm
    rw [hEq]
    let m : ℝ := (L.length : ℝ) * (32 * p)
    have hq : 0 < 32 * p := by positivity
    have hm' : m ≤ 8 * (16 * ((D : ℝ) + 3)) * p := by
      have hD : (L.length : ℝ) ≤ D := by exact_mod_cast hL
      have H := mul_le_mul_of_nonneg_right hD (show 0 ≤ 32 * p by positivity)
      dsimp only [m]
      nlinarith only [H, hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (by positivity : 0 ≤ p)]
    have hout : outsideSigma M v ⊓ localSigma M w cw ≤ completedSigma M := inf_le_left.trans (outsideSigma_le_completedSigma M v)
    have hsel : outsideSigma M w ⊓ localSigma M w cw ≤ completedSigma M := inf_le_left.trans (outsideSigma_le_completedSigma M w)
    have hb (j : ι) : Measurable[completedSigma M] (b j) := by
      have hNj : Measurable[completedSigma M] (N j) := (hN j).mono hsel le_rfl
      have htj : Measurable[completedSigma M] (fun ω ↦ t (N j ω)) :=
        (measurable_of_countable t).comp hNj
      by_cases hj : j ∈ S
      · simp only [b, ite_eq_left hj]
        exact ((hB S j).mono hout le_rfl).mul htj
      · simpa only [b, ite_eq_right hj, mul_one] using (hB S j).mono hout le_rfl
    refine (@count_chain_eLpNorm_prod_le _ _ (completedSigma M) (completedLaw M)
      inferInstance Finset.univ b (fun j _ ↦ hb j) (32 * p) hq).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    change (∏ j, eLpNorm (b j) (ENNReal.ofReal m) (completedLaw M)) ≤ _
    let δ : ℝ≥0∞ := ENNReal.ofReal (Cfr * (3 : ℝ) ^ (-s₀ * (h : ℝ)))
    have hnorm (j : ι) : eLpNorm (b j) (ENNReal.ofReal m) (completedLaw M) ≤
        (if j ∈ S then δ else 1 / 4) * t L[j.val].2 := by
      have hm : 1 ≤ m := by
        have hn : (1 : ℝ) ≤ L.length := by exact_mod_cast (show 1 ≤ L.length by have := j.isLt; omega)
        exact (by linarith only [hp] : (1 : ℝ) ≤ 32 * p).trans
          (le_mul_of_one_le_left hq.le hn)
      have hNₘ : Measurable[completedSigma M] (N j) := (hN j).mono hsel le_rfl
      have hGₘ : Measurable[completedSigma M] (G j) := (hG j).mono hout le_rfl
      have huₘ : Measurable[completedSigma M] (u j) := (hu j).mono hout le_rfl
      have hGN : Measurable[completedSigma M] (fun ω ↦ G j ω * t (N j ω)) :=
        hGₘ.mul ((measurable_of_countable t).comp hNₘ)
      by_cases hj : j ∈ S
      · simp only [b, B, ite_eq_left hj, mul_assoc]
        have hnormG := (hmoment j m hm hm').2
        rw [← eLpNorm_completedLaw M (NullMeasurable.aemeasurable (μ := M.P.toMeasure) hGN)] at hnormG
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := dil)
          (f := fun ω ↦ dil * (G j ω * t (N j ω))) _ (hGN.const_mul dil).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; exact le_rfl)).trans
            ((mul_le_mul' le_rfl hnormG).trans_eq ?_)
        dsimp only [δ, dil, t, radiusProfile]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      · simp only [b, B, ite_eq_right hj, mul_one]
        rw [eLpNorm_completedLaw M (NullMeasurable.aemeasurable (μ := M.P.toMeasure) huₘ)]
        refine ((hmoment j m hm hm').1).trans_eq ?_
        dsimp only [t, radiusProfile]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
    refine (Finset.prod_le_prod fun j _ ↦ hnorm j).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl (s := S)
      (f := fun j ↦ if j ∈ S then δ else (1 / 4 : ℝ≥0∞))]
    have hS : (∏ j ∈ S, if j ∈ S then δ else (1 / 4 : ℝ≥0∞)) = δ ^ S.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj ↦ ite_eq_left hj
    have hSc : (∏ j ∈ Sᶜ, if j ∈ S then δ else (1 / 4 : ℝ≥0∞)) =
        (1 / 4 : ℝ≥0∞) ^ (L.length - S.card) := by
      have hcard : Sᶜ.card = L.length - S.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_compl.1 hj)
    rw [hS, hSc, mul_comm (δ ^ S.card)]

/-- `exists_errorBranches_child_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem exists_errorBranches_child_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (D : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → cT ≤ 1 → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (L : List (RootAtom × ℕ)), L.length ≤ D →
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let t := radiusProfile Ct p γ rs
      let parent := rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs
      let child := rootError M.nu M.gamma (sigmaBar M) v w.scale s₀ rs
      let ι := Fin L.length
      ∃ (F : Finset ι → (ℤ → ShellField d) → ℝ≥0∞)
        (J : Finset ι → (ℤ → ShellField d) → PureIndex RootAtom),
        (∀ S, Measurable[outsideSigma M v ⊓ localSigma M w cw] (F S)) ∧
        (∀ S j, MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] {ω | J S ω = j}) ∧
        (∀ S ω, (J S ω).rate = 0 ∧ (J S ω).factors.length = S.card) ∧
        (∀ ω, (∏ j : ι, parent L[j.val] ω) ≤
          ∑ S : Finset ι, F S ω * (J S ω).eval (fun _ ↦ 1) child ω) ∧
        ∀ S : Finset ι, eLpNorm (fun ω ↦ F S ω * (J S ω).profile 0 t)
            (ENNReal.ofReal (32 * p)) (completedLaw M) ≤
          (1 / 4 : ℝ≥0∞) ^ (L.length - S.card) *
            ENNReal.ofReal (Cfr * (3 : ℝ) ^ (-s₀ * (h : ℝ))) ^ S.card *
            (∏ j : ι, t L[j.val].2) := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_errorBranches_child_of_rarePower d hd (β := 1 / 4) hcstar hκ
    (by norm_num) hs₀ D
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦
    have ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ hc hγ₀.2 hr
    H hγ hp hpow⟩

/-- The order-two specialization. -/
theorem exists_errorBranches_child (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (D : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → cT ≤ 1 → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (L : List (RootAtom × ℕ)), L.length ≤ D →
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let t := radiusProfile Ct p γ rs
      let parent := rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs
      let child := rootError M.nu M.gamma (sigmaBar M) v w.scale s₀ rs
      let ι := Fin L.length
      ∃ (F : Finset ι → (ℤ → ShellField d) → ℝ≥0∞)
        (J : Finset ι → (ℤ → ShellField d) → PureIndex RootAtom),
        (∀ S, Measurable[outsideSigma M v ⊓ localSigma M w cw] (F S)) ∧
        (∀ S j, MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] {ω | J S ω = j}) ∧
        (∀ S ω, (J S ω).rate = 0 ∧ (J S ω).factors.length = S.card) ∧
        (∀ ω, (∏ j : ι, parent L[j.val] ω) ≤
          ∑ S : Finset ι, F S ω * (J S ω).eval (fun _ ↦ 1) child ω) ∧
        ∀ S : Finset ι, eLpNorm (fun ω ↦ F S ω * (J S ω).profile 0 t)
            (ENNReal.ofReal (32 * p)) (completedLaw M) ≤
          (1 / 4 : ℝ≥0∞) ^ (L.length - S.card) *
            ENNReal.ofReal (Cfr * (3 : ℝ) ^ (-s₀ * (h : ℝ))) ^ S.card *
            (∏ j : ι, t L[j.val].2) := by
  obtain ⟨Cfr, γ₀, hCfr, hg, H⟩ := exists_errorBranches_child_of_one_le d hd hcstar hκ hs₀ D
  exact ⟨Cfr, γ₀, hCfr, hg, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
