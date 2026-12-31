module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Disorder.Cstar
public import Mathlib.Probability.Independence.Basic
public import AnomalousScaling.Root.Defs.Shell
public import Mathlib.Order.Interval.Finset.Defs
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Root.Moments.Maximum
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import AnomalousScaling.Prelim.Pullback.Independence
import Mathlib.Tactic.Linarith

/-! # The maximum over upper shells and their copies

The variable `Z` of AZ 13:267 and its moment estimate. The three indices represent the
original shell and the two independent copies.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {Ω : Type*}

/-- AZ's `Z` on the parent cube, with `0` for the maximum of the empty upper band. -/
@[expose] noncomputable def oneShellMaximum (γ : ℝ) (L' m : ℤ)
    (J : Fin 3 × ℤ → Ω → ShellField d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : Fin 3 × Finset.Ioc L' m, Root.shellSize γ i.2 (foNbhd i.2 (cube 0 m)) (J (i.1, i.2) ω)

theorem shellSize_le_oneShellMaximum (γ : ℝ) {L' m k : ℤ}
    (J : Fin 3 × ℤ → Ω → ShellField d) (i : Fin 3) (hk : k ∈ Finset.Ioc L' m) (ω : Ω) :
    Root.shellSize γ k (foNbhd k (cube 0 m)) (J (i, k) ω) ≤ oneShellMaximum γ L' m J ω :=
  le_iSup_of_le (i, ⟨k, hk⟩) le_rfl

theorem measurable_oneShellMaximum [MeasurableSpace Ω] (γ : ℝ) (L' m : ℤ) {J : Fin 3 × ℤ → Ω → ShellField d}
    (hJ : ∀ i, Measurable (J i)) : Measurable (oneShellMaximum γ L' m J) :=
  Measurable.iSup fun i ↦ (Root.measurable_shellSize _ _ _).comp (hJ (i.1, i.2))

private theorem foNbhd_subset_cube_add_two (x : Vec d) {m k : ℤ} (hk : k ≤ m) :
    foNbhd k (cube x m) ⊆ cube x (m + 2) := by
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [mem_cube_iff_norm_sub_lt] at hu ⊢
  have hv' : ‖v‖ ≤ (3 : ℝ) ^ (k + 1) := by
    refine (pi_norm_le_iff_of_nonneg (zpow_nonneg zero_le_three _)).2 fun i ↦ ?_
    have hi := hv i (Set.mem_univ _)
    rw [Real.norm_eq_abs]
    exact (abs_lt.2 hi).le
  have hk' : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (m + 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [show u + v - x = (u - x) + v by abel]
  refine (norm_add_le _ _).trans_lt ?_
  simp only [zpow_add₀ (three_ne_zero : (3 : ℝ) ≠ 0), zpow_one] at hv' hk' ⊢
  norm_num
  linarith only [hu, hv', hk', zpow_pos (three_pos : (0 : ℝ) < 3) m]

private theorem shell_cover_log_le (d n : ℕ) :
    Real.log (1 + (3 ^ (d * n) : ℕ)) ≤ Real.log 2 + (d : ℝ) * n * Real.log 3 := by
  have hN : (1 : ℝ) ≤ 3 ^ (d * n) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.log (2 * (3 : ℝ) ^ (d * n)) :=
      Real.log_le_log (by positivity) (by push_cast; linarith only [hN])
    _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_mul]

/-- The order-16 shell-size bound on (U^{[k]}) in AZ 13:304, before multiplying by
the comparator factor of `(e.fo.input)`. -/
theorem eLpNorm_foNbhd_shellSize_sixteen_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (t k : ℤ),
      eLpNorm (fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k (foNbhd k (cube x t)) (ω k))
        16 M.P.toMeasure ≤ ENNReal.ofReal (C * √(1 + ((t - k).toNat : ℝ))) := by
  obtain ⟨C₀, hC₀, HM⟩ := Root.eLpNorm_shellSize_le
  let D := Real.log 2 + 2 * (d : ℝ) * Real.log 3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨C₀ * (4 + √D), by positivity, fun M x t k ↦ ?_⟩
  let l := max t k + 2
  obtain ⟨z, hz⟩ := Root.exists_countA_cube_cover x l k
  have hsub : cube x t ⊆ cube x (max t k) := by
    refine foCube_subset_cube ?_
    rw [sub_self, norm_zero, zero_add]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)) two_pos.le
  have hcover : foNbhd k (cube x t) ⊆ ⋃ j, closure (cube (z j) k) :=
    (Set.add_subset_add_right hsub).trans ((foNbhd_subset_cube_add_two _ (le_max_right t k)).trans hz)
  have hn : (l - k).toNat = (t - k).toNat + 2 := by dsimp only [l]; omega
  have hlog : Real.log (1 + (3 ^ (d * (l - k).toNat) : ℕ)) ≤
      D * (1 + ((t - k).toNat : ℝ)) := by
    refine (shell_cover_log_le d (l - k).toNat).trans ?_
    rw [hn, Nat.cast_add, Nat.cast_ofNat]
    dsimp only [D]
    have h₁ := mul_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
      (show (0 : ℝ) ≤ (t - k).toNat by positivity)
    have h₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)))
      (show (0 : ℝ) ≤ (t - k).toNat by positivity)
    nlinarith only [h₁, h₂]
  have h := HM d M k _ _ z hcover 16 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h
  rw [mul_assoc C₀]
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans hC₀)))
  have hs := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul hD] at hs
  have h1 : 1 ≤ √(1 + ((t - k).toNat : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (t - k).toNat) :
        (1 : ℝ) ≤ 1 + ((t - k).toNat : ℝ))
  rw [show √(16 : ℝ) = 4 by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num, add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) h1) hs

/-- The maximum over the upper band and both copies has the (C(\sqrt q+\sqrt h)) bound.
Only the marginal laws enter this estimate. -/
theorem eLpNorm_oneShellMaximum_le (d Nstar : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {L' m : ℤ} {h : ℕ}, 1 ≤ h → m - L' ≤ (Nstar : ℤ) * h →
      ∀ (J : Fin 3 × ℤ → Ω → ShellField d), (∀ i, Measurable (J i)) →
      (∀ i, μ.map (J i) = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω i.2)) →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (oneShellMaximum M.gamma L' m J) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (C * (√q + √(h : ℝ))) := by
  obtain ⟨C₀, hC₀, HM⟩ := Root.eLpNorm_shellSize_le
  let D := Real.log 2 + (d : ℝ) * (Nstar + 2) * Real.log 3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨3 * C₀ * (1 + √(3 * (Nstar : ℝ)) + √D), by positivity,
    fun M Ω _ μ _ L' m h hh hgap J hJ hlaw q hq ↦ ?_⟩
  let I := Fin 3 × Finset.Ioc L' m
  let X (i : I) (ω : Ω) :=
    Root.shellSize M.gamma i.2 (foNbhd i.2 (cube 0 m)) (J (i.1, i.2) ω)
  let r := q + 3 * (Nstar : ℝ) * h
  have hr : 0 < r := by dsimp only [r]; positivity
  have hqr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hc : Fintype.card I ≤ 3 * Nstar * h := by
    change Fintype.card (Fin 3 × Finset.Ioc L' m) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Int.card_Ioc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Int.toNat_le.2 (by exact_mod_cast hgap))
  have hlog : Real.logb 3 (Fintype.card I) ≤ r := by
    by_cases hI : Fintype.card I = 0
    · simpa only [hI, Nat.cast_zero, Real.logb_zero] using hr.le
    have hc' : (Fintype.card I : ℝ) ≤ (3 : ℝ) ^ (3 * Nstar * h : ℕ) := by
      exact_mod_cast hc.trans (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    apply (Real.logb_le_iff_le_rpow (by norm_num)
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hI))).2
    rw [← Real.rpow_natCast] at hc'
    refine hc'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    dsimp only [r]
    linarith only [hq]
  let K := C₀ * (√r + √(D * h))
  have hX (i : I) : Measurable (X i) :=
    (Root.measurable_shellSize _ _ _).comp (hJ (i.1, i.2))
  have hXm (i : I) : eLpNorm (X i) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal K := by
    let k : ℤ := i.2
    let S := foNbhd k (cube (0 : Vec d) m)
    have hk := Finset.mem_Ioc.1 i.2.2
    obtain ⟨z, hz⟩ := Root.exists_countA_cube_cover (0 : Vec d) (m + 2) k
    let n := (m + 2 - k).toNat
    have hn : n ≤ (Nstar + 2) * h := by
      have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
      have h₂ : (2 : ℤ) ≤ 2 * h := by omega
      apply Int.toNat_le.2
      push_cast
      nlinarith only [hk.1, hgap, h₂]
    have hnR : (n : ℝ) ≤ (Nstar + 2 : ℝ) * h := by exact_mod_cast hn
    have hlogS : Real.log (1 + (3 ^ (d * n) : ℕ)) ≤ D * h := by
      have ht := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        (show (1 : ℝ) ≤ h by exact_mod_cast hh)
      refine (shell_cover_log_le d n).trans ?_
      dsimp only [D]
      have hscale := mul_le_mul_of_nonneg_left hnR
        (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))
      linarith only [hscale, ht]
    have hmap : eLpNorm (X i) (ENNReal.ofReal r) μ =
        eLpNorm (fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k S (ω k))
          (ENNReal.ofReal r) M.P.toMeasure := by
      let F := Root.shellSize M.gamma k S
      have hF := Root.measurable_shellSize M.gamma k S
      change eLpNorm (F ∘ J (i.1, k)) _ μ = eLpNorm (F ∘ fun ω ↦ ω k) _ M.P.toMeasure
      rw [← eLpNorm_map_measure hF.aestronglyMeasurable (hJ (i.1, k)).aemeasurable,
        ← eLpNorm_map_measure hF.aestronglyMeasurable (measurable_pi_apply k).aemeasurable, hlaw]
    rw [hmap]
    refine (HM d M k S _ z ((foNbhd_subset_cube_add_two _ hk.2).trans hz) r (hq.trans hqr)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.sqrt_le_sqrt hlogS) _) (zero_le_one.trans hC₀))
  have hpow (i : I) : ∫⁻ ω, X i ω ^ r ∂μ ≤ ENNReal.ofReal K ^ r := by
    have hi := hXm i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top
      (hX i).aestronglyMeasurable, ENNReal.toReal_ofReal hr.le] at hi
    simp only [enorm_eq_self] at hi
    simpa only [one_div, ENNReal.rpow_inv_rpow hr.ne'] using ENNReal.rpow_le_rpow hi hr.le
  refine (Root.rootMoment_iSup_le (ι := I) hq hqr hlog hX hpow).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : √r ≤ √q + √(3 * (Nstar : ℝ)) * √(h : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 3 * (Nstar : ℝ))]
    apply (Real.sqrt_le_left (by positivity)).2
    dsimp only [r]
    rw [add_sq, Real.sq_sqrt (zero_le_one.trans hq),
      Real.sq_sqrt (by positivity : 0 ≤ 3 * (Nstar : ℝ) * h)]
    linarith only [mul_nonneg (Real.sqrt_nonneg q)
      (Real.sqrt_nonneg (3 * (Nstar : ℝ) * h))]
  have hK : 3 * K ≤ 3 * C₀ * (√q + √(3 * (Nstar : ℝ)) * √(h : ℝ) + √D * √(h : ℝ)) := by
    dsimp only [K]
    rw [Real.sqrt_mul hD, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hs _) (by positivity : 0 ≤ 3 * C₀)
  refine hK.trans ?_
  rw [mul_assoc (3 * C₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 3 * C₀)
  nlinarith only [mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg (3 * (Nstar : ℝ))),
    mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg D), Real.sqrt_nonneg (h : ℝ)]

/-- The normalized size of each upper shell, original or copied, is bounded by
`C √γ Z` as in AZ 13:267. -/
theorem exists_shellSize_zero_le_oneShellMaximum (d : ℕ) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (Nstar : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ γ₀ → ∀ h : ℕ,
        (h : ℤ) = blockLength κ M.gamma → ∀ L' m : ℤ, m - L' ≤ (Nstar : ℤ) * h →
          ∀ {Ω : Type*} (J : Fin 3 × ℤ → Ω → ShellField d) (i : Fin 3) (k : ℤ),
            k ∈ Finset.Ioc L' m → ∀ ω : Ω,
              ENNReal.ofReal (sigmaBar M L')⁻¹ *
                Root.shellSize 0 k (foNbhd k (cube 0 m)) (J (i, k) ω) ≤
                ENNReal.ofReal (C * √M.gamma) * oneShellMaximum M.gamma L' m J ω := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := fo_input d hc hκ hκ1 Nstar
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro M hM hγ h hh L' m hm Ω J i k hk ω
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.1 hk
  have hk' : |k - L'| ≤ (Nstar : ℤ) * h := by
    rw [abs_of_nonneg (by omega : 0 ≤ k - L')]
    omega
  exact ((H M hM hγ h hh L' k hk').2.2.2 _ _).trans
    (mul_le_mul_right (shellSize_le_oneShellMaximum M.gamma J i hk ω) _)


end AnomalousScaling.FirstOrder
