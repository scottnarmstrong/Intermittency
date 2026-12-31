module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Root.Algebra.Calculus
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.Weighted.TransferB.BadLemma
public import AnomalousScaling.Weighted.Split.CountBranches
import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.Common.Range.Arithmetic

/-! # The three threshold multipliers at a child

AZ sections/08-weighted.tex:464–466. Before applying the threshold lemma, the
lower-band error divided by `h` has an expansion with two terms, and each
of the other two errors has one term.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The common cap exponent of the rare multipliers in AZ 08:464. -/
@[expose] noncomputable def splitRareExponent (d : ℕ) (CX : ℝ) (aStar : ℕ) : ℝ :=
  (2 + (d : ℝ)) * Real.log 3 + 2 * aStar * CX

open Classical in
/-- The multiplier `exp (E₈ h) 1{Y > t}`. -/
@[expose] noncomputable def splitRareMultiplier {Ω : Type*}
    (E₈ : ℝ) (h : ℕ) (Y : Ω → ℝ≥0∞) (t : ℝ) : Ω → ℝ≥0∞ :=
  {ω | ENNReal.ofReal t < Y ω}.indicator fun _ ↦ ENNReal.ofReal (Real.exp (E₈ * h))

private noncomputable def affineErrorExpansion {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {out : MeasurableSpace Ω}
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y u G : Ω → ℝ≥0∞}
    (j : Atom) (hu : Measurable[out] u) (hG : Measurable[out] G)
    (hY : ∀ ω, Y ω ≤ u ω + G ω * error (j, 0) ω) :
    Expansion (m := m) Bool μ out countExp error Y where
  coeff b := if b then G else u
  measurable_coeff b := by cases b <;> assumption
  index b := ⟨0, if b then [(j, 0)] else []⟩
  dominates := ae_of_all _ fun ω ↦ by
    simpa [tsum_fintype, Fintype.sum_bool, PureIndex.eval, add_comm] using hY ω

private theorem affineErrorExpansion_admissible {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {out : MeasurableSpace Ω}
    {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y u G : Ω → ℝ≥0∞}
    (j : Atom) (hu : Measurable[out] u) (hG : Measurable[out] G)
    (hY : ∀ ω, Y ω ≤ u ω + G ω * err (j, 0) ω) (b : Bool) :
    ((affineErrorExpansion (μ := μ) (countExp := cnt) j hu hG hY).index b).Admissible 1 0 := by
  cases b <;> simp [affineErrorExpansion, PureIndex.Admissible]

private theorem affineErrorExpansion_norm {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {out : MeasurableSpace Ω}
    {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y u G : Ω → ℝ≥0∞}
    (j : Atom) (hu : Measurable[out] u) (hG : Measurable[out] G)
    (hY : ∀ ω, Y ω ≤ u ω + G ω * err (j, 0) ω)
    (CX : ℝ) (t : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    (affineErrorExpansion (μ := μ) (countExp := cnt) j hu hG hY).norm CX t q =
      eLpNorm u q μ + t 0 * eLpNorm G q μ := by
  simp [Expansion.norm, affineErrorExpansion, tsum_fintype, PureIndex.profile,
    add_comm]

/-- Every capped rare multiplier has a finite rate-zero expansion of degree at most `N`.
The argument of the threshold is either a divided lower-band error, the top error, or
the enlarged canonical error. Here `none` selects the canonical error. -/
theorem exists_splitRare_expansion_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar β : ℝ} (hβ : β ∈ Set.Ioc 0 (1 / 4)) (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hNβ : Estar * κ / Real.log 3 + 20 < β * N)
    (hNcap : Estar / Real.log 3 + 2 < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cb cε ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < cε → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, 0 < cT → cT ≤ 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let μ := completedLaw M
      let out := outsideSigma M v ⊓ localSigma M w cw
      let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale
      let err := rootError M.nu M.gamma σ v w.scale s₀ rs
      ∀ k : Option ℤ, (∀ i ∈ k, i ∈ Finset.Icc v.scale w.scale) →
        let Y := k.elim (err ((.plus, false), 0)) fun i ω ↦
          ENNReal.ofReal (badError M.nu σ h v i ω / (if i = w.scale then 1 else h))
        let t := k.elim (cε * ε₀) fun i ↦ cb / (h : ℝ) ^ (if i = w.scale then 1 else (2 : ℕ))
        ∃ E : Expansion (m := completedSigma M) (Unit × Expansion.PowerIndex Bool (N - 1))
            μ out cnt err (splitRareMultiplier (splitRareExponent d CX aStar) h Y t),
          (∀ b, (E.index b).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (16 * p)) ≤ ENNReal.ofReal (γ ^ 10) := by
  let Q : ℝ := 16 * ((D : ℝ) + 3)
  obtain ⟨Cfr, Cmom, γa, hCfr, hCmom, hγa, hbad⟩ :=
    exists_badError_child_split_of_budgets d hd cstar hcstar κ hκ Q
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct cb cε ε₀ hCt hcb hcε hε₀
  let C := max 3 (Cfr + Cfr * (16 * Ct) + 16 * Ct)
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left ..)
  have hCt₀ : 0 ≤ Ct := (zero_le_one.trans hCfr).trans hCt
  have hCfr₀ : 0 ≤ Cfr := zero_le_one.trans hCfr
  have hE : 0 ≤ splitRareExponent d CX aStar := by unfold splitRareExponent; positivity
  have hN₀ : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N by
      linarith only [hNcap, div_nonneg (hE.trans hcap) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))])
  let K := 96 * (N : ℝ) * Cmom
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hN₀))
    (zero_lt_one.trans_le hCmom)
  obtain ⟨γt, hγt, hprofile⟩ := tProfile_rStar_le hκ hcstar
  obtain ⟨γr, hγr, _, hrare⟩ := exists_threshold_rare_of_rarePower hκ hNs hNβ hNcap hC
  obtain ⟨γs, hγs, _, hlarge⟩ := Range.exists_block_length_threshold hκ
    (max 1 (max cb⁻¹ (cε * ε₀)⁻¹)) hβ.1 1 (lt_min zero_lt_one (inv_pos.mpr hK))
  refine ⟨min (min γa γt) (min γr γs),
    ⟨lt_min (lt_min hγa.1 hγt) (lt_min hγr hγs),
      (min_le_left ..).trans ((min_le_left ..).trans hγa.2)⟩, ?_⟩
  intro γ p hγp hp hpow M hM hrot cT hcT hcT' h hh w cw hw z hz δcnt T v rs σ μ out cnt err k hk Y t
  have hγ : 0 < γ := hγp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hγa' := hγp.2.trans ((min_le_left ..).trans (min_le_left ..))
  have hright : γ ≤ min γr γs := hγp.2.trans (min_le_right ..)
  obtain ⟨hhlarge, hsmall⟩ := hlarge γ hγ (hright.trans (min_le_right ..)) h hh
  have hh₁ : 1 ≤ (h : ℝ) := (le_max_left ..).trans hhlarge
  have hh₀ : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  rw [Real.rpow_one] at hsmall
  have hsmall' := (mul_le_mul_of_nonneg_right hpow hh₀.le).trans hsmall
  have hsqrt := (le_mul_of_one_le_right (Real.sqrt_nonneg (p * γ)) hh₁).trans hsmall'
  have hpg : p * γ ≤ K⁻¹ := by
    rw [← Real.sq_sqrt (mul_nonneg hp₀.le hγ.le), pow_two]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hsqrt.trans (min_le_left ..))).trans
      (hsqrt.trans (min_le_right ..))
  let m := 2 * (N : ℝ) * (16 * p)
  have hm : 1 ≤ m := by
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀
    exact (by linarith only [hp] : (1 : ℝ) ≤ 16 * p).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hN₁]))
  have hmQ : m ≤ 8 * Q * p := by
    have hND' : (N : ℝ) ≤ D := by exact_mod_cast hND
    have HD := mul_le_mul_of_nonneg_right hND' hp₀.le
    have HD' := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hp₀.le
    dsimp only [m, Q]
    nlinarith only [HD, HD', hp]
  let ρ := radiusProfile Ct p γ rs
  have hρ : ρ 0 ≤ ENNReal.ofReal (16 * Ct * Real.sqrt (p * γ)) := by
    simp only [ρ, radiusProfile, pow_zero, one_mul]
    have hCt' := (zero_lt_one.trans_le hCfr).trans_le hCt
    have H := hprofile γ hγ (hγp.2.trans ((min_le_left ..).trans (min_le_right ..)))
      h hh cT hcT.le hcT' Ct
    apply ENNReal.ofReal_le_ofReal
    by_cases hp₂ : 2 ≤ p
    · exact (H p hCt₀ hp₂).trans
        (by gcongr; norm_num)
    have h2 := H 2 hCt₀ le_rfl
    have hsqrt : Real.sqrt (2 * γ) ≤ 2 * Real.sqrt (p * γ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hp hγ.le, hγ]
    calc
      _ ≤ 4 * tProfile Ct 2 γ rs := tProfile_le_four_mul hCt' hγ hp (le_of_not_ge hp₂) le_rfl h2
      _ ≤ 4 * (2 * Ct * (2 * Real.sqrt (p * γ))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))) (by norm_num)
      _ = _ := by ring
  have hμ : μ Set.univ = 1 := @measure_univ _ (completedSigma M) μ inferInstance
  have hout : out ≤ completedSigma M := inf_le_left.trans (outsideSigma_le_completedSigma M v)
  have hcbh : cb⁻¹ ≤ (h : ℝ) := (le_max_left ..).trans ((le_max_right ..).trans hhlarge)
  have hεh : (cε * ε₀)⁻¹ ≤ (h : ℝ) := (le_max_right ..).trans ((le_max_right ..).trans hhlarge)
  have hCb : (h : ℝ) ^ (-C) ≤ (h : ℝ)⁻¹ ^ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le hh₁ (neg_le_neg (le_max_left ..))).trans_eq ?_
    rw [Real.rpow_neg hh₀.le, Real.rpow_ofNat, inv_pow]
  have hcbInv : (h : ℝ)⁻¹ ≤ cb := (inv_le_comm₀ hh₀ hcb).2 hcbh
  have hInvSq : (h : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hh₀.le) ((inv_le_one₀ hh₀).2 hh₁)
  have hInvCube : (h : ℝ)⁻¹ ^ 3 ≤ (h : ℝ)⁻¹ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (inv_nonneg.2 hh₀.le) hInvSq
  have htbound : (h : ℝ) ^ (-C) ≤ t := by
    cases k with
    | none =>
      exact hCb.trans (hInvCube.trans ((inv_le_comm₀ hh₀ (mul_pos hcε hε₀)).2 hεh))
    | some i =>
      change _ ≤ cb / (h : ℝ) ^ (if i = w.scale then 1 else (2 : ℕ))
      refine hCb.trans ?_
      split
      · have hh₂ : (h : ℝ)⁻¹ ^ 2 ≤ (h : ℝ)⁻¹ := by
          rw [sq]
          exact mul_le_of_le_one_left (inv_nonneg.2 hh₀.le) ((inv_le_one₀ hh₀).2 hh₁)
        rw [pow_one, div_eq_mul_inv, pow_succ ((h : ℝ)⁻¹) 2]
        exact mul_le_mul_of_nonneg_right (hh₂.trans hcbInv) (inv_nonneg.2 hh₀.le)
      · rw [div_eq_mul_inv, ← inv_pow, pow_succ ((h : ℝ)⁻¹) 2, mul_comm cb]
        exact mul_le_mul_of_nonneg_left hcbInv (by positivity)
  have ht := (Real.rpow_pos_of_pos hh₀ (-C)).trans_le htbound
  have hY : ∃ EY : Expansion (m := completedSigma M) Bool μ out cnt err Y,
      (∀ b, (EY.index b).Admissible 1 0) ∧
      EY.norm CX ρ (ENNReal.ofReal m) ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) := by
    have hσeq : sigmaBar M = (fun l ↦ (Annealed.sigmaBar M l : ℝ)) := rfl
    obtain ⟨htop, hbelow⟩ := hbad γ p hγ hγa' hp M hM hrot h hh w cw hw z hz
    have hsingle (j : RootAtom) (hle : ∀ ω, Y ω ≤ err (j, 0) ω) :
        ∃ EY : Expansion (m := completedSigma M) Bool μ out cnt err Y,
          (∀ b, (EY.index b).Admissible 1 0) ∧
          EY.norm CX ρ (ENNReal.ofReal m) ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) := by
      have hY' : ∀ ω, Y ω ≤ 0 + 1 * err (j, 0) ω := by simpa only [zero_add, one_mul] using hle
      refine ⟨affineErrorExpansion j measurable_const measurable_const hY',
        affineErrorExpansion_admissible j measurable_const measurable_const hY', ?_⟩
      rw [affineErrorExpansion_norm, show (fun _ : ℤ → ShellField d ↦ (0 : ℝ≥0∞)) = 0 from rfl,
        eLpNorm_zero, zero_add,
        eLpNorm_const _ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hm)).ne' (NeZero.ne μ)]
      simp only [enorm_eq_self, hμ, ENNReal.one_rpow, mul_one]
      refine hρ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
      exact (le_add_of_nonneg_left (show 0 ≤ Cfr + Cfr * (16 * Ct) by positivity)).trans
        (le_max_right ..)
    cases k with
    | none => exact hsingle (.plus, false) fun _ ↦ le_rfl
    | some i =>
      have hi := Finset.mem_Icc.1 (hk i (by simp))
      by_cases hil : i = w.scale
      · subst i
        refine hsingle (.cor, false) fun ω ↦ ?_
        simpa only [Y, Option.elim_some, ite_true, Nat.cast_one, div_one, err, σ, hσeq, v, rootError, Bool.false_eq_true,
          ite_false, pow_zero, one_mul] using htop rs ω
      obtain ⟨u, G, hu, hG, hpt, hnorm⟩ := hbelow i hi.1 (lt_of_le_of_ne hi.2 hil)
      let H : ℝ≥0∞ := ENNReal.ofReal ((h : ℝ)⁻¹)
      have hH : H ≤ 1 := ENNReal.ofReal_le_one.2 ((inv_le_one₀ hh₀).2 hh₁)
      have hY' (ω) : Y ω ≤ H * u ω + (H * G ω) * err ((.pl, false), 0) ω := by
        have hle := mul_le_mul' (show H ≤ H from le_rfl) (hpt rs ω)
        simp only [Y, Option.elim_some, ite_eq_right hil]
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hh₀.le)]
        exact hle.trans_eq (by simp only [err, σ, hσeq, v, rootError, Bool.false_eq_true, ite_false, pow_zero, one_mul,
          mul_add, mul_assoc])
      refine ⟨affineErrorExpansion (.pl, false) (hu.const_mul H) (hG.const_mul H) hY',
        affineErrorExpansion_admissible _ _ _ hY', ?_⟩
      rw [affineErrorExpansion_norm]
      have hnormScale (Z : (ℤ → ShellField d) → ℝ≥0∞) (hZ : Measurable[out] Z) :
          eLpNorm (fun ω ↦ H * Z ω) (ENNReal.ofReal m) μ ≤ H * eLpNorm Z (ENNReal.ofReal m) μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ ((hZ.mono hout le_rfl).const_mul H).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; exact le_rfl)
      have hnormZ (Z : (ℤ → ShellField d) → ℝ≥0∞) (hZ : Measurable[out] Z) := by
        let : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
        exact eLpNorm_completedLaw M
          (NullMeasurable.aemeasurable (μ := M.P.toMeasure) (hZ.mono hout le_rfl)) (ENNReal.ofReal m)
      have hmom : (3 * m) * (Cmom * γ) ≤ 1 := by
        calc
          _ = K * (p * γ) := by dsimp only [m, K]; ring
          _ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hpg hK.le
          _ = 1 := mul_inv_cancel₀ hK.ne'
      have hnorm := hnorm m hm hmQ hmom (hsmall'.trans (min_le_left ..))
      have hnu := (hnormScale u hu).trans (mul_le_mul' le_rfl ((hnormZ u hu).le.trans hnorm.1))
      have hnG := (hnormScale G hG).trans (mul_le_mul' le_rfl ((hnormZ G hG).le.trans hnorm.2))
      refine (add_le_add hnu (mul_le_mul' hρ (hnG.trans (mul_le_mul' hH le_rfl)))).trans ?_
      rw [one_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hh₀.le), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (h : ℝ)⁻¹ * (Cfr * h * Real.sqrt (p * γ)) = Cfr * Real.sqrt (p * γ) by
        rw [mul_comm Cfr, mul_assoc, ← mul_assoc (h : ℝ)⁻¹, inv_mul_cancel₀ hh₀.ne', one_mul],
        mul_right_comm (16 * Ct), ← add_mul]
      exact mul_le_mul_of_nonneg_right
        ((by linarith only [hCt₀] : Cfr + 16 * Ct * Cfr ≤ Cfr + Cfr * (16 * Ct) + 16 * Ct).trans
          (le_max_right ..)) (Real.sqrt_nonneg _)
  obtain ⟨EY, hEY, hnY⟩ := hY
  let Eone : Expansion (m := completedSigma M) Unit μ out cnt err (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  let q := ENNReal.ofReal (16 * p)
  obtain ⟨hdom, F, hF, hnF⟩ := hrare γ p hγ (hright.trans (min_le_left ..)) hp hpow h hh hout EY Eone hEY
    (dΦ := 0) (aΦ := 0) (fun _ ↦ by simp [Eone, Expansion.ofOutside, PureIndex.Admissible])
    (splitRareExponent d CX aStar) t hE hcap ht (fun _ ↦ le_rfl)
  let R := splitRareMultiplier (splitRareExponent d CX aStar) h Y t
  have hdom' : ∀ᵐ ω ∂μ, R ω ≤ ∑' b, F.coeff b ω * (F.index b).eval cnt err ω := by
    filter_upwards [F.dominates] with ω hω
    have H := (hdom Set.univ ω).trans hω
    simpa only [R, splitRareMultiplier, Set.inter_univ, mul_one] using H
  refine ⟨⟨F.coeff, F.measurable_coeff, F.index, hdom'⟩,
    fun b ↦ by simpa only [mul_one, add_zero] using hF b, ?_⟩
  change F.norm CX ρ q ≤ _
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 (by linarith only [hp])
  refine hnF CX ρ q hq ENNReal.ofReal_ne_top ?_ (Or.inl ⟨?_, htbound⟩)
  · rw [show Eone = Expansion.ofOutside (Y := fun _ ↦ 1) measurable_const from rfl,
      Expansion.norm_ofOutside, eLpNorm_const _
        (mul_ne_zero (by norm_num) (zero_lt_one.trans_le hq).ne') (NeZero.ne μ), enorm_eq_self]
    simpa only [hμ, ENNReal.one_rpow, mul_one] using ENNReal.one_le_ofReal.2 hC
  · have H : 2 * (N : ℝ≥0∞) * q = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_mul (by positivity)).symm
    rw [H]
    exact hnY

/-- The rare expansion in the original pressure range. -/
theorem exists_splitRare_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar : ℝ} (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cb cε ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < cε → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, 0 < cT → cT ≤ 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let μ := completedLaw M
      let out := outsideSigma M v ⊓ localSigma M w cw
      let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale
      let err := rootError M.nu M.gamma σ v w.scale s₀ rs
      ∀ k : Option ℤ, (∀ i ∈ k, i ∈ Finset.Icc v.scale w.scale) →
        let Y := k.elim (err ((.plus, false), 0)) fun i ω ↦
          ENNReal.ofReal (badError M.nu σ h v i ω / (if i = w.scale then 1 else h))
        let t := k.elim (cε * ε₀) fun i ↦ cb / (h : ℝ) ^ (if i = w.scale then 1 else (2 : ℕ))
        ∃ E : Expansion (m := completedSigma M) (Unit × Expansion.PowerIndex Bool (N - 1))
            μ out cnt err (splitRareMultiplier (splitRareExponent d CX aStar) h Y t),
          (∀ b, (E.index b).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (16 * p)) ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨Cfr, hCfr, H⟩ := exists_splitRare_expansion_of_rarePower d hd hcstar hκ
    (β := 1 / 4) (by norm_num [Set.mem_Ioc]) hCX aStar D N hND hcap hNs
    (by simpa only [one_div_mul_eq_div] using (le_max_left _ _).trans_lt hN4)
    ((le_max_right _ _).trans_lt hN4)
  refine ⟨Cfr, hCfr, fun hCt hcb hcε hε₀ ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hCt hcb hcε hε₀
  refine ⟨γ₀, hg, ?_⟩
  intro c γ p hc hr M hM hrot cT hcT hcT' h hh
  exact H ⟨hr.1, hr.2.1⟩ hr.2.2.1
    (sqrt_mul_le_quarter_power_of_range hκ hr.1 (hr.2.1.trans hg.2)
      (zero_le_one.trans hr.2.2.1) hc hr.2.2.2 hh) M hM hrot hcT hcT' h hh

/-- The order-two specialization. -/
theorem exists_splitRare_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ)
    {CX Estar : ℝ} (hCX : 0 ≤ CX) (aStar D N : ℕ) (hND : N ≤ D)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cb cε ε₀ : ℝ}, Cfr ≤ Ct → 0 < cb → 0 < cε → 0 < ε₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT : ℝ}, 0 < cT → cT ≤ 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ z ∈ cellIndex d 0 h, ∀ (δcnt : ℝ) (T : Finset ℤ),
      let v := childWindow h w z
      let rs := rStar cT cstar γ h
      let σ := sigmaBar M
      let μ := completedLaw M
      let out := outsideSigma M v ⊓ localSigma M w cw
      let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale
      let err := rootError M.nu M.gamma σ v w.scale s₀ rs
      ∀ k : Option ℤ, (∀ i ∈ k, i ∈ Finset.Icc v.scale w.scale) →
        let Y := k.elim (err ((.plus, false), 0)) fun i ω ↦
          ENNReal.ofReal (badError M.nu σ h v i ω / (if i = w.scale then 1 else h))
        let t := k.elim (cε * ε₀) fun i ↦ cb / (h : ℝ) ^ (if i = w.scale then 1 else (2 : ℕ))
        ∃ E : Expansion (m := completedSigma M) (Unit × Expansion.PowerIndex Bool (N - 1))
            μ out cnt err (splitRareMultiplier (splitRareExponent d CX aStar) h Y t),
          (∀ b, (E.index b).Admissible N 0) ∧
          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal (16 * p)) ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨Cfr, hCfr, H⟩ :=
    exists_splitRare_expansion_of_one_le d hd hcstar hκ hCX aStar D N hND hcap hNs hN4
  refine ⟨Cfr, hCfr, fun hCt hcb hcε hε₀ ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hCt hcb hcε hε₀
  exact ⟨γ₀, hg, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

open Classical in
/-- The exceptional count term is dominated by the rare multiplier for the enlarged
canonical error. -/
theorem splitCountExceptional_le_rare {d : ℕ} [NeZero d] (ν γ : ℝ)
    (σ : ℤ → ℝ) (v : Window d) (cw : ℤ) (rs t CX : ℝ) (aStar h a : ℕ)
    (ω : ℤ → ShellField d) :
    splitCountExceptional ν γ σ v cw rs t CX aStar h a ω ≤
      splitRareMultiplier (splitRareExponent d CX aStar) h
        (canonicalError ν γ σ v cw .plus (1 / 32) rs) t ω := by
  unfold splitCountExceptional splitRareMultiplier
  split
  · exact zero_le
  · apply Set.indicator_le_indicator
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    unfold splitRareExponent
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)

open Classical in
/-- On the bad event the joint exceptional weight is bounded by the sum of the
`h+1` capped multipliers for the errors between the child and parent scales. -/
theorem splitBadWeight_le_rare_sum {d : ℕ} [NeZero d] (hd : 2 ≤ d) (ν γ : ℝ)
    (σ : ℤ → ℝ) (v : Window d) (rs t CX cb θ : ℝ) (h aStar a : ℕ)
    (hh : 1 ≤ h) (hCX : 0 ≤ CX) (hcb : 0 < cb) (ω : ℤ → ShellField d) :
    (1 + splitCountExceptional ν γ σ v (v.scale + h) rs t CX aStar h a ω) *
        childWeight ν γ σ cb θ h v 2 ω ≤
      ∑ i ∈ Finset.Icc v.scale (v.scale + h),
        splitRareMultiplier (splitRareExponent d CX aStar) h
          (fun ω' ↦ ENNReal.ofReal (badError ν σ h v i ω' /
            (if i = v.scale + h then 1 else h)))
          (cb / (h : ℝ) ^ (if i = v.scale + h then 1 else (2 : ℕ))) ω := by
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let A : ℝ := Real.exp (2 * aStar * CX * h)
  let H := splitCountExceptional ν γ σ v (v.scale + h) rs t CX aStar h a ω
  have hH : H ≤ ENNReal.ofReal A := by
    dsimp only [H, splitCountExceptional]
    split
    · exact zero_le
    · exact Set.indicator_le_self _ _ ω
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hcap : (1 + H) * ENNReal.ofReal (badConstant d h) ≤
      ENNReal.ofReal (Real.exp (splitRareExponent d CX aStar * h)) := by
    refine (mul_le_mul' (add_le_add_right hH _) le_rfl).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (zero_le_one.trans hA),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2 * A) * badConstant d h :=
        mul_le_mul_of_nonneg_right (by linarith only [hA]) (badConstant_pos _ _).le
      _ = 4 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h) * A := by unfold badConstant; ring
      _ ≤ (3 : ℝ) ^ ((2 + (d : ℝ)) * h) * A := by
        have hdh : (2 : ℝ) ≤ (1 + (d : ℝ) / 2) * h := by
          have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
          exact (by linarith only [hd'] : (2 : ℝ) ≤ 1 + (d : ℝ) / 2).trans
            (le_mul_of_one_le_right (by positivity) hh')
        rw [show (2 + (d : ℝ)) * h = (1 + (d : ℝ) / 2) * h + (1 + (d : ℝ) / 2) * h by ring,
          Real.rpow_add three_pos]
        gcongr
        exact (by norm_num : (4 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdh)
      _ = _ := by
        dsimp only [A, splitRareExponent]
        rw [Real.rpow_def_of_pos three_pos, ← Real.exp_add]
        congr 1
        ring
  change (1 + H) * (badEvent ν σ cb h v).indicator (fun _ ↦ ENNReal.ofReal (badConstant d h)) ω ≤ _
  by_cases hb : ω ∈ badEvent ν σ cb h v
  · obtain ⟨i, hi, hbi⟩ := hb
    rw [Set.indicator_of_mem (show ω ∈ badEvent ν σ cb h v from ⟨i, hi, hbi⟩)]
    refine hcap.trans ((le_of_eq ?_).trans (Finset.single_le_sum (f := fun i ↦
      splitRareMultiplier (splitRareExponent d CX aStar) h
        (fun ω' ↦ ENNReal.ofReal (badError ν σ h v i ω' / (if i = v.scale + h then 1 else h)))
        (cb / (h : ℝ) ^ (if i = v.scale + h then 1 else (2 : ℕ))) ω) (fun _ _ ↦ zero_le) hi))
    have ht₀ : 0 ≤ cb / (h : ℝ) ^ (if i = v.scale + h then 1 else (2 : ℕ)) := by positivity
    have hi' : cb / (h : ℝ) ^ (if i = v.scale + h then 1 else (2 : ℕ)) <
        badError ν σ h v i ω / (if i = v.scale + h then 1 else h) := by
      by_cases he : i = v.scale + h
      · simpa only [ite_eq_left he, Nat.cast_one, pow_one, div_one] using hbi
      · rw [ite_eq_right he, ite_eq_right he, pow_succ, pow_one, ← div_div]
        exact div_lt_div_of_pos_right hbi hh₀
    unfold splitRareMultiplier
    rw [Set.indicator_of_mem]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht₀ |>.2 hi'
  · rw [Set.indicator_of_notMem hb, mul_zero]
    exact zero_le

end AnomalousScaling.Weighted
