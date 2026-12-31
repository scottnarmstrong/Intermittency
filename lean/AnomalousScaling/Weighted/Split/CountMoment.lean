module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Root.CountBC.Holder
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Weighted.TransferA.Lemma
import Mathlib.Algebra.BigOperators.Fin
import AnomalousScaling.Prelim.Count.Count
import AnomalousScaling.Prelim.Count.PathLaw
import AnomalousScaling.Root.CountA.Regions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! # The moment of the window count exponential

The exponential moment in AZ, sections/08-weighted.tex:474, follows from the count
estimate in a slightly larger cube in the coordinates of the window.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The window count exponential at rate `a` has norm at most two when `a C_X q γ`
is sufficiently small. -/
theorem exists_eLpNorm_windowCountExp_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt : ℝ}
    (hcstar : 0 < cstar) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1) :
    ∃ γ₀ η : ℝ, 0 < γ₀ ∧ 0 < η ∧
      ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (h : ℕ) (T : Finset ℤ) (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ {CX : ℝ}, 0 ≤ CX → ∀ (a : ℕ) {q : ℝ}, 1 ≤ q → a * CX * q * γ ≤ η →
        eLpNorm (fun ω ↦ rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a)
          (ENNReal.ofReal q) (completedLaw M) ≤ 2 := by
  obtain ⟨C, γc, hC, hγc, hcount⟩ := pre_count d hd cstar ε₀ hcstar hε₀
  obtain ⟨K, hcover⟩ := exists_countA_parent_cover d
  let B : ℝ := C * (3 : ℝ) ^ ((d : ℤ) * K)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hB : 0 < B := mul_pos hCpos (zpow_pos three_pos _)
  refine ⟨min γc (δcnt / C), min C⁻¹ B⁻¹,
    lt_min hγc (div_pos hδ.1 hCpos), lt_min (inv_pos.mpr hCpos) (inv_pos.mpr hB), ?_⟩
  intro γ M hM hrot hγ₀ h T w cw hw CX hCX a q hq hη
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let Z := matVecMul (w.rot : Mat d) ⁻¹' w.nbhd (rhoC d)
  let X := windowCount M.nu (sigmaBar M) δcnt ε₀ h T w cw
  have hZ : Z ⊆ cube w.centre (w.scale + K) :=
    (Set.preimage_mono (w.nbhd_mono (le_add_of_nonneg_right zero_le_one))).trans (hcover w).2
  have hδ' : δcnt ∈ Set.Icc (C * γ) 1 :=
    ⟨by linarith only [(le_div_iff₀ hCpos).1 (hγ₀.trans (min_le_right ..))], hδ.2⟩
  have hthreshold (i : ℤ) (_ : i ≤ w.scale) : ε₀ ≤ countThreshold ε₀ h T w.scale i := by
    unfold countThreshold
    exact le_mul_of_one_le_right hε₀.1.le
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
  let t : ℝ := a * CX * q
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ (C * γ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (mul_pos hCpos hγ)).2
    have H := (le_div_iff₀ hCpos).1 ((hη.trans (min_le_left ..)).trans_eq (one_div C).symm)
    simpa only [t, mul_assoc, mul_comm, mul_left_comm] using H
  obtain ⟨_, hfinite, hmom⟩ := (hcount γ M hM hrot (hγ₀.trans (min_le_left ..))
    T w.rot w.rot.2).2 w.scale (w.scale + K) cw (by omega) hw w.centre Z hZ δcnt hδ'
      _ hthreshold
  obtain ⟨hint, hmoment⟩ := hmom t ⟨ht, ht'⟩
  have hnum : B * t * γ ≤ 1 := by
    have H := (le_div_iff₀ hB).1 ((hη.trans (min_le_right ..)).trans_eq (one_div B).symm)
    simpa only [t, mul_assoc, mul_comm, mul_left_comm] using H
  have hInt : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * (X ω).toReal)) ∂M.P.toMeasure) ≤ 2 := by
    change Integrable (fun ω ↦ Real.exp (t * (X ω).toReal)) M.P.toMeasure at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    calc
      _ ≤ ENNReal.ofReal (1 + B * t * γ) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [X, Z, windowCount, B, add_sub_cancel_left] using hmoment
      _ ≤ 2 := by
        rw [← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hnum])
  have hXm : Measurable X :=
    measurable_badScaleCount M.nu_pos _ (fun l ↦ (Annealed.sigmaBar M l).2)
      T w.rot.2 w.scale cw Z δcnt _
  let f : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp ((a : ℝ) * CX * (X ω).toReal))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((ENNReal.measurable_toReal.comp hXm).const_mul _).exp
  have he : (fun ω ↦ rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a)
      =ᵐ[M.P.toMeasure] f := by
    filter_upwards [hfinite] with ω hω
    change X ω ≠ ⊤ at hω
    change countExponential CX (X ω) ^ a = f ω
    simp only [countExponential, ite_eq_right hω, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
      ← Real.exp_nat_mul, f]
    congr 2
    ring
  have hg : AEMeasurable (fun ω ↦ rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw ω ^ a)
      M.P.toMeasure := hf.aemeasurable.congr he.symm
  rw [eLpNorm_completedLaw M hg, eLpNorm_congr_ae he,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hqpos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hqpos.le]
  have hpow (ω : ℤ → ShellField d) :
      ‖f ω‖ₑ ^ q = ENNReal.ofReal (Real.exp (t * (X ω).toReal)) := by
    rw [enorm_eq_self]
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hqpos.le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2
    dsimp [t]
    ring
  simp only [hpow, one_div]
  exact (ENNReal.rpow_le_rpow hInt (inv_nonneg.mpr hqpos.le)).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((inv_le_one₀ hqpos).2 hq)).trans_eq (ENNReal.rpow_one _))

/-- The Hölder estimate for a pure factor, using its list of canonical errors. -/
private theorem pureFactor_holder {Ω Atom : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (i : PureIndex Atom) (CX : ℝ) (t : ℕ → ℝ≥0∞)
    (cnt : Ω → ℝ≥0∞) (E : Atom × ℕ → Ω → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    (hcnt : Measurable fun ω ↦ cnt ω ^ i.rate) (hE : ∀ j, Measurable (E j))
    (hcntNorm : eLpNorm (fun ω ↦ cnt ω ^ i.rate)
      (ENNReal.ofReal ((i.factors.length + 1 : ℝ) * q)) μ ≤
      4 ^ min i.rate 1 * ENNReal.ofReal (Real.exp CX) ^ i.rate)
    (hENorm : ∀ j ∈ i.factors, eLpNorm (E j)
      (ENNReal.ofReal ((i.factors.length + 1 : ℝ) * q)) μ ≤ t j.2) :
    eLpNorm (i.eval cnt E) (ENNReal.ofReal q) μ ≤ i.profile CX t := by
  let F : Fin (i.factors.length + 1) → Ω → ℝ≥0∞ :=
    Fin.cons (fun ω ↦ cnt ω ^ i.rate) (fun j ↦ E i.factors[j.val])
  have hF (j : Fin (i.factors.length + 1)) : Measurable (F j) := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa only [F, Fin.cons_zero] using hcnt
    · simpa only [F, Fin.cons_succ] using hE i.factors[k.val]
  have hprod (ω : Ω) : (∏ j, F j ω) = i.eval cnt E ω := by
    rw [Fin.prod_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ, PureIndex.eval]
    rw [Fin.prod_univ_fun_getElem i.factors (fun j ↦ E j ω)]
  rw [← funext hprod]
  refine (count_chain_eLpNorm_prod_le Finset.univ (fun j _ ↦ hF j) hq).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Fin.prod_univ_succ]
  simp only [F, Fin.cons_zero, Fin.cons_succ, PureIndex.profile]
  rw [← Fin.prod_univ_fun_getElem i.factors (fun j ↦ t j.2)]
  exact mul_le_mul' hcntNorm (Finset.prod_le_prod fun j _ ↦ hENorm _ (List.getElem_mem _))

/-- The pure-factor moment bound with separate count and error moment budgets. -/
theorem exists_eLpNorm_pureFactor_le_profile_of_budgets (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar s₀ : ℝ}
    (hcstar : 0 < cstar) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D : ℕ) :
    ∃ Cfr Cmom η γ₀ : ℝ, 1 ≤ Cfr ∧ 1 ≤ Cmom ∧ 0 < η ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ) (T : Finset ℤ) (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D →
        let q := ((i.factors.length : ℝ) + 1) * (4 * p)
        (i.rate : ℝ) * CX * q * γ ≤ η → (3 * q) * (Cmom * γ) ≤ 1 →
        let rs := rStar cT cstar γ h
        eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs))
          (ENNReal.ofReal (4 * p)) (completedLaw M) ≤ i.profile CX (radiusProfile Ct p γ rs) := by
  obtain ⟨Cfr, Cmom, γa, hCfr, hCmom, hγa, herror⟩ :=
    eLpNorm_canonicalError_le_tProfile_of_budgets d hd cstar hcstar s₀ hs₀.1 (16 * ((D : ℝ) + 3))
  obtain ⟨γb, η, hγb, hη, hcount⟩ := exists_eLpNorm_windowCountExp_le d hd hcstar hε₀ hδ
  refine ⟨Cfr, Cmom, η, min γa γb, hCfr, hCmom, hη,
    ⟨lt_min hγa.1 hγb, (min_le_left _ _).trans hγa.2⟩, ?_⟩
  intro γ p hγp hp₁ M hM hrot cT Ct hcT hCt h T w cw hw i hi q hcap hmom
  have hγ : 0 < γ := hγp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hq : 1 ≤ q := by
    dsimp [q]
    nlinarith only [hp₁, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.factors.length) hp₀.le]
  have hqD : q ≤ ((D : ℝ) + 1) * (4 * p) := by
    dsimp [q]
    gcongr
  have hq' : q ≤ 8 * (16 * ((D : ℝ) + 3)) * p := by
    have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hp₀.le
    linarith only [hqD, H, hp₁]
  have hpγ : p * γ ≤ 1 := by
    refine le_trans ?_ hmom
    have hpq : p ≤ 3 * q := by
      dsimp only [q]
      nlinarith only [hp₁, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.factors.length) hp₀.le]
    simpa only [one_mul] using mul_le_mul hpq
      (mul_le_mul_of_nonneg_right hCmom hγ.le) (by positivity) (by positivity)
  let cnt := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw
  let rs := rStar cT cstar γ h
  let E := rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hE_local (j : RootAtom × ℕ) := measurable_canonicalError M M.nu_pos M.gamma w
    (hσ w.scale) hw j.1.1 (if j.1.2 then s₀ else 1 / 32) (2 ^ j.2 * rs)
  have hL : localSigma M w cw ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hE (j : RootAtom × ℕ) : Measurable[completedSigma M] (E j) := (hE_local j).mono hL le_rfl
  have hcnt : Measurable[completedSigma M] fun ω ↦ cnt ω ^ i.rate := by
    have heq : (PureIndex.mk i.rate []).eval cnt E = (fun ω ↦ cnt ω ^ i.rate) :=
      funext fun ω ↦ mul_one _
    rw [← heq]
    exact (measurable_pureFactor M M.nu_pos M.gamma hσ CX δcnt ε₀ h T w hw s₀ rs
      ⟨i.rate, []⟩).mono hL le_rfl
  refine @pureFactor_holder _ _ (completedSigma M) (completedLaw M) inferInstance
    i CX _ cnt E (4 * p) (by positivity) hcnt hE ?_ ?_
  · change eLpNorm (fun ω ↦ cnt ω ^ i.rate) (ENNReal.ofReal q) (completedLaw M) ≤ _
    by_cases hz : i.rate = 0
    · simp [hz, eLpNorm_const (μ := completedLaw M) (1 : ℝ≥0∞)
        (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne' (NeZero.ne (completedLaw M))]
    · refine (hcount M hM hrot (hγp.2.trans (min_le_right ..))
        h T w hw hCX i.rate hq hcap).trans ?_
      have hB : 1 ≤ ENNReal.ofReal (Real.exp CX) ^ i.rate :=
        one_le_pow₀ (ENNReal.one_le_ofReal.2 (Real.one_le_exp hCX))
      have hi' : min i.rate 1 = 1 := by omega
      rw [hi', pow_one]
      exact (by norm_num : (2 : ℝ≥0∞) ≤ 4).trans (le_mul_of_one_le_right' hB)
  · intro j _
    change eLpNorm (E j) (ENNReal.ofReal q) (completedLaw M) ≤ _
    rw [eLpNorm_completedLaw M (NullMeasurable.aemeasurable (μ := M.P.toMeasure) (hE j))]
    have hs (b : Bool) : s₀ ≤ (if b then s₀ else 1 / 32) ∧
        (if b then s₀ else 1 / 32) ≤ 1 / 32 := by cases b <;> simpa using hs₀.2
    have hr : 0 ≤ 2 ^ j.2 * rs := by dsimp [rs, rStar]; positivity
    refine (herror γ p hγ (hγp.2.trans (min_le_left ..)) hp₁ hpγ M hM hrot Ct hCt w cw hw j.1.1 _ _ q
      (hs j.1.2).1 (hs j.1.2).2 hr hq hq' hmom).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hCt₀ : 0 ≤ Ct := (zero_le_one.trans hCfr).trans hCt
    exact mul_le_of_le_one_left (by unfold tProfile; positivity) (by norm_num)

/-- The pure-factor moment bound in the original pressure range. -/
theorem exists_eLpNorm_pureFactor_le_profile_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ) (T : Finset ℤ) (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let rs := rStar cT cstar γ h
        eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs))
          (ENNReal.ofReal (4 * p)) (completedLaw M) ≤ i.profile CX (radiusProfile Ct p γ rs) := by
  obtain ⟨Cfr, Cmom, η, γa, hCfr, hCmom, hη, hγa, H⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_budgets d hd hcstar hs₀ hε₀ hδ hCX D
  let K : ℝ := ((aStar : ℝ) + 1) * (CX + 1) * ((D : ℝ) + 1) * 4
  let L : ℝ := 12 * ((D : ℝ) + 1) * Cmom
  have hK : 0 < K := by positivity
  have hL : 0 < L := by positivity
  let u := min (η / K) L⁻¹
  have hu : 0 < u := lt_min (div_pos hη hK) (inv_pos.mpr hL)
  refine ⟨Cfr, min γa (u ^ 2), hCfr, ⟨lt_min hγa.1 (by positivity),
    (min_le_left _ _).trans hγa.2⟩, ?_⟩
  intro c γ p hc hrange M hM hrot cT Ct hcT hCt h T w cw hw i hi ha
  have hγ : 0 < γ := hrange.1
  have hp₁ : 1 ≤ p := hrange.2.2.1
  have hp := transferRange_of_one_le (by linarith only [hκ]) hc
    ((min_le_left _ _).trans_lt (hγa.2.trans_lt (by norm_num))) hrange
  have hsqrtu := (Real.sqrt_le_left hu.le).2 (hrange.2.1.trans (min_le_right ..))
  have hsqrt : Real.sqrt γ ≤ η / K := hsqrtu.trans (min_le_left _ _)
  let q := ((i.factors.length : ℝ) + 1) * (4 * p)
  have hqD : q ≤ ((D : ℝ) + 1) * (4 * p) := by
    dsimp only [q]
    gcongr
  have hcap : (i.rate : ℝ) * CX * q * γ ≤ η := by
    calc
      _ ≤ ((aStar : ℝ) + 1) * (CX + 1) * (((D : ℝ) + 1) * (4 * p)) * γ := by
        gcongr
        · exact (Nat.cast_le.2 ha).trans (le_add_of_nonneg_right zero_le_one)
        · exact le_add_of_nonneg_right zero_le_one
      _ = K * ((p * Real.sqrt γ) * Real.sqrt γ) := by
        rw [mul_assoc p, ← sq, Real.sq_sqrt hγ.le]
        dsimp [K]
        ring
      _ ≤ K * (1 * (η / K)) := by gcongr
      _ = η := by rw [one_mul, mul_div_cancel₀ _ hK.ne']
  refine H ⟨hγ, hrange.2.1.trans (min_le_left _ _)⟩ hp₁ M hM hrot hcT hCt h T w hw i hi hcap ?_
  have hLγ := (mul_le_mul_of_nonneg_left (hsqrtu.trans (min_le_right _ _)) hL.le).trans_eq
    (mul_inv_cancel₀ hL.ne')
  calc
    _ ≤ (3 * (((D : ℝ) + 1) * (4 * p))) * (Cmom * γ) := by gcongr
    _ = L * (p * γ) := by dsimp only [L]; ring
    _ ≤ 1 := transfer_mul_gamma_le_of_sqrt hγ.le (zero_le_one.trans hp₁) hp hLγ

/-- The order-two specialization of the pure-factor moment bound. -/
theorem exists_eLpNorm_pureFactor_le_profile (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ) (T : Finset ℤ) (w : Window d) {cw : ℤ}, w.scale ≤ cw →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let rs := rStar cT cstar γ h
        eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma (sigmaBar M) w cw s₀ rs))
          (ENNReal.ofReal (4 * p)) (completedLaw M) ≤ i.profile CX (radiusProfile Ct p γ rs) := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_one_le d hd hcstar hκ hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
