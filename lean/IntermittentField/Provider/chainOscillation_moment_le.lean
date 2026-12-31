module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Step.Tau.Basic
import IntermittentField.Dissipation.Chain.Top
import IntermittentField.Dissipation.Moments.Osc.Directional
import IntermittentField.Dissipation.Moments.Osc.Products
import IntermittentField.Dissipation.Moments.Osc.Weights
import IntermittentField.Frozen.card_badScales_tail
import IntermittentField.Frozen.chainOscillation_le
import IntermittentField.Frozen.height_eq_log_profile_div
import IntermittentField.Frozen.log_structureFn_sub_height_le

/-! Proof of `IntermittentField.chainOscillation_moment_le`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

private theorem osc_height_antitone {ν γ cstar : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) :
    height ν γ cstar m k ≤ height ν γ cstar m n := by
  have hp (x : ℝ) : 0 < profile ν γ cstar x := by unfold profile; positivity
  have hmono : Monotone (profile ν γ cstar) := by
    intro x y hxy
    unfold profile
    gcongr
    norm_num
  rw [height_eq_log_profile_div ν hγ hcstar (by omega : k ≤ m - 2),
    height_eq_log_profile_div ν hγ hcstar (by omega : n ≤ m - 2)]
  apply Real.log_le_log (div_pos (hp _) (hp _))
  exact div_le_div_of_nonneg_left (hp _).le (hp _) (hmono (by exact_mod_cast (show n + 2 ≤ k + 2 by omega)))

private theorem osc_cellAvg_const {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] [Nonempty I]
    (x : ℝ) : (cellAvg I fun _ ↦ x) = x := by
  have hc : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ x hc

private theorem osc_lower_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] [Nonempty I]
    {U : I → Ω → ℝ} {q r C : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hC : 0 ≤ C)
    (hU : ∀ y ω, 0 ≤ U y ω)
    (h : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ r) ∂μ) ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ q) ∂μ) ≤ ENNReal.ofReal (1 + C) := by
  have hsum (ω : Ω) : (cellAvg I fun y ↦ U y ω ^ q) ≤ 1 + cellAvg I (fun y ↦ U y ω ^ r) := by
    rw [← osc_cellAvg_const I 1]
    simp only [cellAvg, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
    by_cases h1 : U y ω ≤ 1
    · exact (Real.rpow_le_one (hU y ω) h1 hq).trans (le_add_of_nonneg_right (Real.rpow_nonneg (hU y ω) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hqr).trans (le_add_of_nonneg_left zero_le_one)
  have hnon (ω : Ω) : 0 ≤ cellAvg I (fun y ↦ U y ω ^ r) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hU y ω) _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + cellAvg I (fun y ↦ U y ω ^ r)) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hsum ω)
    _ ≤ _ := by
      simp only [ENNReal.ofReal_add zero_le_one (hnon _), ENNReal.ofReal_one]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]
      exact add_le_add_right h _

/-- Proposition 4.6, second bound of `e.dissipation.fixed`: moments of the oscillation
`M_{n+3}`. -/
theorem chainOscillation_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∀ q : ℝ, 1 ≤ q → ∃ γq : ℝ, 0 < γq ∧ ∀ T : ℝ, ∃ CqT : ℝ,
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γq → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
    ∀ n m : ℤ, n + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ T →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m e n y (n + 3) ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal CqT := by
  classical
  obtain ⟨kb, Kb, ε, hkb, hKb, hε, hε1, hchain⟩ := IntermittentField.chainOscillation_le d hd
  obtain ⟨γσ, hγσ, hchain⟩ := hchain cstar hcstar κ hκ
  obtain ⟨Cε, γε, hCε, hγε, hcount⟩ := card_badScales_tail d hd cstar hcstar ε hε hε1
  obtain ⟨c, γhat, C, Hstar, hc, _, hγhat, hγhat256, hC, hHstar, hcross⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  refine ⟨Hstar, hHstar, ?_⟩
  intro q hq
  let r := 4 * q
  let p := 8 * q
  let Hb : ℕ := kb + 2
  let α : ℝ := Real.log 2 / Hb
  let β : ℝ := 4 * Real.log (4 * Kb)
  let δ : ℝ := α / β
  let a := p * β
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hp : 2 ≤ p := by dsimp [p]; linarith
  have hpr : 2 * r = p := by dsimp [r, p]; ring
  have hHb : 0 < (Hb : ℝ) := by dsimp [Hb]; positivity
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) hHb
  have hβ : 0 < β := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hδ : 0 < δ := div_pos hα hβ
  have hδeq : β * δ = α := by dsimp only [δ]; rw [mul_comm, div_mul_cancel₀ _ hβ.ne']
  have ha : 0 < a := mul_pos (by linarith) hβ
  have hpdiv : 0 < c / p := div_pos hc (by linarith)
  obtain ⟨γh, hγh, _, hblock⟩ := Range.exists_block_length_threshold hκ.1 0
    (a := 1) one_pos 1 (sq_pos_of_pos hpdiv)
  let γq := min γh (min γhat (min γσ (min γε (min (δ / Cε) (1 / (2 * a * Cε))))))
  have hCεpos : 0 < Cε := by linarith
  refine ⟨γq, ?_, ?_⟩
  · dsimp [γq]
    exact lt_min hγh (lt_min hγhat (lt_min hγσ (lt_min hγε (lt_min
      (div_pos hδ hCεpos) (by positivity)))))
  intro T
  let D := Real.exp (α * ((Hb : ℝ) + 1))
  let L := (1 - Real.exp (-α))⁻¹
  let Top := Real.sqrt d * (3 : ℝ) ^ Hb * Kb
  let Shallow := (3 / 2 : ℝ) * Real.sqrt d * (3 : ℝ) ^ Hb
  let B := (d : ℝ) ^ (p / 2) * Real.exp (C * p + 3 / 2 * growthExponent d p * T)
  let G := max B (Top ^ p)
  let K := D ^ r * (3 + G)
  have hG : 0 ≤ G := (by dsimp [B]; positivity : 0 ≤ B).trans (le_max_left _ _)
  have hTop : 0 ≤ Top := by dsimp [Top]; positivity
  have hShallow : 0 ≤ Shallow := by dsimp [Shallow]; positivity
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα.le)))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (by linarith)
  refine ⟨max (Shallow ^ q) (1 + L ^ r * K), ?_⟩
  intro R hR γ hγ hγq hh M hM hRot e he n m hm hρ hT
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  let := neZero_of_model M
  let U (y : I) (ω : ℤ → ShellField d) := chainOscillation M m e n y (n + 3) ω
  have hU₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ U y ω := by
    unfold U chainOscillation cubeOscillation normalizedL2On
    positivity
  change (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ U y ω ^ q) ∂M.P.toMeasure) ≤ _
  by_cases hdeep : n + kb + 6 ≤ m
  swap
  · refine (le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hsh (y : I) (ω : ℤ → ShellField d) : U y ω ≤ Shallow := by
      refine (chainPath_top_le M e he n m y y.2 ω (n + 3) (by omega)).trans ?_
      dsimp only [Shallow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by dsimp [Hb]; omega)
    calc
      _ ≤ ∫⁻ _ : ℤ → ShellField d, ENNReal.ofReal (Shallow ^ q) ∂M.P.toMeasure := by
        apply lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← osc_cellAvg_const I (Shallow ^ q)]
        simp only [cellAvg, finsum_eq_sum_of_fintype]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦
          Real.rpow_le_rpow (hU₀ y ω) (hsh y ω) (by linarith)) (Nat.cast_nonneg _)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hγh' : γ ≤ γh := hγq.trans (min_le_left _ _)
  have hγhat' : γ ≤ γhat := hγq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγσ' : γ ≤ γσ := hγq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγε' : γ ≤ γε := hγq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hγsmall : γ ≤ min (δ / Cε) (1 / (2 * a * Cε)) := hγq.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsmall : Cε * γ ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hCεpos).mp (hγsmall.trans (min_le_left _ _))
  have hdecay : 2 * a ≤ (Cε * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < Cε * γ)]
    have := (le_div_iff₀ (by positivity : 0 < 2 * a * Cε)).mp (hγsmall.trans (min_le_right _ _))
    linarith only [show 2 * a * (Cε * γ) = γ * (2 * a * Cε) by ring, this]
  have hblockpos : 0 < (blockLength κ γ : ℝ) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + R by linarith) (by linarith : 0 ≤ Hstar)
    linarith
  have hhcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (by exact_mod_cast hblockpos.le)
  have hγblock : γ * (blockLength κ γ : ℝ) ≤ (c / p) ^ 2 := by
    have hcast : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by exact_mod_cast hhcast
    have heq : ((blockLength κ γ).toNat : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ := hhcast.trans rfl
    have h := (hblock γ hγ hγh' (blockLength κ γ).toNat heq).2
    simpa only [Real.rpow_one, hcast] using h
  have horder : p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hb : 0 < γ * (blockLength κ γ : ℝ) := mul_pos hγ hblockpos
    have hs : Real.sqrt (γ * (blockLength κ γ : ℝ)) ≤ c / p :=
      Real.sqrt_le_iff.mpr ⟨hpdiv.le, hγblock⟩
    rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
      (by simpa only [mul_comm p] using (le_div_iff₀ (show 0 < p by linarith)).mp hs)
  let j := n + 3
  let J := m - kb - 3
  let s := Finset.Icc j (J + 1)
  have hjJ : j ≤ J := by dsimp [j, J]; omega
  let t (i : ℤ) := min i J
  let v (i : ℤ) : ℝ := (t i : ℝ) - (j : ℝ) + Hb + 1
  let w (i : ℤ) := Real.exp (-α * ((i - j : ℤ) : ℝ))
  let N (i : ℤ) (y : I) (ω : ℤ → ShellField d) :=
    ((Finset.Icc j (t i + Hb)).filter fun l ↦ ε < cubeError M m (latticePt n y) l (1 / 32) ω).card
  let A (i : ℤ) (y : I) (ω : ℤ → ShellField d) :=
    Real.exp (β * max 0 ((N i y ω : ℝ) - δ * v i))
  let g (i : ℤ) (y : I) (ω : ℤ → ShellField d) :=
    Book.Ch02.vecNorm (cubeAverage M.nu_pos m 0 ω
      (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) e)
  let F (i : ℤ) (y : I) (ω : ℤ → ShellField d) := if i ≤ J then g i y ω else Top
  have ht (i : ℤ) (hi : i ∈ s) : j ≤ t i ∧ t i + Hb ≤ m := by
    have hi' := (Finset.mem_Icc.mp hi).1
    have htJ := min_le_right i J
    dsimp only [t, J, Hb] at *
    omega
  have hv (i : ℤ) (hi : i ∈ s) : 0 ≤ v i := by
    have hhj : (j : ℝ) ≤ t i := by exact_mod_cast (ht i hi).1
    dsimp only [v]
    linarith
  have hN (i : ℤ) (hi : i ∈ s) (y : I) :
      Measurable fun ω ↦ (N i y ω : ℝ) :=
    osc_measurable_badCount M (latticePt n y) m j (t i + Hb) (ht i hi).2 ε
  have hA (i : ℤ) (hi : i ∈ s) (y : I) : Measurable (A i y) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.max ((hN i hi y).sub_const _)))
  have hA₀ (i : ℤ) (y : I) (ω : ℤ → ShellField d) : 0 ≤ A i y ω := (Real.exp_pos _).le
  have hA₂ (i : ℤ) (hi : i ∈ s) :
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ A i y ω ^ (2 * r)) ∂M.P.toMeasure) ≤
        ENNReal.ofReal 3 := by
    refine osc_lintegral_cellAvg_le M.P.toMeasure I
      (fun y ↦ (Real.continuous_rpow_const (by linarith)).measurable.comp (hA i hi y))
      (fun y ω ↦ Real.rpow_nonneg (hA₀ i y ω) _) fun y ↦ ?_
    have heq (ω : ℤ → ShellField d) :
        A i y ω ^ (2 * r) = Real.exp (a * max 0 ((N i y ω : ℝ) - δ * v i)) := by
      dsimp only [A]
      rw [← Real.exp_mul, hpr]
      congr 1
      dsimp [a]
      ring
    change (∫⁻ ω, ENNReal.ofReal (A i y ω ^ (2 * r)) ∂M.P.toMeasure) ≤ ENNReal.ofReal 3
    simp_rw [heq]
    rw [ENNReal.ofReal_ofNat]
    refine osc_excess_exp_le (hN i hi y) ha.le (by positivity) hdecay ?_ (mul_nonneg hδ.le (hv i hi))
    intro z hz
    have hcrit : Cε * γ * (((t i + (Hb : ℕ) : ℤ) : ℝ) - j + 1) ≤ z := by
      push_cast
      change Cε * γ * ((t i : ℝ) + (Hb : ℝ) - j + 1) ≤ z
      rw [show (t i : ℝ) + (Hb : ℝ) - j + 1 = v i by dsimp [v]; ring]
      exact (mul_le_mul_of_nonneg_right hsmall (hv i hi)).trans hz
    have hji : j ≤ t i + Hb := (ht i hi).1.trans (by omega)
    simpa only [div_eq_mul_inv, N] using hcount γ hγ hγε' M hM hRot m
      (latticePt n y) j (t i + Hb) hji (ht i hi).2 z hcrit
  have hF (i : ℤ) (hi : i ∈ s) (y : I) : Measurable (F i y) := by
    by_cases hiJ : i ≤ J
    · have hji := (Finset.mem_Icc.mp hi).1
      have hk : i - 3 + 2 = i - 1 := by omega
      simp only [F, ite_eq_left hiJ, g, ← hk]
      exact osc_measurable_ancestor_norm M e (by dsimp [j] at hji; omega : n ≤ i - 3)
        (by dsimp [J] at hiJ; omega) y
    · simpa only [F, ite_eq_right hiJ] using (measurable_const (a := Top) :
        Measurable (fun _ : ℤ → ShellField d ↦ Top))
  have hF₀ (i : ℤ) (y : I) (ω : ℤ → ShellField d) : 0 ≤ F i y ω := by
    unfold F
    split
    · exact Book.Ch02.vecNorm_nonneg _
    · exact hTop
  have hF₂ (i : ℤ) (hi : i ∈ s) :
      (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ F i y ω ^ (2 * r)) ∂M.P.toMeasure) ≤ ENNReal.ofReal G := by
    rw [hpr]
    by_cases hiJ : i ≤ J
    · have hji := (Finset.mem_Icc.mp hi).1
      have hnk : n ≤ i - 3 := by dsimp [j] at hji; omega
      have hkm : i - 3 + 2 ≤ m := by dsimp [J] at hiJ; omega
      have hρ' : molecularRatio M.nu γ cstar (i - 3 + 2) ≤ R :=
        (Tau.varrho_antitone hcstar.1 hγ (fun _ ↦ rfl) (by omega : n + 2 ≤ i - 3 + 2)).trans hρ
      have hheight : height M.nu γ cstar m (i - 3) ≤ T :=
        (osc_height_antitone hγ hcstar.1 hnk hkm).trans hT
      have hcross' := (hcross R hR γ hγ hγhat' hh M hM hRot (i - 3) hρ' p hp horder
        e he m hkm).2.2.2
      have hγ1 : γ ≤ 1 := hγhat'.trans (hγhat256.trans (by norm_num))
      have hsqrt : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hγ1⟩
      have hEx : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
      have hB : ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ +
          3 / 2 * growthExponent d p * height M.nu γ cstar m (i - 3))) ≤
          ENNReal.ofReal (Real.exp (C * p + 3 / 2 * growthExponent d p * T)) := by
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add ?_ ?_))
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ C * p by positivity)
        · exact mul_le_mul_of_nonneg_left hheight (by positivity)
      have hk : i - 3 + 2 = i - 1 := by omega
      simp only [F, ite_eq_left hiJ, g, ← hk]
      refine (osc_ancestor_moment_le hd hcstar M hM hRot e he hnk hkm hp).trans ?_
      calc
        _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) *
            ENNReal.ofReal (Real.exp (C * p + 3 / 2 * growthExponent d p * T)) :=
          mul_le_mul' le_rfl (hcross'.trans hB)
        _ ≤ ENNReal.ofReal G := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · simp only [F, ite_eq_right hiJ, osc_cellAvg_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hmajor (y : I) (ω : ℤ → ShellField d) :
      U y ω ≤ ∑ i ∈ s, w i * (D * (A i y ω * F i y ω)) := by
    have hc' := hchain γ hγ hγσ' M hM hRot e he n m hdeep y y.2 ω j le_rfl hjJ
    have hw (i : ℤ) (hi : i ∈ s) :
        (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * N i y ω) ≤
          w i * (D * A i y ω) := by
      have hv' : v i ≤ ((i - j : ℤ) : ℝ) + Hb + 1 := by
        have hti : (t i : ℝ) ≤ i := by exact_mod_cast (min_le_left i J)
        dsimp only [v]
        rw [Int.cast_sub]
        linarith only [hti]
      exact osc_weight_le hHb (by linarith) (Real.log_nonneg (by linarith))
        (le_of_eq hδeq) (hv i hi) hv' (N i y ω)
    have hsplit : s = insert (J + 1) (Finset.Icc j J) := by
      ext i
      simp only [s, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [add_comm]
    refine hc'.trans (add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_)
    · have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
      have his : i ∈ s := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
      have hh := mul_le_mul_of_nonneg_right (hw i his) (Book.Ch02.vecNorm_nonneg
        (cubeAverage M.nu_pos m 0 ω (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) e))
      simp only [F, ite_eq_left hiJ, g]
      simpa only [N, t, min_eq_left hiJ, mul_assoc] using hh
    · have hJs : J + 1 ∈ s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hh := mul_le_mul_of_nonneg_left (hw (J + 1) hJs) hTop
      simp only [F, ite_eq_right (show ¬J + 1 ≤ J by omega)]
      have hterm : Top * ((4 : ℝ) ^ (-((J + 1 - j : ℤ) : ℝ) / Hb) *
          (4 * Kb) ^ (4 * N (J + 1) y ω)) ≤ w (J + 1) * (D * (A (J + 1) y ω * Top)) := by
        simpa only [mul_assoc, mul_left_comm Top, mul_comm Top] using hh
      simpa only [N, t, min_eq_right (by omega : J ≤ J + 1), mul_assoc, Top] using hterm
  have hsum : 0 < ∑ i ∈ s, w i := by
    exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hbig := osc_weighted_moment_le M.P.toMeasure I s hr (fun i _ ↦ (Real.exp_pos _).le)
    hsum (osc_sum_decay_le hα j (J + 1)) hU₀
    (fun i hi y ↦ ((hA i hi y).mul (hF i hi y)).const_mul D)
    (fun i _ y ω ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (hA₀ i y ω) (hF₀ i y ω))) hmajor
    (fun i hi ↦ osc_product_moment_le M.P.toMeasure I (Real.exp_pos _).le (by linarith)
      (by norm_num) hG (hA i hi) (hF i hi) (hA₀ i) (hF₀ i) (hA₂ i hi) (hF₂ i hi))
  exact (osc_lower_moment M.P.toMeasure I (by linarith : 0 ≤ q) (by dsimp [r]; linarith)
    (mul_nonneg (Real.rpow_nonneg hL _) hK) hU₀ hbig).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end IntermittentField.Provider
