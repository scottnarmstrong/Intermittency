module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Weighted.TransferB.Pointwise
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferB.Moments
import AnomalousScaling.Weighted.TransferB.Range
import AnomalousScaling.Weighted.TransferB.Shells
import AnomalousScaling.Weighted.TransferA.Lemma
import AnomalousScaling.Ext.HighOrder.Transfer.Budgets
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Common.SubGaussian.Moments

/-!
# Transfer of canonical errors, part (b)

AZ `l.wt.transfer`(b) (`sections/08-weighted.tex:397-400`, proof `08:425-451`): seen from a child
`v` of `w`, `𝔈^{◇,s}_w(𝔯) ≤ u + 3^{-sh} G 𝔈^{pl,s}_v(𝔯')` with `𝒰_v ∩ ℒ_w`-measurable `u, G ≥ 0`
and a `𝒰_w ∩ ℒ_w`-measurable random radius `𝔯' = 2^N 𝔯_*`, where `‖u‖_m ≤ ¼ 𝔱_𝔯` and
`‖G 𝔱_{𝔯'}‖_m ≤ C_fr 𝔱_𝔯`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `‖Z‖_q ≤ 2 √q c^{-1/2}` for `Z ≥ 0` with `E exp (c Z²) ≤ 2`. -/
private theorem transferB_eLpNorm_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z μ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q)
    (hint : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Z ω ^ 2)) ∂μ ≤ 2) :
    eLpNorm Z (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (2 * Real.sqrt q * (Real.sqrt c)⁻¹) := by
  have ht0 : 0 < (Real.sqrt c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
  have hψ : SubGaussian.psi2Norm Z μ ≤ ENNReal.ofReal (Real.sqrt c)⁻¹ := by
    refine SubGaussian.psi2Norm_le_of_lintegral_le ht0 ?_
    refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) hint
    rw [Real.norm_of_nonneg (hZ0 ω), inv_pow, Real.sq_sqrt hc.le, div_inv_eq_mul, mul_comm]
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hZm,
    ENNReal.toReal_ofReal (zero_le_one.trans hq)]
  refine (SubGaussian.eLpNorm'_le_psi2Norm hq).trans ((mul_le_mul_right hψ _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- The child transfer bound with explicit moment and block-shift budgets. -/
theorem exists_canonicalError_child_split_of_budgets (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr D γ₀ : ℝ, 1 ≤ Cfr ∧ 0 < D ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → D * (p * γ) ≤ 1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ Ct : ℝ, Cfr ≤ Ct →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → Real.sqrt (p * γ) * h ≤ 1 →
      ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h, ∀ (F : Flavor) (s r : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r →
      ∃ (N : (ℤ → ShellField d) → ℕ) (u G : (ℤ → ShellField d) → ℝ≥0∞),
        Measurable[outsideSigma M w ⊓ localSigma M w cW] N ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ ω, canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r ω ≤
          u ω + ENNReal.ofReal ((3 : ℝ) ^ (-(s * (h : ℝ)))) * G ω *
            canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl s (2 ^ N ω * rStar cT cstar γ h) ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) ∧
            eLpNorm (fun ω ↦ G ω * radiusProfile Ct p γ (rStar cT cstar γ h) (N ω))
                (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * tProfile Ct p γ r) := by
  obtain ⟨Ca, Cmom, γa, hCa, hCmom, hγa, ha⟩ :=
    eLpNorm_canonicalError_le_tProfile_of_budgets d hd cstar hcstar s₀ hs₀ qstar
  obtain ⟨C0, Cψ, Cθ, γσ, Nt, hC0, hCψ, hCθ, hγσ, hpt⟩ :=
    exists_transfer_pointwise d hd cstar hcstar
  obtain ⟨csg, hcsg, hcsg1, hshell⟩ := windowShellSum_gaussian d
  obtain ⟨Cs, hCs, hsS⟩ := eLpNorm_transferShellSum_le d
  set Q := max qstar 1 with hQ
  have hQ1 : 1 ≤ Q := le_max_right _ _
  let D := 24 * Q * Cmom
  have hD₁ : 1 ≤ D := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hQ1) hCmom
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  obtain ⟨γ1, hγ1, hsmall⟩ := exists_transferB_small hκ hcsg Q hs₀ hCθ (rhoC d + 3)
  obtain ⟨γt, hγt, htprof⟩ := tProfile_rStar_le hκ hcstar
  set Kz := 2 * Real.sqrt (16 * Q) * (Real.sqrt csg)⁻¹ with hKz
  set Ks := Cs * Real.sqrt (16 * Q) with hKs
  have hKz0 : 0 ≤ Kz := by positivity
  have hKs0 : 0 ≤ Ks := by positivity
  set Kε := Cθ + Cψ * (1 + Kz + Ks) with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  set Kf := 5 / 4 + Cψ * (1 + Kz + Ks) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  set Cu := 4 * (C0 * ((Nt : ℝ) * (3 * (1 / 4 * Ca)) + 2 * Kε)) with hCu
  set Cg := 8 * C0 * Kf with hCg
  set γ₀ := min (min (min γa γσ) (min γ1 γt)) (1 / 256) with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (lt_min hγa.1 hγσ) (lt_min hγ1 hγt)) (by norm_num)
  refine ⟨max 1 (max Cu Cg), D, γ₀, le_max_left _ _, hD₀, ⟨hγ₀0, min_le_right _ _⟩, ?_⟩
  intro γ p hγ hγle hp hDγ M hM hrot cT hcT hcT1 Ct hCt h hh hshift w cW hcW z hz F s r hs hs' hr
  have hγa' : γ ≤ γa :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγ256 : γ ≤ 1 / 256 := hγle.trans (min_le_right _ _)
  have hγσ' : γ ≤ γσ :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγ1' : γ ≤ γ1 :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγt' : γ ≤ γt :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hM' := hM
  obtain ⟨hMγ, hMc, hPR⟩ := hM'
  obtain ⟨h1h, hθ, hγsq, -, h3γ, hh3, hq128, hhs, hlog⟩ := hsmall γ hγ hγ1' hγ256 h hh
  have h4 : 4 ≤ h := AnomalousScaling.Range.four_le_block_length hγ hγ256 hκ hh
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs0 : 0 < s := hs₀.trans_le hs
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  set μ := M.P.toMeasure with hμ
  set σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ) with hσdef
  have hσ : ∀ l, 0 < σ l := fun l ↦ (Annealed.sigmaBar M l).2
  set v := childWindow h w z with hv
  have hvs : v.scale = w.scale - h := rfl
  have hvw : v.scale ≤ w.scale := by rw [hvs]; omega
  set rs := rStar cT cstar γ h with hrsdef
  set q := shellRatio γ h with hqdef
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  have hrs : 0 < rs := by
    have h1 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
    rw [hrsdef, rStar]
    have h2 : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hcstar
    have h3 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
    have h5 : (0 : ℝ) < (3 : ℝ) ^ (-(1 - γ) * h) := Real.rpow_pos_of_pos three_pos _
    positivity
  set cs := F.cutoff w.scale cW with hcs
  have hcsW : cs ≤ cW := by
    rw [hcs]
    cases F <;> first | exact le_rfl | exact hcW
  set Z : (ℤ → ShellField d) → ℝ := fun ω ↦ windowShellSum M.gamma cs w ω with hZ
  set S : (ℤ → ShellField d) → ℝ := fun ω ↦
    transferShellSum M.gamma v.scale w.scale v.bigCube ω with hS
  set ε : (ℤ → ShellField d) → ℝ := fun ω ↦
    Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma * (r + Z ω + S ω) with hε
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω ↦ windowShellSum_nonneg _ _ _ _
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω ↦ transferShellSum_nonneg _ _ _ _ _
  have hϑ0 : 0 ≤ Cθ * (M.gamma * (h : ℝ) ^ 2) :=
    mul_nonneg hCθ.le (mul_nonneg M.shellPrefix.gamma_pos.le (sq_nonneg _))
  have hP0 : 0 ≤ Cψ * Real.sqrt M.gamma := mul_nonneg hCψ.le (Real.sqrt_nonneg _)
  have hε0 : ∀ ω, 0 ≤ ε ω := fun ω ↦
    add_nonneg hϑ0 (mul_nonneg hP0 (add_nonneg (add_nonneg hr (hZ0 ω)) (hS0 ω)))
  obtain ⟨T, hTcard, hTfam, hpoint⟩ := hpt w F
  set far : Vec d → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
    transferFar M.nu M.gamma (σ w.scale) w cW F s r (v.nbhd (rho2 d)) y ω with hfar
  set E := canonicalError M.nu M.gamma σ w cW F s r with hE
  set a : ℝ := (3 : ℝ) ^ (-(s * (h : ℝ))) with hadef
  have ha0 : 0 ≤ a := Real.rpow_nonneg zero_le_three _
  have hat : ∀ ω, 0 ≤ ∑ y ∈ T, (far y ω).toReal := fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  set uR : (ℤ → ShellField d) → ℝ := fun ω ↦
    C0 * (∑ y ∈ T, (far y ω).toReal + a * ε ω) with huR
  set GR : (ℤ → ShellField d) → ℝ := fun ω ↦ C0 * (1 + ε ω) with hGR
  set N : (ℤ → ShellField d) → ℕ := fun ω ↦ transferIndex q r rs (Z ω) with hN
  have huR0 : ∀ ω, 0 ≤ uR ω := fun ω ↦
    mul_nonneg hC0.le (add_nonneg (hat ω) (mul_nonneg ha0 (hε0 ω)))
  have hGR0 : ∀ ω, 0 ≤ GR ω := fun ω ↦ mul_nonneg hC0.le (add_nonneg zero_le_one (hε0 ω))
  -- measurability
  have htree := treeWindow_child_sigma M hPR (n := 0) (r := 0) (V := w) (cV := cW) hcW .root
    hh3 hz
  have hΩ : v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) := htree.2.2.1.trans htree.2.2.2.1
  have hZU : Measurable[outsideSigma M w] Z :=
    measurable_windowShellSum_outsideSigma M M.gamma cs w
  have hZL : Measurable[localSigma M w cW] Z :=
    measurable_windowShellSum_localSigma M M.gamma w hcsW
  have hZv : Measurable[outsideSigma M v] Z := hZU.mono htree.2.1 le_rfl
  have hSv : Measurable[outsideSigma M v] S :=
    @measurable_transferShellSum_of_eval d _ (outsideSigma M v) M.gamma v.scale w.scale
      v.bigCube Set.univ isOpen_univ (Set.subset_univ _) id fun k hk x _ i j ↦
        measurable_shell_outsideSigma M v (Finset.mem_Ioc.1 hk).1 x i j
  have hGvU : v.bigCube ⊆ w.nbhd (rhoC d + 3) :=
    (subset_closure.trans v.closure_bigCube_subset).trans hΩ
  have hSL : Measurable[localSigma M w cW] S :=
    @measurable_transferShellSum_of_eval d _ (localSigma M w cW) M.gamma v.scale w.scale
      v.bigCube _ (rootNear_isOpen_nbhd w _) hGvU id fun k hk x hx i j ↦
        measurable_shell_sigmaLE M ((Finset.mem_Ioc.1 hk).2.trans hcW) hx i j
  have hsubQ : ∀ y ∈ T, ∀ k ≤ F.top w.scale,
      ∀ Q' ∈ triadicSubcubes (w.rot : Mat d) y (F.top w.scale) k,
      closure Q' ⊆ w.nbhd (rhoC d + 3) := fun y hy k hk Q' hQ' ↦
    (closure_mono (subset_of_mem_triadicSubcubes hk hQ')).trans
      (w.closure_rotCube_family_subset (hTfam y hy))
  have hfarL : ∀ y ∈ T, Measurable[localSigma M w cW] (far y) := fun y hy ↦
    @measurable_transfer_far d _ (localSigma M w cW) M.nu (σ w.scale) M.nu_pos (hσ _) M.gamma r s
      w cW F (v.nbhd (rho2 d)) y (F.top w.scale) (hsubQ y hy) fun k hk Q' hQ' _ x hx i j ↦
        measurable_canonicalField M M.nu w hcW F (hsubQ y hy k hk Q' hQ' hx) i j
  have hfarU : ∀ y ∈ T, Measurable[outsideSigma M v] (far y) := fun y hy ↦
    @measurable_transfer_far d _ (outsideSigma M v) M.nu (σ w.scale) M.nu_pos (hσ _) M.gamma r s
      w cW F (v.nbhd (rho2 d)) y (F.top w.scale) (hsubQ y hy) fun k _ Q' hQ' hdis x hx i j ↦ by
        have hopen : IsOpen Q' := by
          obtain ⟨n, -, rfl⟩ := hQ'
          exact (rotCube_isDomain w.rot.2 _ _).1
        exact measurable_canonicalField_outsideSigma M M.nu w v hvw hcW F hopen hdis hx i j
  have hmeas : ∀ mΩ : MeasurableSpace (ℤ → ShellField d), Measurable[mΩ] Z → Measurable[mΩ] S →
      (∀ y ∈ T, Measurable[mΩ] (far y)) → Measurable[mΩ] uR ∧ Measurable[mΩ] GR := by
    intro mΩ h1 h2 h3
    have hε' : Measurable ε := (((h1.const_add r).add h2).const_mul _).const_add _
    exact ⟨((Finset.measurable_fun_sum T fun y hy ↦ (h3 y hy).ennreal_toReal).add
      (hε'.const_mul a)).const_mul C0, (hε'.const_add 1).const_mul C0⟩
  have hmU := hmeas (outsideSigma M v) hZv hSv hfarU
  have hmL := hmeas (localSigma M w cW) hZL hSL hfarL
  have hNm : Measurable[outsideSigma M w ⊓ localSigma M w cW] N := by
    refine transferB_measurable_inf ?_ ?_
    · exact (measurable_transferIndex hq0 hrs).comp hZU
    · exact (measurable_transferIndex hq0 hrs).comp hZL
  have hum : Measurable[outsideSigma M v ⊓ localSigma M w cW] fun ω ↦ ENNReal.ofReal (uR ω) :=
    transferB_measurable_inf hmU.1.ennreal_ofReal hmL.1.ennreal_ofReal
  have hGm : Measurable[outsideSigma M v ⊓ localSigma M w cW] fun ω ↦ ENNReal.ofReal (GR ω) :=
    transferB_measurable_inf hmU.2.ennreal_ofReal hmL.2.ennreal_ofReal
  -- the inequality
  have hpoint' : ∀ ω, E ω ≠ ∞ ∧ (∀ y ∈ T, far y ω ≤ 3 * E ω) ∧
      E ω ≤ ENNReal.ofReal (uR ω) + ENNReal.ofReal a * ENNReal.ofReal (GR ω) *
        canonicalError M.nu M.gamma σ v w.scale .pl s (2 ^ N ω * rs) ω := fun ω ↦ by
    have hr' : shellRatio M.gamma h * (r + windowShellSum M.gamma (F.cutoff w.scale cW) w ω) ≤
        2 ^ N ω * rs := by
      rw [hMγ]
      have := le_two_pow_transferIndex (q := q) (r := r) hrs (Z ω)
      simp only [hZ, hMγ] at this
      simpa only [hN, hZ, hMγ] using this
    exact hpoint M hMc (hMγ.symm ▸ hγσ') hPR h h4 (hMγ.symm ▸ hlog) (hMγ.symm ▸ h3γ) hh3 cW hcW z
      hz s r (2 ^ N ω * rs) hs0 hs' hr ω hr'
  refine ⟨N, fun ω ↦ ENNReal.ofReal (uR ω), fun ω ↦ ENNReal.ofReal (GR ω), hNm, hum, hGm,
    fun ω ↦ (hpoint' ω).2.2, fun m hm hmp ↦ ?_⟩
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  -- the norms of the shell sums
  have hmQ : 2 * m ≤ 16 * Q * p := by
    have := mul_le_mul_of_nonneg_right (le_max_left qstar 1) hp0.le
    rw [← hQ] at this
    linarith only [hmp, this]
  have h2m : 1 ≤ 2 * m := by linarith only [hm]
  have hq1 : 1 ≤ ENNReal.ofReal (2 * m) := ENNReal.one_le_ofReal.2 h2m
  have hm1 : 1 ≤ ENNReal.ofReal m := ENNReal.one_le_ofReal.2 hm
  have hmm : ENNReal.ofReal m ≤ ENNReal.ofReal (2 * m) :=
    ENNReal.ofReal_le_ofReal (by linarith only [hm])
  have hsqrt : Real.sqrt (2 * m) ≤ Real.sqrt (16 * Q) * Real.sqrt p := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hmQ
  have hZm : AEStronglyMeasurable Z μ :=
    (measurable_windowShellSum M.gamma (w := w) (ω := id) fun k _ ↦
      (measurable_windowShellSize M.gamma k w).comp (measurable_pi_apply k)).aestronglyMeasurable
  have hZint := ((hshell M w).2 cs).1
  have hSn' := hsS M (v.rot : Mat d) v.rot.2 v.centre (v.scale + cG d) v.scale w.scale
    (by omega) hvw (2 * m) h2m
  have hSm : AEStronglyMeasurable S μ := hSn'.1
  have hZn : eLpNorm Z (ENNReal.ofReal (2 * m)) μ ≤ ENNReal.ofReal (Kz * Real.sqrt p) := by
    refine (transferB_eLpNorm_of_gaussian hZm hZ0 hcsg h2m hZint).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hKz]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt zero_le_two)
      (inv_nonneg.2 (Real.sqrt_nonneg csg))
    exact this.trans_eq (by ring)
  have hSn : eLpNorm S (ENNReal.ofReal (2 * m)) μ ≤
      ENNReal.ofReal (Ks * h * Real.sqrt p) := by
    refine hSn'.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlc : (w.scale : ℝ) - (v.scale : ℝ) = (h : ℝ) := by
      rw [hvs]
      push_cast
      ring
    rw [hlc, hKs]
    exact (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hCs.le hh0)).trans_eq (by ring)
  -- the parameters
  set x := r / Real.sqrt p with hx
  have hx0 : 0 ≤ x := div_nonneg hr (Real.sqrt_nonneg _)
  set Y := Real.sqrt (p * γ) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hYY : Y = Real.sqrt p * Real.sqrt γ := Real.sqrt_mul hp0.le _
  have hrx : r = Real.sqrt p * x := by
    rw [hx, mul_div_cancel₀ _ (Real.sqrt_pos.2 hp0).ne']
  have hx2 : x ^ 2 = r ^ 2 / p := by rw [hx, div_pow, Real.sq_sqrt hp0.le]
  have hsγY : Real.sqrt γ ≤ Y := by
    rw [hYY]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_sqrt.2 hp)
  have hpγ : p * γ ≤ 1 := (le_mul_of_one_le_left (by positivity) hD₁).trans hDγ
  have hY1 : Y ≤ 1 := Real.sqrt_le_one.2 hpγ
  have hYh : Y * h ≤ 1 := hshift
  have hMsγ : Real.sqrt M.gamma = Real.sqrt γ := by rw [hMγ]
  have hϑ4 : Cθ * (M.gamma * (h : ℝ) ^ 2) ≤ 1 / 4 := hMγ.symm ▸ hθ
  have hϑY : Cθ * (M.gamma * (h : ℝ) ^ 2) ≤ Cθ * Y :=
    mul_le_mul_of_nonneg_left (hMγ.symm ▸ hγsq.trans hsγY) hCθ.le
  have htr : tProfile Ct p γ r = Ct * Y * Real.exp (x ^ 2) := by
    rw [tProfile, hx2]
  have hCt1 : 1 ≤ Ct := (le_max_left _ _).trans hCt
  have hCtu : Cu ≤ Ct := ((le_max_left _ _).trans (le_max_right _ _)).trans hCt
  constructor
  · -- the norm of `u`
    have hEn : eLpNorm E (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (1 / 4 * Ca * (Y * Real.exp (x ^ 2))) := by
      have hmom : (3 * m) * (Cmom * γ) ≤ 1 := by
        calc
          _ ≤ (8 * Q * p) * (3 * (Cmom * γ)) := by
            rw [mul_comm (3 : ℝ) m, mul_assoc]
            gcongr
            exact hmp.trans (by rw [hQ]; gcongr; exact le_max_left _ _)
          _ = D * (p * γ) := by dsimp only [D]; ring
          _ ≤ 1 := hDγ
      refine (ha γ p hγ hγa' hp hpγ M hM hrot Ca le_rfl w cW hcW F s r m hs hs' hr hm hmp hmom).trans_eq ?_
      rw [tProfile, ← hY, hx2]
      ring_nf
    have hfarm : ∀ y ∈ T, AEStronglyMeasurable (fun ω ↦ (far y ω).toReal) μ := fun y hy ↦ by
      have h1 : Measurable[completedSigma M] (far y) :=
        (hfarL y hy).mono (sigmaLE_le_completedSigma M _ _) le_rfl
      exact (NullMeasurable.aemeasurable (μ := μ) h1).ennreal_toReal.aestronglyMeasurable
    have hfarn : ∀ y ∈ T, eLpNorm (fun ω ↦ (far y ω).toReal) (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (3 * (1 / 4 * Ca * (Y * Real.exp (x ^ 2)))) := by
      intro y hy
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := 3) (g := E) _ (hfarm y hy)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (mul_le_mul_right hEn _)
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
      exact ENNReal.ofReal_toReal_le.trans ((hpoint' ω).2.1 y hy)
    have hεn : eLpNorm ε (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (Kε * (Y * (h * (1 + x)))) := by
      refine (eLpNorm_le_eLpNorm_of_exponent_le hmm).trans ?_
      refine (transferB_eLpNorm_affine hϑ0 hP0 hr (by positivity) (by positivity) hq1 hZn
        hSn).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1h' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1h
      have e : Cψ * Real.sqrt M.gamma * (r + Kz * Real.sqrt p + Ks * h * Real.sqrt p) =
          Cψ * Y * (x + Kz + Ks * h) := by
        rw [hMsγ, hYY]
        linear_combination (Cψ * Real.sqrt γ) * hrx
      have h2 : x + Kz + Ks * h ≤ (1 + Kz + Ks) * (h * (1 + x)) := by
        have b1 : x ≤ h * (1 + x) :=
          (le_add_of_nonneg_left zero_le_one).trans
            (le_mul_of_one_le_left (add_nonneg zero_le_one hx0) h1h')
        have b2 : 1 ≤ (h : ℝ) * (1 + x) :=
          one_le_mul_of_one_le_of_one_le h1h' (le_add_of_nonneg_right hx0)
        have b3 : (h : ℝ) ≤ h * (1 + x) :=
          le_mul_of_one_le_right hh0 (le_add_of_nonneg_right hx0)
        have c2 := mul_le_mul_of_nonneg_left b2 hKz0
        have c3 := mul_le_mul_of_nonneg_left b3 hKs0
        linear_combination b1 + c2 + c3
      have h3 : Cθ * Y ≤ Cθ * (Y * (h * (1 + x))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hY0
          (one_le_mul_of_one_le_of_one_le h1h' (le_add_of_nonneg_right hx0))) hCθ.le
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCψ.le hY0)
      rw [e, hKε]
      linear_combination hϑY + h3 + h4
    have hεm : AEStronglyMeasurable ε μ :=
      (((hZm.aemeasurable.const_add r).add hSm.aemeasurable).const_mul _ |>.const_add
        _).aestronglyMeasurable
    have haε : a * (Kε * (Y * (h * (1 + x)))) ≤ 2 * Kε * (Y * Real.exp (x ^ 2)) := by
      have h1 : (h : ℝ) * a ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hh0) hhs
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (neg_le_neg (mul_le_mul_of_nonneg_right hs hh0))
      have h2 : 1 + x ≤ 2 * Real.exp (x ^ 2) := by
        have h3 := Real.add_one_le_exp (x ^ 2)
        nlinarith only [h3, sq_nonneg (x - 1)]
      have h4 := mul_le_mul h1 h2 (add_nonneg zero_le_one hx0) zero_le_one
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hKε0 hY0)
      linear_combination h5
    have hfun : uR = C0 • ((∑ y ∈ T, fun ω ↦ (far y ω).toReal) + a • ε) := by
      funext ω
      simp only [huR, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    have hE0 : 0 ≤ Y * Real.exp (x ^ 2) := mul_nonneg hY0 (Real.exp_nonneg _)
    have hCa0 : 0 ≤ 1 / 4 * Ca := mul_nonneg (by norm_num) (zero_le_one.trans hCa)
    have huRn : eLpNorm uR (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (C0 * ((Nt : ℝ) * (3 * (1 / 4 * Ca * (Y * Real.exp (x ^ 2)))) +
          2 * Kε * (Y * Real.exp (x ^ 2)))) := by
      have hn1 : 0 ≤ 3 * (1 / 4 * Ca * (Y * Real.exp (x ^ 2))) :=
        mul_nonneg (by norm_num) (mul_nonneg hCa0 hE0)
      rw [hfun, ENNReal.ofReal_mul hC0.le, ← Real.enorm_of_nonneg hC0.le]
      refine eLpNorm_const_smul_le.trans (mul_le_mul_right ?_ _)
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hn1)
        (mul_nonneg (mul_nonneg zero_le_two hKε0) hE0)]
      refine (eLpNorm_add_le hm1).trans (add_le_add ?_ ?_)
      · refine (eLpNorm_sum_le hm1).trans ((Finset.sum_le_sum hfarn).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg Nt),
          ENNReal.ofReal_natCast]
        exact mul_le_mul_left (Nat.cast_le.2 hTcard) _
      · refine eLpNorm_const_smul_le.trans ?_
        rw [Real.enorm_of_nonneg ha0]
        refine (mul_le_mul_right hεn _).trans ?_
        rw [← ENNReal.ofReal_mul ha0]
        exact ENNReal.ofReal_le_ofReal haε
    have huRm : AEStronglyMeasurable (fun ω ↦ ENNReal.ofReal (uR ω)) μ := by
      have h1 : Measurable[completedSigma M] uR :=
        hmL.1.mono (sigmaLE_le_completedSigma M _ _) le_rfl
      exact (NullMeasurable.aemeasurable (μ := μ) h1).ennreal_ofReal.aestronglyMeasurable
    refine (eLpNorm_mono_enorm_ae (g := uR) huRm (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
      (huRn.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [enorm_eq_self, Real.enorm_of_nonneg (huR0 ω)]
    rw [htr]
    have h1 := mul_le_mul_of_nonneg_right hCtu hE0
    rw [hCu] at h1
    linear_combination (1 / 4 : ℝ) * h1
  · -- the norm of `G 𝔱_{𝔯'}`
    have hq16 : 16 * q ^ 2 ≤ 1 := by
      have h1 : 128 * q ^ 2 ≤ 128 * Q * q ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hQ1) (sq_nonneg _)
      linarith only [h1, hq128, hcsg1, sq_nonneg q]
    have hrs2 : Real.exp (rs ^ 2 / p) ≤ 4 := by
      have H := htprof γ hγ hγt' h hh cT hcT.le hcT1 1 2 zero_le_one le_rfl
      rw [tProfile, one_mul, mul_one, ← hrsdef] at H
      have hexp := le_of_mul_le_mul_left (H.trans_eq (mul_comm _ _))
        (Real.sqrt_pos.2 (by positivity : 0 < 2 * γ))
      calc
        _ ≤ Real.exp (rs ^ 2 / 2 + rs ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          linarith only [div_le_self (sq_nonneg rs) hp]
        _ ≤ 4 := by
          rw [Real.exp_add]
          nlinarith only [hexp, Real.exp_pos (rs ^ 2 / 2)]
    set f : (ℤ → ShellField d) → ℝ := fun ω ↦
      (1 + Cθ * (M.gamma * (h : ℝ) ^ 2)) + Cψ * Real.sqrt M.gamma * (Real.sqrt p + Z ω + S ω)
      with hfdef
    set g : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.exp (8 * q ^ 2 / p * Z ω ^ 2) with hgdef
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω ↦ add_nonneg (add_nonneg zero_le_one hϑ0)
      (mul_nonneg hP0 (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (hZ0 ω)) (hS0 ω)))
    have hfm : AEStronglyMeasurable f μ :=
      (((hZm.aemeasurable.const_add _).add hSm.aemeasurable).const_mul _ |>.const_add
        _).aestronglyMeasurable
    have hgm : AEStronglyMeasurable g μ :=
      Real.continuous_exp.comp_aestronglyMeasurable ((hZm.pow 2).const_mul _)
    have hfn : eLpNorm f (ENNReal.ofReal (2 * m)) μ ≤ ENNReal.ofReal Kf := by
      refine (transferB_eLpNorm_affine (add_nonneg zero_le_one hϑ0) hP0 (Real.sqrt_nonneg _)
        (by positivity) (by positivity) hq1 hZn hSn).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : Cψ * Real.sqrt M.gamma * (Real.sqrt p + Kz * Real.sqrt p + Ks * h * Real.sqrt p) =
          Cψ * (Y * (1 + Kz) + Ks * (Y * h)) := by
        rw [hMsγ, hYY]
        ring
      have h1 : Y * (1 + Kz) + Ks * (Y * h) ≤ 1 + Kz + Ks := by
        have c1 := mul_le_mul_of_nonneg_right hY1 (add_nonneg zero_le_one hKz0)
        have c2 := mul_le_mul_of_nonneg_left hYh hKs0
        linear_combination c1 + c2
      have h2 := mul_le_mul_of_nonneg_left h1 hCψ.le
      rw [e, hKf]
      linear_combination hϑ4 + h2
    have hgn : eLpNorm g (ENNReal.ofReal (2 * m)) μ ≤ 2 := by
      refine transferB_eLpNorm_exp_sq_le hZm h2m ?_ hZint
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
      have h1 : m ≤ 8 * Q * p := by linarith only [hmQ]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * q ^ 2)
      have h3 := mul_le_mul_of_nonneg_right hq128 hp0.le
      linear_combination h2 + h3
    set A : ℝ := 4 * C0 * (Ct * Y * Real.exp (x ^ 2)) with hAdef
    have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hC0.le)
      (mul_nonneg (mul_nonneg (zero_le_one.trans hCt1) hY0) (Real.exp_nonneg _))
    have hbound : ∀ ω, GR ω * tProfile Ct p γ (2 ^ N ω * rs) ≤ A * (f ω * g ω) := by
      intro ω
      have hr' := sq_two_pow_transferIndex_le (q := q) (r := r) (z := Z ω) hrs hq16
      have hexp : Real.exp ((2 ^ N ω * rs) ^ 2 / p) ≤
          4 * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2 / 2))) * g ω := by
        have h1 : (2 ^ N ω * rs) ^ 2 / p ≤
            rs ^ 2 / p + (x ^ 2 + -(x ^ 2 / 2)) + 8 * q ^ 2 / p * Z ω ^ 2 := by
          refine (div_le_div_of_nonneg_right hr' hp0.le).trans_eq ?_
          rw [hx2]
          ring
        refine (Real.exp_le_exp.2 h1).trans ?_
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrs2
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) (Real.exp_nonneg _)
      have hdamp : (1 + ε ω) * Real.exp (-(x ^ 2 / 2)) ≤ f ω := by
        set e := Real.exp (-(x ^ 2 / 2)) with he
        have he0 : 0 ≤ e := Real.exp_nonneg _
        have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        have hxe : x * e ≤ 1 := by
          rw [he, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          have h1 := Real.add_one_le_exp (x ^ 2 / 2)
          nlinarith only [h1, sq_nonneg (x - 1)]
        have hre : r * e ≤ Real.sqrt p := by
          have := mul_le_mul_of_nonneg_left hxe (Real.sqrt_nonneg p)
          rw [mul_one, ← mul_assoc, ← hrx] at this
          exact this
        have h1 : (1 + Cθ * (M.gamma * (h : ℝ) ^ 2) +
              Cψ * Real.sqrt M.gamma * (Z ω + S ω)) * e ≤
            1 + Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma * (Z ω + S ω) :=
          mul_le_of_le_one_right (add_nonneg (add_nonneg zero_le_one hϑ0)
            (mul_nonneg hP0 (add_nonneg (hZ0 ω) (hS0 ω)))) he1
        have h2 := mul_le_mul_of_nonneg_left hre hP0
        simp only [hε, hfdef]
        linear_combination h1 + h2
      have hC : 0 ≤ Ct * Y := mul_nonneg (zero_le_one.trans hCt1) hY0
      have hg0 : 0 ≤ g ω := Real.exp_nonneg _
      calc GR ω * tProfile Ct p γ (2 ^ N ω * rs)
          = C0 * (1 + ε ω) * (Ct * Y * Real.exp ((2 ^ N ω * rs) ^ 2 / p)) := by
            rw [tProfile, ← hY]
        _ ≤ C0 * (1 + ε ω) *
              (Ct * Y * (4 * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2 / 2))) * g ω)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (hGR0 ω)
        _ = A * ((1 + ε ω) * Real.exp (-(x ^ 2 / 2)) * g ω) := by rw [hAdef]; ring
        _ ≤ A * (f ω * g ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdamp hg0) hA0
    have hlhsm : AEStronglyMeasurable (fun ω ↦
        ENNReal.ofReal (GR ω) * radiusProfile Ct p γ rs (N ω)) μ := by
      have h1 : Measurable[completedSigma M] fun ω ↦ ENNReal.ofReal (GR ω) :=
        hmL.2.ennreal_ofReal.mono (sigmaLE_le_completedSigma M _ _) le_rfl
      have h2 : Measurable[completedSigma M] N :=
        ((measurable_transferIndex hq0 hrs).comp hZL).mono (sigmaLE_le_completedSigma M _ _)
          le_rfl
      have h3 : Measurable[completedSigma M] fun ω ↦ radiusProfile Ct p γ rs (N ω) :=
        (measurable_of_countable (radiusProfile Ct p γ rs)).comp h2
      exact (NullMeasurable.aemeasurable (μ := μ) (h1.mul h3)).aestronglyMeasurable
    have hmono : eLpNorm (fun ω ↦ ENNReal.ofReal (GR ω) * radiusProfile Ct p γ rs (N ω))
          (ENNReal.ofReal m) μ ≤
        eLpNorm (A • fun ω ↦ f ω * g ω) (ENNReal.ofReal m) μ := by
      refine eLpNorm_mono_enorm_ae hlhsm (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [enorm_eq_self, radiusProfile, ← ENNReal.ofReal_mul (hGR0 ω), Pi.smul_apply, smul_eq_mul,
        Real.enorm_of_nonneg (mul_nonneg hA0 (mul_nonneg (hf0 ω) (Real.exp_nonneg _)))]
      exact ENNReal.ofReal_le_ofReal (hbound ω)
    refine hmono.trans (eLpNorm_const_smul_le.trans ?_)
    rw [Real.enorm_of_nonneg hA0]
    refine (mul_le_mul_right ((transferB_eLpNorm_mul_le hfm hgm).trans
      (mul_le_mul' hfn hgn)) _).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hKf0, ← ENNReal.ofReal_mul hA0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [htr]
    have hCtg : Cg ≤ max 1 (max Cu Cg) := (le_max_right _ _).trans (le_max_right _ _)
    have ht0 : 0 ≤ Ct * Y * Real.exp (x ^ 2) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hCt1) hY0) (Real.exp_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hCtg ht0
    rw [hAdef]
    refine le_trans (le_of_eq ?_) h1
    rw [hCg]
    ring

/-- **AZ `l.wt.transfer`(b)** (`08:397-400`). Stated for every `s ∈ [s₀, 1/32]`, every radius
`𝔯 ≥ 0` and every cutoff `c_w ≥ l`; the child is `childWindow h w z`, with the cutoff `l`, and the
random radius is `𝔯' = 2^{N} 𝔯_*`. -/
theorem exists_canonicalError_child_split_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → 0 < γ → γ ≤ γ₀ → 1 ≤ p →
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ Ct : ℝ, Cfr ≤ Ct →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h, ∀ (F : Flavor) (s r : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r →
      ∃ (N : (ℤ → ShellField d) → ℕ) (u G : (ℤ → ShellField d) → ℝ≥0∞),
        Measurable[outsideSigma M w ⊓ localSigma M w cW] N ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ ω, canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r ω ≤
          u ω + ENNReal.ofReal ((3 : ℝ) ^ (-(s * (h : ℝ)))) * G ω *
            canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl s (2 ^ N ω * rStar cT cstar γ h) ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) ∧
            eLpNorm (fun ω ↦ G ω * radiusProfile Ct p γ (rStar cT cstar γ h) (N ω))
                (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * tProfile Ct p γ r) := by
  obtain ⟨Cfr, D, γ₀, hCfr, hD, hγ₀, H⟩ := exists_canonicalError_child_split_of_budgets d hd cstar hcstar κ hκ s₀ hs₀ qstar
  obtain ⟨γ₁, hγ₁, hbudget⟩ := exists_transfer_budget_threshold hκ hD hγ₀
  refine ⟨Cfr, γ₁, hCfr, hγ₁, ?_⟩
  intro c γ p hc hγ hγle hp hpc M hM hrot cT hcT hcT1 Ct hCt h hh
  obtain ⟨hle, hbud⟩ := hbudget hc ⟨hγ, hγle, hp, hpc⟩
  obtain ⟨hmom, hshift⟩ := hbud hh
  exact H γ p hγ hle hp hmom M hM hrot cT hcT hcT1 Ct hCt h hh hshift

/-- **AZ `l.wt.transfer`(b)** (`08:397-400`). Stated for every `s ∈ [s₀, 1/32]`, every radius
`𝔯 ≥ 0` and every cutoff `c_w ≥ l`; the child is `childWindow h w z`, with the cutoff `l`, and the
random radius is `𝔯' = 2^{N} 𝔯_*`. -/
theorem exists_canonicalError_child_split (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ Ct : ℝ, Cfr ≤ Ct →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h, ∀ (F : Flavor) (s r : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r →
      ∃ (N : (ℤ → ShellField d) → ℕ) (u G : (ℤ → ShellField d) → ℝ≥0∞),
        Measurable[outsideSigma M w ⊓ localSigma M w cW] N ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ ω, canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r ω ≤
          u ω + ENNReal.ofReal ((3 : ℝ) ^ (-(s * (h : ℝ)))) * G ω *
            canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl s (2 ^ N ω * rStar cT cstar γ h) ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) ∧
            eLpNorm (fun ω ↦ G ω * radiusProfile Ct p γ (rStar cT cstar γ h) (N ω))
                (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * tProfile Ct p γ r) := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_canonicalError_child_split_of_one_le d hd cstar hcstar κ hκ s₀ hs₀ qstar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun c γ p hc h ↦
    H c γ p hc h.1 h.2.1 (one_le_two.trans h.2.2.1) h.2.2.2⟩

end AnomalousScaling.Weighted
