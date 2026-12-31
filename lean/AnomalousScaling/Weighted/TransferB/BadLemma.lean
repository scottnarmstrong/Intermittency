module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Weighted.TransferB.BadPointwise
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferB.Moments
import AnomalousScaling.Weighted.TransferB.Range
import AnomalousScaling.Weighted.TransferB.Shells
import AnomalousScaling.Weighted.TransferA.Lemma
import AnomalousScaling.Ext.HighOrder.Transfer.Budgets
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Root.Defs.JMeasurable
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain

/-!
# Transfer of canonical errors, part (c)

AZ `l.wt.transfer`(c) (`sections/08-weighted.tex:402`, proof `08:453-461`): for a child `v`
of `w`, `X_{v,l} ≤ 𝔈^{cor,1/32}_v(𝔯)`, and for `l - h ≤ i < l`
`X_{v,i} ≤ u_i + G_i 𝔈^{pl,1/32}_v(𝔯)` with `𝒰_v ∩ ℒ_w`-measurable `u_i, G_i ≥ 0`,
`‖u_i‖_m ≤ C h √(pγ)` and `‖G_i‖_m ≤ C`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `F_Q` is measurable for every `σ`-algebra which makes `a_l` measurable on the closures of the
far subcubes and `(k_l - k_i)_Q` measurable. -/
private theorem transferB_measurable_badFar [NeZero d]
    {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (v : Window d)
    (i l : ℤ)
    (hm : ∀ k ≤ i, ∀ Q' ∈ triadicSubcubes (v.rot : Mat d) v.centre i k,
      Disjoint Q' (v.nbhd (rho2 d)) → ∀ x ∈ closure Q', ∀ a b,
        Measurable fun ω ↦ coeffField ν l ω x a b)
    (hH : ∀ a b, Measurable fun ω ↦
      volumeAverageMat (rotCube (v.rot : Mat d) v.centre i) (shellBand ω i l) a b) :
    Measurable (transferBadFar ν σ v i l) := by
  unfold transferBadFar
  refine (Measurable.tsum fun n ↦ measurable_const.mul ?_).pow_const _
  have hk : i - (n : ℤ) ≤ i := sub_le_self _ (Int.natCast_nonneg n)
  refine Measurable.biSup _ (finite_triadicSubcubes _ _ hk).countable fun Q' hQ' ↦ ?_
  by_cases hdis : Disjoint Q' (v.nbhd (rho2 d))
  swap
  · simp only [iSup_neg hdis]
    exact measurable_const
  simp only [iSup_pos hdis]
  have hmQ := hm _ hk Q' hQ' hdis
  obtain ⟨z, -, rfl⟩ := hQ'
  have hQo : IsOpen (rotCube (v.rot : Mat d) v.centre i) :=
    (rotCube_isDomain v.rot.2 v.centre i).1
  have hc := fun ω ↦ continuous_symm_subtractedField ν l i hQo.measurableSet ω
  have h := measurable_iSup_coarseJ (Ω := ℤ → ShellField d) (ι := Unit) v.rot.2
    (x := v.centre + (3 : ℝ) ^ (i - (n : ℤ)) • fun j ↦ (z j : ℝ)) (l := i - n) hν hσ
    (A := fun ω y ↦ coeffField ν l ω y -
      volumeAverageMat (rotCube (v.rot : Mat d) v.centre i) (shellBand ω i l))
    (fun ω ↦ (hc ω).1.continuousOn) (fun ω y _ ↦ (hc ω).2 y)
    (fun y hy a b ↦ (hmQ y hy a b).sub (hH a b)) (fun _ _ ↦ (0 : Mat d)) Set.univ
    (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ by ext; simp [symmPart])
  simpa only [Set.mem_univ, iSup_pos, iSup_const, add_zero] using h

/-- The child transfer bound with explicit moment and block-shift budgets. -/
theorem exists_badError_child_split_of_budgets (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (qstar : ℝ) :
    ∃ Cfr Cmom γ₀ : ℝ, 1 ≤ Cfr ∧ 1 ≤ Cmom ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h,
      (∀ (r : ℝ) (ω : ℤ → ShellField d),
        ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
            (childWindow h w z) w.scale ω) ≤
          canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
            (childWindow h w z) w.scale .cor (1 / 32) r ω) ∧
      ∀ i : ℤ, w.scale - h ≤ i → i < w.scale →
      ∃ u G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ (r : ℝ) (ω : ℤ → ShellField d),
          ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
              (childWindow h w z) i ω) ≤
            u ω + G ω * canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl (1 / 32) r ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          (3 * m) * (Cmom * γ) ≤ 1 → Real.sqrt (p * γ) * h ≤ 1 →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * h * Real.sqrt (p * γ)) ∧
            eLpNorm G (ENNReal.ofReal m) M.P.toMeasure ≤ ENNReal.ofReal Cfr := by
  obtain ⟨Cd, hCd, hdet⟩ := exists_homogErrorS_subtracted_le d hd
  obtain ⟨C0, Cψ, Cθ, γp, hC0, hCψ, hCθ, hγp, hpt⟩ := exists_transferBad_pointwise d hd cstar hcstar
  obtain ⟨Ch, γh, hCh, hγh, hhom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨Cσ, γσ, -, hγσ, hsig⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨Cs, hCs, hsS⟩ := eLpNorm_transferShellSum_le d
  set Q := max qstar 1 with hQ
  have hQ1 : 1 ≤ Q := le_max_right _ _
  have h32 : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨γ1, hγ1, hsmall⟩ := exists_transferB_small hκ one_pos Q h32 hCθ (rhoC d + 3)
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
  set b := (Real.sqrt cstar)⁻¹ with hb
  have hb0 : 0 ≤ b := inv_nonneg.2 (Real.sqrt_nonneg _)
  set Ks := Cs * Real.sqrt (24 * Q) with hKs
  have hKs0 : 0 ≤ Ks := by positivity
  set K := 32 * Ch * Real.sqrt (24 * Q) + 8 * b * Ks with hK
  have hK0 : 0 ≤ K := by positivity
  set Kf := Cd * ((1 + K) ^ 2 * K) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  set Kε := Cθ + 2 * Cψ * Ks with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  set γ₀ := min (min (min γp γh) (min γσ γ1)) (1 / 256) with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (lt_min hγp hγh.1) (lt_min hγσ hγ1))
    (by norm_num)
  have hγ₀256 : γ₀ ≤ 1 / 256 := min_le_right _ _
  refine ⟨max 1 (max (C0 * (Kf + Kε)) (C0 * (1 + Kε))), Ch, γ₀, le_max_left _ _, hCh,
    ⟨hγ₀0, hγ₀256⟩, ?_⟩
  intro γ p hγ hγle hp M hM hrot h hh w cW hcW z hz
  have hγ256 : γ ≤ 1 / 256 := hγle.trans hγ₀256
  have hγp' : γ ≤ γp :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγh' : γ ≤ γh :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγσ' : γ ≤ γσ :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ1' : γ ≤ γ1 :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hM' := hM
  obtain ⟨hMγ, hMc, hPR⟩ := hM'
  obtain ⟨h1h, -, hγsq, -, h3γ, hh3, -, -, hlog⟩ := hsmall γ hγ hγ1' hγ256 h hh
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have h1h' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1h
  set μ := M.P.toMeasure with hμ
  set σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ) with hσdef
  have hσ : ∀ l, 0 < σ l := fun l ↦ (Annealed.sigmaBar M l).2
  set v := childWindow h w z with hv
  have hvs : v.scale = w.scale - h := rfl
  have hvh : v.scale + (h : ℤ) = w.scale := sub_add_cancel _ _
  have hvw : v.scale ≤ w.scale := by rw [hvs]; omega
  refine ⟨fun r ω ↦ ?_, fun i hvi hil ↦ ?_⟩
  · rw [← hvh]
    exact badError_top_le_canonicalError M.nu_pos M.gamma v (hσ _) h _ r ω
  rw [← hvs] at hvi
  -- the variables
  set Qc := rotCube (v.rot : Mat d) v.centre i with hQc
  set S : (ℤ → ShellField d) → ℝ := fun ω ↦
    transferShellSum M.gamma v.scale w.scale v.bigCube ω with hS
  set SQ : (ℤ → ShellField d) → ℝ := fun ω ↦
    transferShellSum M.gamma i w.scale Qc ω with hSQ
  set ε : (ℤ → ShellField d) → ℝ := fun ω ↦
    Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma * (S ω + SQ ω) with hε
  set far : (ℤ → ShellField d) → ℝ≥0∞ := transferBadFar M.nu (σ i) v i w.scale with hfar
  set uR : (ℤ → ShellField d) → ℝ := fun ω ↦ C0 * ((far ω).toReal + ε ω) with huR
  set GR : (ℤ → ShellField d) → ℝ := fun ω ↦ C0 * (1 + ε ω) with hGR
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω ↦ transferShellSum_nonneg _ _ _ _ _
  have hSQ0 : ∀ ω, 0 ≤ SQ ω := fun ω ↦ transferShellSum_nonneg _ _ _ _ _
  have hϑ0 : 0 ≤ Cθ * (M.gamma * (h : ℝ) ^ 2) :=
    mul_nonneg hCθ.le (mul_nonneg M.shellPrefix.gamma_pos.le (sq_nonneg _))
  have hP0 : 0 ≤ Cψ * Real.sqrt M.gamma := mul_nonneg hCψ.le (Real.sqrt_nonneg _)
  have hε0 : ∀ ω, 0 ≤ ε ω := fun ω ↦
    add_nonneg hϑ0 (mul_nonneg hP0 (add_nonneg (hS0 ω) (hSQ0 ω)))
  have huR0 : ∀ ω, 0 ≤ uR ω := fun ω ↦
    mul_nonneg hC0.le (add_nonneg ENNReal.toReal_nonneg (hε0 ω))
  have hGR0 : ∀ ω, 0 ≤ GR ω := fun ω ↦ mul_nonneg hC0.le (add_nonneg zero_le_one (hε0 ω))
  have hpoint : ∀ (r : ℝ) (ω : ℤ → ShellField d),
      far ω ≤ ENNReal.ofReal (badError M.nu σ h v i ω) ∧
        ENNReal.ofReal (badError M.nu σ h v i ω) ≤ ENNReal.ofReal (uR ω) +
          ENNReal.ofReal (GR ω) *
            canonicalError M.nu M.gamma σ v w.scale .pl (1 / 32) r ω := fun r ω ↦ by
    have := hpt M hMc (hMγ.symm ▸ hγp') h h1h (hMγ.symm ▸ hlog) (hMγ.symm ▸ h3γ) v i hvi
      (hvh.symm ▸ hil) r ω
    rw [hvh] at this
    exact this
  -- measurability
  have htree := treeWindow_child_sigma M hPR (n := 0) (r := 0) (V := w) (cV := cW) hcW .root
    hh3 hz
  have hΩ : v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) := htree.2.2.1.trans htree.2.2.2.1
  have hQd := rotCube_isDomain v.rot.2 v.centre i
  have hQw : Qc ⊆ w.carrier := rotCube_child_subset hz (Or.inl (by omega))
  have hQU : closure Qc ⊆ w.nbhd (rhoC d + 3) :=
    ((closure_mono hQw).trans (closure_carrier_subset_nbhd_one w)).trans htree.2.2.2.1
  have hGvU : v.bigCube ⊆ w.nbhd (rhoC d + 3) :=
    (subset_closure.trans v.closure_bigCube_subset).trans hΩ
  have hSv : Measurable[outsideSigma M v] S :=
    @measurable_transferShellSum_of_eval d _ (outsideSigma M v) M.gamma v.scale w.scale
      v.bigCube Set.univ isOpen_univ (Set.subset_univ _) id fun k hk x _ a b ↦
        measurable_shell_outsideSigma M v (Finset.mem_Ioc.1 hk).1 x a b
  have hSQv : Measurable[outsideSigma M v] SQ :=
    @measurable_transferShellSum_of_eval d _ (outsideSigma M v) M.gamma i w.scale
      Qc Set.univ isOpen_univ (Set.subset_univ _) id fun k hk x _ a b ↦
        measurable_shell_outsideSigma M v (hvi.trans_lt (Finset.mem_Ioc.1 hk).1) x a b
  have hSL : Measurable[localSigma M w cW] S :=
    @measurable_transferShellSum_of_eval d _ (localSigma M w cW) M.gamma v.scale w.scale
      v.bigCube _ (rootNear_isOpen_nbhd w _) hGvU id fun k hk x hx a b ↦
        measurable_shell_sigmaLE M ((Finset.mem_Ioc.1 hk).2.trans hcW) hx a b
  have hSQL : Measurable[localSigma M w cW] SQ :=
    @measurable_transferShellSum_of_eval d _ (localSigma M w cW) M.gamma i w.scale
      Qc _ (rootNear_isOpen_nbhd w _) (subset_closure.trans hQU) id fun k hk x hx a b ↦
        measurable_shell_sigmaLE M ((Finset.mem_Ioc.1 hk).2.trans hcW) hx a b
  have hsubQ : ∀ k ≤ i, ∀ Q' ∈ triadicSubcubes (v.rot : Mat d) v.centre i k,
      closure Q' ⊆ closure Qc := fun k hk Q' hQ' ↦
    closure_mono (subset_of_mem_triadicSubcubes hk hQ')
  have hfarU : Measurable[outsideSigma M v] far :=
    @transferB_measurable_badFar d _ (outsideSigma M v) M.nu (σ i) M.nu_pos (hσ _) v i w.scale
      (fun k _ Q' hQ' hdis x hx a b ↦ by
        have hopen : IsOpen Q' := by
          obtain ⟨n, -, rfl⟩ := hQ'
          exact (rotCube_isDomain v.rot.2 _ _).1
        exact measurable_coeffField_closure_outsideSigma M M.nu v w.scale hopen hdis hx a b)
      fun a b ↦ measurable_volumeAverage_shellBand_outsideSigma M v hvi hil.le
        hQd.1.measurableSet hQd.2.1 a b
  have hcoeff : ∀ n ≤ w.scale, ∀ x ∈ closure Qc, ∀ a b,
      Measurable[localSigma M w cW] fun ω ↦ coeffField M.nu n ω x a b := fun n hn x hx a b ↦
    measurable_coeffField_sigmaLE M M.nu (hn.trans hcW) (hQU hx) a b
  have hHL : ∀ a b, Measurable[localSigma M w cW] fun ω ↦
      volumeAverageMat Qc (shellBand ω i w.scale) a b := fun a b ↦ by
    have e : ∀ (ω : ℤ → ShellField d) (y : Vec d), shellBand ω i w.scale y =
        (coeffField M.nu w.scale ω y - coeffField M.nu i ω y : Mat d) := fun ω y ↦ by
      rw [coeffField_eq_add_shellBand M.nu ω i w.scale y, add_sub_cancel_left]
    refine @measurable_volumeAverage_of_continuous d (ℤ → ShellField d) (localSigma M w cW) Qc
      hQd.1.measurableSet hQd.2.1.measure_lt_top.ne
      (fun ω y ↦ shellBand ω i w.scale y a b) (fun ω ↦ ?_) fun y hy ↦ ?_
    · simp only [e]
      exact ((continuous_coeffField M.nu w.scale ω).sub
        (continuous_coeffField M.nu i ω)).matrix_elem a b
    · simp only [e, Matrix.sub_apply]
      exact (hcoeff _ le_rfl y (subset_closure hy) a b).sub
        (hcoeff _ hil.le y (subset_closure hy) a b)
  have hfarL : Measurable[localSigma M w cW] far :=
    @transferB_measurable_badFar d _ (localSigma M w cW) M.nu (σ i) M.nu_pos (hσ _) v i w.scale
      (fun k hk Q' hQ' _ x hx a b ↦ hcoeff _ le_rfl x (hsubQ k hk Q' hQ' hx) a b) hHL
  have hmeas : ∀ mΩ : MeasurableSpace (ℤ → ShellField d), Measurable[mΩ] S → Measurable[mΩ] SQ →
      Measurable[mΩ] far → Measurable[mΩ] uR ∧ Measurable[mΩ] GR := by
    intro mΩ h1 h2 h3
    have hε' : Measurable ε := ((h1.add h2).const_mul _).const_add _
    exact ⟨(h3.ennreal_toReal.add hε').const_mul C0, (hε'.const_add 1).const_mul C0⟩
  have hmU := hmeas (outsideSigma M v) hSv hSQv hfarU
  have hmL := hmeas (localSigma M w cW) hSL hSQL hfarL
  refine ⟨fun ω ↦ ENNReal.ofReal (uR ω), fun ω ↦ ENNReal.ofReal (GR ω),
    transferB_measurable_inf hmU.1.ennreal_ofReal hmL.1.ennreal_ofReal,
    transferB_measurable_inf hmU.2.ennreal_ofReal hmL.2.ennreal_ofReal,
    fun r ω ↦ (hpoint r ω).2, fun m hm hmp hmom hshift ↦ ?_⟩
  -- the exponents
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hm1 : 1 ≤ ENNReal.ofReal m := ENNReal.one_le_ofReal.2 hm
  have hmQ : 3 * m ≤ 24 * Q * p := by
    have := mul_le_mul_of_nonneg_right (le_max_left qstar 1) hp0.le
    rw [← hQ] at this
    linarith only [hmp, this]
  have h3m : 1 ≤ 3 * m := by linarith only [hm]
  have hq0 : ENNReal.ofReal (3 * m) ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le h3m)).ne'
  have hqt : (ENNReal.ofReal (3 * m)).toReal = 3 * m := ENNReal.toReal_ofReal (by positivity)
  have hqB : 3 * m ≤ (Ch * γ)⁻¹ := by
    rwa [← one_div, le_div_iff₀ (mul_pos hCh0 hγ)]
  have hsqrt : ∀ q : ℝ, q ≤ 3 * m → Real.sqrt q ≤ Real.sqrt (24 * Q) * Real.sqrt p :=
    fun q hq ↦ by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hq.trans hmQ)
  -- the parameters
  set Y := Real.sqrt (p * γ) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hYY : Y = Real.sqrt p * Real.sqrt γ := Real.sqrt_mul hp0.le _
  have hsγY : Real.sqrt γ ≤ Y := by
    rw [hYY]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_sqrt.2 hp)
  have hYh : Y * h ≤ 1 := hshift
  have hMsγ : Real.sqrt M.gamma = Real.sqrt γ := by rw [hMγ]
  -- the norms of the shell sums
  have hlc : (w.scale : ℝ) - (v.scale : ℝ) = (h : ℝ) := by
    rw [hvs]
    push_cast
    ring
  have hSn' := hsS M (v.rot : Mat d) v.rot.2 v.centre (v.scale + cG d) v.scale w.scale
    (by omega) hvw m hm
  have hSQn' := fun (q : ℝ) (hq : 1 ≤ q) ↦
    hsS M (v.rot : Mat d) v.rot.2 v.centre i i w.scale (by omega) hil.le q hq
  have hSm : AEStronglyMeasurable S μ := hSn'.1
  have hSQm : AEStronglyMeasurable SQ μ := (hSQn' m hm).1
  have hSn : eLpNorm S (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (Ks * h * Real.sqrt p) := by
    refine hSn'.2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlc, hKs]
    exact (mul_le_mul_of_nonneg_left (hsqrt m (by linarith only [hm]))
      (mul_nonneg hCs.le hh0)).trans_eq (by ring)
  have hSQn : ∀ q : ℝ, 1 ≤ q → q ≤ 3 * m →
      eLpNorm SQ (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Ks * h * Real.sqrt p) := by
    intro q hq hqm
    refine (hSQn' q hq).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hli : (w.scale : ℝ) - (i : ℝ) ≤ (h : ℝ) :=
      (sub_le_sub_left (Int.cast_le.2 hvi) _).trans_eq hlc
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hli hCs.le) (hsqrt q hqm)
      (Real.sqrt_nonneg _) (mul_nonneg hCs.le hh0)).trans_eq ?_
    rw [hKs]
    ring
  -- the norm of `ε`
  have hεm : AEStronglyMeasurable ε μ :=
    (((hSm.aemeasurable.add hSQm.aemeasurable).const_mul _).const_add _).aestronglyMeasurable
  have hεn : eLpNorm ε (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (Kε * (Y * h)) := by
    have e : ε = fun ω ↦ Cθ * (M.gamma * (h : ℝ) ^ 2) +
        Cψ * Real.sqrt M.gamma * (0 + S ω + SQ ω) := funext fun ω ↦ by rw [zero_add]
    rw [e]
    refine (transferB_eLpNorm_affine hϑ0 hP0 le_rfl (by positivity) (by positivity) hm1 hSn
      (hSQn m hm (by linarith only [hm]))).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Cθ * (M.gamma * (h : ℝ) ^ 2) ≤ Cθ * (Y * h) :=
      mul_le_mul_of_nonneg_left ((hMγ.symm ▸ hγsq.trans hsγY).trans
        (le_mul_of_one_le_right hY0 h1h')) hCθ.le
    have h2 : Cψ * Real.sqrt M.gamma * (0 + Ks * h * Real.sqrt p + Ks * h * Real.sqrt p) =
        2 * Cψ * Ks * (Y * h) := by
      rw [hMsγ, hYY]
      ring
    rw [h2, hKε]
    linear_combination h1
  -- the norm of `F_Q`
  set E : (ℤ → ShellField d) → ℝ := fun ω ↦
    homogErrorS (1 / 32) (v.rot : Mat d) v.centre i (coeffField M.nu i ω).toFun (σ i) with hE
  have hEm : AEStronglyMeasurable E μ :=
    (transferMeasurable_error M.nu_pos v.rot.2 v.centre i h32 (hσ i)).aestronglyMeasurable
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω ↦ homogErrorS_nonneg h32 ..
  have hEn : eLpNorm E (ENNReal.ofReal (3 * m)) μ ≤
      ENNReal.ofReal (32 * Ch * Real.sqrt (24 * Q) * (Y * h)) := by
    have hsI : (1 / 32 : ℝ) ∈ Set.Icc (8 * γ) 1 :=
      ⟨by linarith only [hγ256], by norm_num⟩
    have h1 := (hhom γ M hM hrot hγh' i (1 / 32) hsI (v.rot : Mat d) v.rot.2 v.centre).2 (3 * m)
      h3m hqB
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hEm, hqt, eLpNorm'_eq_lintegral_enorm]
    simp only [Real.enorm_of_nonneg (hE0 _)]
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity : (3 * m : ℝ) ≠ 0),
      ENNReal.rpow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * m),
      show (1 / 32 : ℝ)⁻¹ = 32 by norm_num]
    calc Ch * 32 * (Real.sqrt (3 * m) * Real.sqrt γ)
        ≤ Ch * 32 * (Real.sqrt (24 * Q) * Real.sqrt p * Real.sqrt γ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsqrt _ le_rfl)
            (Real.sqrt_nonneg _)) (by positivity)
      _ = 32 * Ch * Real.sqrt (24 * Q) * Y := by rw [hYY]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hY0 h1h') (by positivity)
  set β : ℝ := (σ i)⁻¹ * (2 * (3 : ℝ) ^ (M.gamma * (w.scale : ℝ))) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (inv_nonneg.2 (hσ i).le)
    (mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_three _))
  have hβle : β ≤ 8 * b * Real.sqrt γ := by
    have h1 : (σ i)⁻¹ * (3 : ℝ) ^ (M.gamma * (i : ℝ)) ≤ 2 * b * Real.sqrt M.gamma :=
      (hsig M hMc (hMγ.symm ▸ hγσ') i w.scale hil.le).1
    have h2 : (3 : ℝ) ^ (M.gamma * (w.scale : ℝ)) ≤ 2 * (3 : ℝ) ^ (M.gamma * (i : ℝ)) := by
      have e : (3 : ℝ) ^ (M.gamma * (w.scale : ℝ)) =
          (3 : ℝ) ^ (M.gamma * ((w.scale : ℝ) - i)) * (3 : ℝ) ^ (M.gamma * (i : ℝ)) := by
        rw [← Real.rpow_add three_pos]
        ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_three _)
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
        ((sub_le_sub_left (Int.cast_le.2 hvi) _).trans_eq hlc)
        M.shellPrefix.gamma_pos.le)).trans (hMγ.symm ▸ h3γ)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hσ i).le)
    rw [hMsγ] at h1
    rw [hβ]
    linear_combination (2 : ℝ) * h3 + (4 : ℝ) * h1
  set T : (ℤ → ShellField d) → ℝ := fun ω ↦ E ω + β * SQ ω with hT
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω ↦ add_nonneg (hE0 ω) (mul_nonneg hβ0 (hSQ0 ω))
  have hBm : AEStronglyMeasurable (fun ω ↦ β * SQ ω) μ :=
    (hSQm.aemeasurable.const_mul β).aestronglyMeasurable
  have hTm : AEStronglyMeasurable T μ := hEm.add hBm
  have hTn : eLpNorm T (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal (K * (Y * h)) := by
    have hBn : eLpNorm (fun ω ↦ β * SQ ω) (ENNReal.ofReal (3 * m)) μ ≤
        ENNReal.ofReal (8 * b * Ks * (Y * h)) := by
      have e : (fun ω ↦ β * SQ ω) = β • SQ := rfl
      rw [e]
      refine eLpNorm_const_smul_le.trans ?_
      rw [Real.enorm_of_nonneg hβ0]
      refine (mul_le_mul_right (hSQn _ h3m le_rfl) _).trans ?_
      rw [← ENNReal.ofReal_mul hβ0]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right hβle (by positivity)).trans_eq ?_
      rw [hYY]
      ring
    have e : T = E + fun ω ↦ β * SQ ω := rfl
    rw [e, show K * (Y * h) = 32 * Ch * Real.sqrt (24 * Q) * (Y * h) + 8 * b * Ks * (Y * h) by
      rw [hK]; ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.2 h3m)).trans (add_le_add hEn hBn)
  have hfarm : AEStronglyMeasurable (fun ω ↦ (far ω).toReal) μ := by
    have h1 : Measurable[completedSigma M] far :=
      hfarL.mono (sigmaLE_le_completedSigma M _ _) le_rfl
    exact (NullMeasurable.aemeasurable (μ := μ) h1).ennreal_toReal.aestronglyMeasurable
  have hfarle : ∀ ω, (far ω).toReal ≤ Cd * ((1 + T ω) ^ 2 * T ω) := fun ω ↦ by
    have h0 : 0 ≤ badError M.nu σ h v i ω := by
      rw [badError_of_lt M.nu σ (hvh.symm ▸ hil)]
      exact homogErrorS_nonneg h32 ..
    refine (ENNReal.toReal_le_of_le_ofReal h0 (hpoint 0 ω).1).trans ?_
    have e1 : (fun y ↦ (coeffField M.nu w.scale ω y - coeffField M.nu i ω y : Mat d)) =
        shellBand ω i w.scale := funext fun y ↦ by
      rw [coeffField_eq_add_shellBand M.nu ω i w.scale y, add_sub_cancel_left]
    rw [badError_of_lt M.nu σ (hvh.symm ▸ hil), hvh, e1]
    have h1 := hdet M.nu M.nu_pos (σ i) M.gamma (hσ i) M.shellPrefix.gamma_pos.le i w.scale
      hil.le (v.rot : Mat d) v.rot.2 v.centre ω
    dsimp only at h1
    refine h1.trans_eq ?_
    simp only [hT, hE, hβ, hSQ, hQc]
    ring
  have hfarn : eLpNorm (fun ω ↦ (far ω).toReal) (ENNReal.ofReal m) μ ≤
      ENNReal.ofReal (Kf * (Y * h)) := by
    set g : (ℤ → ShellField d) → ℝ := fun ω ↦ (1 + T ω) ^ 2 * T ω with hg
    have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ mul_nonneg (sq_nonneg _) (hT0 ω)
    have h1 : ∀ ω, ‖(far ω).toReal‖ₑ ≤ ‖(Cd • g) ω‖ₑ := fun ω ↦ by
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, Pi.smul_apply, smul_eq_mul,
        Real.enorm_of_nonneg (mul_nonneg hCd.le (hg0 ω))]
      exact ENNReal.ofReal_le_ofReal (hfarle ω)
    refine (eLpNorm_mono_enorm_ae hfarm (Filter.Eventually.of_forall h1)).trans
      (eLpNorm_const_smul_le.trans ?_)
    have ha0 : 0 ≤ K * (Y * h) := mul_nonneg hK0 (mul_nonneg hY0 hh0)
    refine (mul_le_mul_right (transferHolder hTm hT0 hm ha0 hTn) _).trans ?_
    rw [Real.enorm_of_nonneg hCd.le, ← ENNReal.ofReal_mul hCd.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 + K * (Y * h)) ^ 2 ≤ (1 + K) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one ha0)
        (add_le_add le_rfl (mul_le_of_le_one_right hK0 hYh)) 2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ha0) hCd.le
    refine h3.trans_eq ?_
    rw [hKf]
    ring
  -- the conclusion
  have hae : ∀ (f : (ℤ → ShellField d) → ℝ), Measurable[localSigma M w cW] f → (∀ ω, 0 ≤ f ω) →
      eLpNorm (fun ω ↦ ENNReal.ofReal (f ω)) (ENNReal.ofReal m) μ ≤
        eLpNorm f (ENNReal.ofReal m) μ := fun f hf hf0 ↦ by
    have h1 : Measurable[completedSigma M] f :=
      hf.mono (sigmaLE_le_completedSigma M _ _) le_rfl
    refine eLpNorm_mono_enorm_ae (g := f)
      (NullMeasurable.aemeasurable (μ := μ) h1).ennreal_ofReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [enorm_eq_self, Real.enorm_of_nonneg (hf0 ω)]
  constructor
  · refine (hae uR hmL.1 huR0).trans ?_
    have e : uR = C0 • ((fun ω ↦ (far ω).toReal) + ε) := rfl
    have h1 : eLpNorm uR (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (C0 * (Kf * (Y * h) + Kε * (Y * h))) := by
      rw [e, ENNReal.ofReal_mul hC0.le, ← Real.enorm_of_nonneg hC0.le]
      refine eLpNorm_const_smul_le.trans (mul_le_mul_right ?_ _)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (eLpNorm_add_le hm1).trans (add_le_add hfarn hεn)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : C0 * (Kf + Kε) ≤ max 1 (max (C0 * (Kf + Kε)) (C0 * (1 + Kε))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hh0 hY0)
    linear_combination h3
  · refine (hae GR hmL.2 hGR0).trans ?_
    have e : GR = C0 • ((fun _ ↦ (1 : ℝ)) + ε) := rfl
    have h1 : eLpNorm GR (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C0 * (1 + Kε * (Y * h))) := by
      rw [e, ENNReal.ofReal_mul hC0.le, ← Real.enorm_of_nonneg hC0.le]
      refine eLpNorm_const_smul_le.trans (mul_le_mul_right ?_ _)
      rw [ENNReal.ofReal_add zero_le_one (by positivity)]
      refine (eLpNorm_add_le hm1).trans (add_le_add ?_ hεn)
      refine (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ ↦ norm_one.le)).trans_eq ?_
      rw [measure_univ, ENNReal.one_rpow, one_mul]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : C0 * (1 + Kε) ≤ max 1 (max (C0 * (Kf + Kε)) (C0 * (1 + Kε))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC0.le) h2
    exact mul_le_of_le_one_right hKε0 hYh

/-- **AZ `l.wt.transfer`(c)** (`08:402`). The child is `v = childWindow h w z`, with the cutoff
`l = w.scale`; both inequalities hold for every radius `𝔯`, in particular for `𝔯_*`, and `u_i`,
`G_i` do not depend on it. -/
theorem exists_badError_child_split_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → 0 < γ → γ ≤ γ₀ → 1 ≤ p →
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h,
      (∀ (r : ℝ) (ω : ℤ → ShellField d),
        ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
            (childWindow h w z) w.scale ω) ≤
          canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
            (childWindow h w z) w.scale .cor (1 / 32) r ω) ∧
      ∀ i : ℤ, w.scale - h ≤ i → i < w.scale →
      ∃ u G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ (r : ℝ) (ω : ℤ → ShellField d),
          ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
              (childWindow h w z) i ω) ≤
            u ω + G ω * canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl (1 / 32) r ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * h * Real.sqrt (p * γ)) ∧
            eLpNorm G (ENNReal.ofReal m) M.P.toMeasure ≤ ENNReal.ofReal Cfr := by
  obtain ⟨Cfr, Cmom, γ₀, hCfr, hCmom, hγ₀, H⟩ :=
    exists_badError_child_split_of_budgets d hd cstar hcstar κ hκ qstar
  let D := 24 * max qstar 1 * Cmom
  have hD : 0 < D := by
    have := le_max_right qstar (1 : ℝ)
    dsimp only [D]
    positivity
  obtain ⟨γ₁, hγ₁, hbudget⟩ := exists_transfer_budget_threshold hκ hD hγ₀
  refine ⟨Cfr, γ₁, hCfr, hγ₁, ?_⟩
  intro c γ p hc hγ hγle hp hpc M hM hrot h hh w cW hcW z hz
  obtain ⟨hle, hbud⟩ := hbudget hc ⟨hγ, hγle, hp, hpc⟩
  obtain ⟨hDγ, hshift⟩ := hbud hh
  obtain ⟨hAt, hsplit⟩ := H γ p hγ hle hp M hM hrot h hh w cW hcW z hz
  refine ⟨hAt, fun i hi hi' ↦ ?_⟩
  obtain ⟨u, G, hu, hG, hdom, hnorm⟩ := hsplit i hi hi'
  refine ⟨u, G, hu, hG, hdom, fun m hm hmp ↦ hnorm m hm hmp ?_ hshift⟩
  calc
    _ ≤ (8 * max qstar 1 * p) * (3 * (Cmom * γ)) := by
      rw [mul_comm (3 : ℝ) m, mul_assoc]
      gcongr
      exact hmp.trans (by gcongr; exact le_max_left _ _)
    _ = D * (p * γ) := by dsimp only [D]; ring
    _ ≤ 1 := hDγ

/-- **AZ `l.wt.transfer`(c)** (`08:402`). The child is `v = childWindow h w z`, with the cutoff
`l = w.scale`; both inequalities hold for every radius `𝔯`, in particular for `𝔯_*`, and `u_i`,
`G_i` do not depend on it. -/
theorem exists_badError_child_split (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h,
      (∀ (r : ℝ) (ω : ℤ → ShellField d),
        ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
            (childWindow h w z) w.scale ω) ≤
          canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
            (childWindow h w z) w.scale .cor (1 / 32) r ω) ∧
      ∀ i : ℤ, w.scale - h ≤ i → i < w.scale →
      ∃ u G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] u ∧
        Measurable[outsideSigma M (childWindow h w z) ⊓ localSigma M w cW] G ∧
        (∀ (r : ℝ) (ω : ℤ → ShellField d),
          ENNReal.ofReal (badError M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) h
              (childWindow h w z) i ω) ≤
            u ω + G ω * canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ))
              (childWindow h w z) w.scale .pl (1 / 32) r ω) ∧
        ∀ m : ℝ, 1 ≤ m → m ≤ 8 * qstar * p →
          eLpNorm u (ENNReal.ofReal m) M.P.toMeasure ≤
              ENNReal.ofReal (Cfr * h * Real.sqrt (p * γ)) ∧
            eLpNorm G (ENNReal.ofReal m) M.P.toMeasure ≤ ENNReal.ofReal Cfr := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_badError_child_split_of_one_le d hd cstar hcstar κ hκ qstar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun c γ p hc h ↦
    H c γ p hc h.1 h.2.1 (one_le_two.trans h.2.2.1) h.2.2.2⟩

end AnomalousScaling.Weighted
