module

public import QuenchedIntermittency.Flat.Analytic.Main.ConcreteResponse
public import QuenchedIntermittency.Flat.Analytic.Main.ZMoment
public import QuenchedIntermittency.Ext.Flat.Quotient
public import IntermittentField.Inviscid.Balance.Event.Defs
import QuenchedIntermittency.Flat.Analytic.Main.Inviscid
import QuenchedIntermittency.Flat.Analytic.Step1.Common
import QuenchedIntermittency.Flat.Analytic.Step1.DenseTests
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Inviscid.Balance.Rigid.Unif
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Inviscid.PreA.MomentsE

/-! # Proposition 9.2: analytic dependence on the top shells -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

theorem qiflatE_affine_little {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {α A : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (i : Fin d)
    {v : Vec d → ℝ}
    (hva : v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ivlim_sol 0 (basisVec i) ω ν)
    (hvz : ∀ x ∈ frontier (cube (0 : Vec d) 0), v x = vecDot (basisVec i) x)
    (hv : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |v x - v y| ≤ A * euclideanDist x y ^ α) :
    ∃ u : qiLittleHolder d, (fun x ↦ u (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      ivlim_sol 0 (basisVec i) ω ν ∧
      (∀ x, |u x| ≤ A + 1 / 2) ∧ (∀ x y, |u x - u y| ≤ (A * d) * dist x y ^ α) := by
  have hxD (x : qiholder_Dbar d) : (x : Vec d) ∈ closure (cube (0 : Vec d) 0) := by
    rw [qiflatS1_closure_cube]; exact x.2
  have hsup (x : qiholder_Dbar d) : |v x| ≤ A + 1 / 2 := by
    obtain ⟨y, hy, hxy⟩ := qiflatS1_exists_boundary (hxD x)
    have hfr : y ∈ frontier (cube (0 : Vec d) 0) := by
      rwa [frontier, (cube_isDomain (0 : Vec d) 0).1.interior_eq]
    have hy' := hy.1
    rw [qiflatS1_closure_cube, mem_closedBall_zero_iff] at hy'
    have hnorm : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
    have hcoord : |v y| ≤ 1 / 2 := by
      rw [hvz y hfr, vecDot_basisVec_left]
      exact hnorm.trans hy'
    calc
      |v x| ≤ |v x - v y| + |v y| := by simpa only [sub_add_cancel] using abs_add_le (v x - v y) (v y)
      _ ≤ A * euclideanDist x y ^ α + 1 / 2 := add_le_add (hv x (hxD x) y hy.1) hcoord
      _ ≤ A + 1 / 2 := add_le_add (mul_le_of_le_one_right hA
        (Real.rpow_le_one (euclideanDist_nonneg _ _) hxy (by linarith : 0 ≤ α))) le_rfl
  have hhol (x y : qiholder_Dbar d) : |v x - v y| ≤ (A * d) * dist x y ^ α := by
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    have hr : (d : ℝ) ^ α ≤ d :=
      (Real.rpow_le_rpow_of_exponent_le hd hα1).trans_eq (Real.rpow_one _)
    have he : euclideanDist (x : Vec d) (y : Vec d) ^ α ≤ ((d : ℝ) * dist x y) ^ α :=
      Real.rpow_le_rpow (euclideanDist_nonneg _ _) (qiflatS1_euclideanDist_le (x : Vec d) (y : Vec d))
        (by linarith : 0 ≤ α)
    rw [Real.mul_rpow (by positivity) dist_nonneg] at he
    have hpow : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
    have hxy := he.trans (mul_le_mul_of_nonneg_right hr hpow)
    have hval := hv (x : Vec d) (hxD x) (y : Vec d) (hxD y)
    rw [mul_assoc]
    exact hval.trans (mul_le_mul_of_nonneg_left hxy hA)
  have hhol0 : 0 ≤ A * (d : ℝ) := by positivity
  let u := qiholder_mkLittle hα (fun x : qiholder_Dbar d ↦ v x) hsup hhol0 hhol
  refine ⟨u, ?_, hsup, hhol⟩
  filter_upwards [hva, ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet] with x hx hxD'
  have hx' : x ∈ qiholder_Dbar d := by
    change x ∈ Metric.closedBall (0 : Vec d) (1 / 2)
    rw [← qiflatS1_closure_cube]; exact subset_closure hxD'
  change v (qiflatS1_clamp x) = _
  rwa [qiflatS1_clamp_of_mem hx']

private theorem qiflatE_proposition_inverse (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (C1 Creg varsigma γA : ℝ) (kC : ℕ), 2 ≤ C1 ∧ 1 ≤ Creg ∧ 11 ≤ kC ∧
      varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
      ∀ (S : Set (Fin d → qiLittleHolder d)), S.Countable →
        S ⊆ qiflatS1_ball d → qiflatS1_ball d ⊆ closure S →
        ∃ σ₀ : {v : ℝ // 0 < v},
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦
            (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ))
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 σ₀.1) ∧
          let ν := ivbalNu σ₀
          let hP := ivbridge_shellLaw M hM hc.1
          let α := ivpre_alpha Creg γ
          let Z := fun L n ↦ qiflatD_Z M hP (ν n) C1 α varsigma kC L S
          let Mlow := fun L ω ↦ liminf (fun n ↦ Z L n ω) atTop
          let D := cube (0 : Vec d) 0
          (∀ L, Measurable (Mlow L) ∧ (∀ n, Measurable (Z L n)) ∧
            (∀ n, (∫⁻ ω, Z L n ω ∂M.P.toMeasure) ≤ B) ∧ (∫⁻ ω, Mlow L ω ∂M.P.toMeasure) ≤ B) ∧
          ∀ᵐ ω ∂M.P.toMeasure, (∀ L, Mlow L ω < ⊤) ∧
            ∀ (L : ℕ) (lam : ℝ) (j : ℕ → ℕ), Mlow L ω < ENNReal.ofReal lam →
              StrictMono j → (∀ k, Z L (j k) ω ≤ ENNReal.ofReal lam) →
              ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Φ : SkewC2 d → Fin d → qiLittleHolder d)
                (w : ℕ → SkewC2 d → Fin d → qiLittleHolder d),
                IsRealAnalytic Φ ∧
                (∀ k h, let a := fun x ↦ coeffField (ν (j (φ k))).1 0 ω x + (extendCube h.1.1 x : Mat d)
                  ∃ ha : IsUniformlyElliptic D a, ∀ i,
                    (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
                      TwoLevel.solutionFun D (cube_isDomain 0 0) a ha (basisVec i) 0) ∧
                (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ h i))) ∧
                (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
                  (∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
                  ∀ i {U : Vec d → ℝ}, IsInviscidLimit 0 (basisVec i) ω' U →
                    ∀ x : qiholder_Dbar d, Φ h i x = U x) ∧
                (∑ i, eLpNorm (fun x ↦ Φ (-topShellSum L ω) i (qiflatS1_clamp x) - x i) 2
                  (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ)))) ∧
                ∃ (R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) (u₀ : Fin d → qiLittleHolder d),
                  (∀ h, IsUnit (1 - qiflatA_T R₀ h)) ∧
                  ∀ h i, Φ h i = Ring.inverse (1 - qiflatA_T R₀ h) (u₀ i) := by
  obtain ⟨C1, K, kC, CtR, hC1, hK, hkC, hCtR, HR⟩ := qiflatE_common_regular d hd cstar hc.1
  obtain ⟨varsigma, hv, CtM, hCtM, HM⟩ := qiflatD_Z_moment d cstar hc.1 C1 hC1 kC hkC
  obtain ⟨CtA, _, HA⟩ := ivpre_moments_E d cstar hc.1 C1 hC1 kC hkC
  let Creg := max CtR (max CtM CtA)
  have hCr : 1 ≤ Creg := hCtR.trans (le_max_left _ _)
  obtain ⟨γR, hγR, _, HR⟩ := HR Creg (le_max_left _ _)
  obtain ⟨γM, hγM, HM⟩ := HM Creg ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨γσ, hγσ, Hσ⟩ := ivbridge_sigmaBar_bounds d hd cstar hc.1
  obtain ⟨γI, hγI, HI⟩ := existsUnique_isInviscidLimit d hd cstar hc
  obtain ⟨γF, hγF, HF⟩ := qiflatD_exists_concrete_response_with_inverse d hd cstar hc.1
  obtain ⟨γA, hγA, _, _, hA⟩ := HA Creg ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C1, Creg, varsigma, min γM (min γR (min γσ (min γI (min γF γA)))),
    kC, hC1, hCr, hkC, hv, lt_min hγM (lt_min hγR (lt_min hγσ (lt_min hγI (lt_min hγF hγA)))), ?_⟩
  intro γ hγ hsmall
  have hsmall' := hsmall.trans (min_le_right _ _)
  have hsmall'' := hsmall'.trans (min_le_right _ _)
  have hsmall''' := hsmall''.trans (min_le_right _ _)
  have hsI := hsmall'''.trans (min_le_right _ _)
  have hsA := hsI.trans (min_le_right _ _)
  obtain ⟨B, hB, HB⟩ := HM γ hγ (hsmall.trans (min_le_left _ _))
  refine ⟨B, hB, fun M hM hrot S hSc hS hdense ↦ ?_⟩
  obtain ⟨s₀, hs₀, hσ⟩ := Hσ γ hγ (hsmall''.trans (min_le_left _ _)) M hM
  let σ₀ : {v : ℝ // 0 < v} := ⟨s₀ 0, (hs₀ 0).1⟩
  refine ⟨σ₀, (hs₀ 0).2.1, ?_⟩
  intro ν hP α Z Mlow D
  have hα := (hA γ hγ hsA).1
  have hαlo : 1 / 2 < α := lt_of_lt_of_le (by norm_num) hα.1
  have hαhi : α ≤ 1 := hα.2.le
  have hm L := HB M hM hrot S hSc hS ν L
  have hmZ L n := qiflatD_measurable_Z M hP (ν n) C1 α varsigma kC L hSc
  refine ⟨fun L ↦ ⟨(hm L).1, hmZ L, (hm L).2⟩, ?_⟩
  have hFin : ∀ᵐ ω ∂M.P.toMeasure, ∀ L, Mlow L ω < ⊤ :=
    ae_all_iff.2 fun L ↦ ae_lt_top (hm L).1 ((hm L).2.2.trans_lt hB).ne
  obtain ⟨hregm, hreg, _⟩ := ivbridge_regEvent_properties M hM hc.1
  have hTail : ∀ᵐ ω ∂M.P.toMeasure, Cutoff.LowerTailGood ω := by
    filter_upwards [(mem_ae_iff_prob_eq_one hregm).2 hreg] with ω hω
    exact SpontaneousStochasticity.Gauge.lowerTailGood_of_omegaReg M.shellPrefix.gamma_pos ⟨ω, hω⟩
  have hI := HI γ hγ (hsmall'''.trans (min_le_left _ _)) M hM hrot
  filter_upwards [ae_all_iff.2 (fun n ↦ HR γ hγ (hsmall'.trans (min_le_left _ _)) M hM (ν n)),
    hFin, hTail, hI] with ω hregω hfin hTail hInv
  refine ⟨hfin, fun L lam j hlam hj hZ ↦ ?_⟩
  have hlam0 := (ENNReal.ofReal_pos.1 (bot_le.trans_lt hlam)).le
  let v k := ν (j k)
  have hv0 : Tendsto v atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    (ivbal_nu_tendsto σ₀).comp hj.tendsto_atTop
  let s k := (Annealed.sigmaBar {M with nu := (v k).1, nu_pos := (v k).2} 0 : ℝ)
  let a k := coeffField (v k).1 0 ω
  let ha k := coeffField_isUniformlyElliptic (v k).2 0 ω (cube_isDomain 0 0).2.1
  let r k := (3 : ℝ) ^ ((1 - α) * (ivpre_X M hP (v k) C1 α kC ω : ℝ) / 2)
  have HZ k := qiflatD_Z_controls M hP (v k) C1 α varsigma kC L S ω (hZ k)
  have hr k : r k ≤ lam := (HZ k).2.2.1
  let smin := 1 / 2 * Real.sqrt (cstar / γ)
  have hsmin : 0 < smin := mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos hc.1 hγ))
  have hs k : smin ≤ s k := (hσ 0 (v k)).2.2.2.1
  obtain ⟨P, hP0, HP⟩ := qiflatS1_exists_bound (d := d)
  let C := K * lam * d * smin⁻¹ * (lam * d + P + d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hOps k : ∃ R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d,
      (∀ g x, |R g x| ≤ C * ‖g‖) ∧ (∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) ∧
      ∀ g, ∃ f, QIS1Rep (a k) (ha k) C α g f ∧ ∀ x : qiholder_Dbar d, R g x = f x := by
    have hsk : 0 < s k := hsmin.trans_le (hs k)
    have hE := (HZ k).2.1
    rw [qiflatS1_E_eq_ball_of_dense hS hdense] at hE
    have hle : K * r k * d * (s k)⁻¹ * (lam * d + P + d) ≤ C := by
      dsimp only [C]
      have hR : 0 ≤ r k := Real.rpow_nonneg (by norm_num) _
      have hi := inv_anti₀ hsmin (hs k)
      gcongr
      exact hr k
    apply qiflatS1_exists_clm hC hαlo
    intro g
    obtain ⟨f, hf, hfc, hfz, hfs, hfh⟩ := HP (S := qiflatS1_ball d) Subset.rfl
      hsk (ha k) (mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _)) (by linarith) hαhi
      hlam0 (hregω (j k)).1 hE g
    refine ⟨f, hf, hfc, hfz, fun x hx ↦ (hfs x hx).trans ?_, fun x hx y hy ↦ (hfh x hx y hy).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
  choose R hRsup hRhol hRrep using hOps
  let A (i : Fin d) := K * lam * vecNorm (basisVec i)
  have hAff k i : ∃ u : qiLittleHolder d,
      (fun x ↦ u (qiflatS1_clamp x)) =ᵐ[volume.restrict D] ivlim_sol 0 (basisVec i) ω (v k) ∧
      (∀ x, |u x| ≤ A i + 1 / 2) ∧ (∀ x y, |u x - u y| ≤ (A i * d) * dist x y ^ α) := by
    obtain ⟨f, _, hf, hfz, hfh⟩ := (hregω (j k)).2 (basisVec i)
    refine qiflatE_affine_little hαlo hαhi (mul_nonneg (mul_nonneg hK.le hlam0) (vecNorm_nonneg _)) i hf hfz
      (fun x hx y hy ↦ (hfh x hx y hy).trans ?_)
    change K * r k * vecNorm (basisVec i) * euclideanDist x y ^ α ≤ _
    have := vecNorm_nonneg (basisVec i)
    have := euclideanDist_nonneg x y
    gcongr
    exact hr k
  choose u hu hU hUhol using hAff
  have hlim (i : Fin d) : ∃ f, Tendsto (fun k ↦ u k i) atTop (𝓝 f) := by
    obtain ⟨U, hUlim, _⟩ := hInv 0 (basisVec i)
    obtain ⟨f, hf, _⟩ := qiflatC_exists_tendsto_inviscidLimit hUlim
      hv0 (fun k ↦ hu k i) hαlo (fun k ↦ hU k i) (fun k ↦ hUhol k i)
    exact ⟨f, hf⟩
  choose u₀ hu₀ using hlim
  obtain ⟨φ, hφ, Φ, w, hΦ, hw, hconv, hid, hrem, R₀, -, hunit, hformula⟩ :=
    HF γ hγ (hsI.trans (min_le_left _ _)) M hM ω v L lam varsigma C α
      hTail hlam0 hv0 (fun k ↦ (HZ k).1) (fun k ↦ (HZ k).2.2.2) hC hαlo R hRrep hRsup hRhol hu hu₀

  exact ⟨φ, hφ, Φ, w, hΦ, hw, hconv, hid, hrem, R₀, u₀, hunit, hformula⟩

/-- Proposition 9.2, with one set of depth parameters for the moment estimate and the
almost-sure analytic response. The same subsequence gives the Fredholm response
on the divergence quotient, including the shell-shift and affine-removal clauses. -/
theorem qiflatE_proposition_quotient (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (C1 Creg varsigma γA : ℝ) (kC : ℕ), 2 ≤ C1 ∧ 1 ≤ Creg ∧ 11 ≤ kC ∧
      varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
      ∀ (S : Set (Fin d → qiLittleHolder d)), S.Countable →
        S ⊆ qiflatS1_ball d → qiflatS1_ball d ⊆ closure S →
        ∃ σ₀ : {v : ℝ // 0 < v},
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦
            (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ))
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 σ₀.1) ∧
          let ν := ivbalNu σ₀
          let hP := ivbridge_shellLaw M hM hc.1
          let α := ivpre_alpha Creg γ
          let Z := fun L n ↦ qiflatD_Z M hP (ν n) C1 α varsigma kC L S
          let Mlow := fun L ω ↦ liminf (fun n ↦ Z L n ω) atTop
          let D := cube (0 : Vec d) 0
          (∀ L, Measurable (Mlow L) ∧ (∀ n, Measurable (Z L n)) ∧
            (∀ n, (∫⁻ ω, Z L n ω ∂M.P.toMeasure) ≤ B) ∧ (∫⁻ ω, Mlow L ω ∂M.P.toMeasure) ≤ B) ∧
          ∀ᵐ ω ∂M.P.toMeasure, (∀ L, Mlow L ω < ⊤) ∧
            ∀ (L : ℕ) (lam : ℝ) (j : ℕ → ℕ), Mlow L ω < ENNReal.ofReal lam →
              StrictMono j → (∀ k, Z L (j k) ω ≤ ENNReal.ofReal lam) →
              ∃ φ : ℕ → ℕ, StrictMono φ ∧
              ∃ (R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
                (u₀ : Fin d → qiLittleHolder d) (w : ℕ → SkewC2 d → Fin d → qiLittleHolder d),
                let π := (divergenceKernel d).mkQL
                let Ψ := fun β : DivergenceQuotient d ↦
                  WithLp.toLp 1 (fun i ↦ Ring.inverse (1 - qiflatQuotientT R₀ β) (u₀ i))
                AnalyticOnNhd ℝ Ψ Set.univ ∧
                IsRealAnalytic (fun h i ↦ Ψ (π h) i) ∧
                (∀ k h, let a := fun x ↦ coeffField (ν (j (φ k))).1 0 ω x + (extendCube h.1.1 x : Mat d)
                  ∃ ha : IsUniformlyElliptic D a, ∀ i,
                    (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
                      TwoLevel.solutionFun D (cube_isDomain 0 0) a ha (basisVec i) 0) ∧
                (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Ψ (π h) i))) ∧
                (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
                  (∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
                  ∀ i {U : Vec d → ℝ}, IsInviscidLimit 0 (basisVec i) ω' U →
                    ∀ x : qiholder_Dbar d, Ψ (π h) i x = U x) ∧
                ∑ i, eLpNorm (fun x ↦ Ψ (π (-topShellSum L ω)) i (qiflatS1_clamp x) - x i) 2
                  (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ))) := by
  obtain ⟨C1, Creg, varsigma, γA, kC, hC1, hCreg, hkC, hs, hγA, H⟩ :=
    qiflatE_proposition_inverse d hd cstar hc
  refine ⟨C1, Creg, varsigma, γA, kC, hC1, hCreg, hkC, hs, hγA, ?_⟩
  intro γ hγ hsmall
  obtain ⟨B, hB, HB⟩ := H γ hγ hsmall
  refine ⟨B, hB, fun M hM hrot S hSc hS hSd ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, hMom, hResp⟩ := HB M hM hrot S hSc hS hSd
  refine ⟨σ₀, hσ₀, hMom, hResp.mono fun ω ⟨hfin, h⟩ ↦ ⟨hfin, fun L lam j hlam hj hZ ↦ ?_⟩⟩
  obtain ⟨φ, hφ, Φ, w, hΦ, hw, hconv, hid, hrem, R₀, u₀, hunit, hformula⟩ :=
    h L lam j hlam hj hZ
  obtain ⟨hΨ, hrep⟩ := qiflat_analytic_quotient_response R₀ hunit u₀
  let Ψ := fun β : DivergenceQuotient d ↦
    WithLp.toLp 1 (fun i ↦ Ring.inverse (1 - qiflatQuotientT R₀ β) (u₀ i))
  have heq : (fun h i ↦ Ψ ((divergenceKernel d).mkQL h) i) = Φ :=
    funext fun h ↦ funext fun i ↦ (hrep h i).trans (hformula h i).symm
  subst Φ
  exact ⟨φ, hφ, R₀, u₀, w, hΨ, hΦ, hw, hconv, hid, hrem⟩

/-- Proposition 9.2 on representatives of the skew perturbations. -/
theorem qiflatE_proposition (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (C1 Creg varsigma γA : ℝ) (kC : ℕ), 2 ≤ C1 ∧ 1 ≤ Creg ∧ 11 ≤ kC ∧
      varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar), IsRotationInvariant M →
      ∀ (S : Set (Fin d → qiLittleHolder d)), S.Countable →
        S ⊆ qiflatS1_ball d → qiflatS1_ball d ⊆ closure S →
        ∃ σ₀ : {v : ℝ // 0 < v},
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦
            (Annealed.sigmaBar {M with nu := ν.1, nu_pos := ν.2} 0 : ℝ))
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 σ₀.1) ∧
          let ν := ivbalNu σ₀
          let hP := ivbridge_shellLaw M hM hc.1
          let α := ivpre_alpha Creg γ
          let Z := fun L n ↦ qiflatD_Z M hP (ν n) C1 α varsigma kC L S
          let Mlow := fun L ω ↦ liminf (fun n ↦ Z L n ω) atTop
          let D := cube (0 : Vec d) 0
          (∀ L, Measurable (Mlow L) ∧ (∀ n, Measurable (Z L n)) ∧
            (∀ n, (∫⁻ ω, Z L n ω ∂M.P.toMeasure) ≤ B) ∧ (∫⁻ ω, Mlow L ω ∂M.P.toMeasure) ≤ B) ∧
          ∀ᵐ ω ∂M.P.toMeasure, (∀ L, Mlow L ω < ⊤) ∧
            ∀ (L : ℕ) (lam : ℝ) (j : ℕ → ℕ), Mlow L ω < ENNReal.ofReal lam →
              StrictMono j → (∀ k, Z L (j k) ω ≤ ENNReal.ofReal lam) →
              ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Φ : SkewC2 d → Fin d → qiLittleHolder d)
                (w : ℕ → SkewC2 d → Fin d → qiLittleHolder d),
                IsRealAnalytic Φ ∧
                (∀ k h, let a := fun x ↦ coeffField (ν (j (φ k))).1 0 ω x + (extendCube h.1.1 x : Mat d)
                  ∃ ha : IsUniformlyElliptic D a, ∀ i,
                    (fun x ↦ w k h i (qiflatS1_clamp x)) =ᵐ[volume.restrict D]
                      TwoLevel.solutionFun D (cube_isDomain 0 0) a ha (basisVec i) 0) ∧
                (∀ h i, Tendsto (fun k ↦ w k h i) atTop (𝓝 (Φ h i))) ∧
                (∀ (ω' : ℤ → ShellField d) (h : SkewC2 d),
                  (∀ x : qiholder_Dbar d, h.1.1 x = (coeffField 0 0 ω' x - coeffField 0 0 ω x : Mat d)) →
                  ∀ i {U : Vec d → ℝ}, IsInviscidLimit 0 (basisVec i) ω' U →
                    ∀ x : qiholder_Dbar d, Φ h i x = U x) ∧
                ∑ i, eLpNorm (fun x ↦ Φ (-topShellSum L ω) i (qiflatS1_clamp x) - x i) 2
                  (volume.restrict D) ≤ ENNReal.ofReal (lam * (3 : ℝ) ^ (-varsigma * (L : ℝ))) := by
  obtain ⟨C1, Creg, varsigma, γA, kC, hC1, hCreg, hkC, hs, hγA, H⟩ :=
    qiflatE_proposition_quotient d hd cstar hc
  refine ⟨C1, Creg, varsigma, γA, kC, hC1, hCreg, hkC, hs, hγA, fun γ hγ hsmall ↦ ?_⟩
  refine (H γ hγ hsmall).imp fun B h ↦ h.imp id fun HB M hM hrot S hSc hS hSd ↦ ?_
  refine (HB M hM hrot S hSc hS hSd).imp fun σ₀ h ↦ h.imp id fun h ↦
    h.imp id fun hResp ↦ hResp.mono fun ω hω ↦ ?_
  refine hω.imp id fun h L lam j hlam hj hZ ↦ ?_
  obtain ⟨φ, hφ, R₀, u₀, w, -, hΦ, hw, hconv, hid, hrem⟩ := h L lam j hlam hj hZ
  exact ⟨φ, hφ, _, w, hΦ, hw, hconv, hid, hrem⟩

end QuenchedIntermittency.Flat
