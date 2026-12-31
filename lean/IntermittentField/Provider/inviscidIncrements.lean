module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.incrementMoment
import AnomalousScaling.Ext.Range.Choice
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.log_inviscidStructureFn_sub_le
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Ext.Increments.Endpoint
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Ext.Increments.Mixed
import IntermittentField.Ext.Increments.PhysicalRate
import IntermittentField.Ext.Increments.Radius
import IntermittentField.Ext.Increments.Sample
import IntermittentField.Ext.Increments.UpperWindow

/-! Proof of `IntermittentField.inviscidIncrements`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

private theorem inc_direction_average {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    [IsProbabilityMeasure μ] {F : ι → ι → ℝ≥0∞}
    (hF : Measurable (fun z : ι × ι ↦ F z.1 z.2)) {a b : ℝ≥0∞}
    (h : ∀ e v, a ≤ F e v ∧ F e v ≤ b) (e v : ι) :
    AEMeasurable (F e) μ ∧ AEMeasurable (fun w ↦ F w v) μ ∧
    a ≤ (∫⁻ w, F e w ∂μ) ∧ (∫⁻ w, F e w ∂μ) ≤ b ∧
    a ≤ (∫⁻ w, F w v ∂μ) ∧ (∫⁻ w, F w v ∂μ) ≤ b := by
  have havg (f : ι → ℝ≥0∞) (hf : ∀ w, a ≤ f w ∧ f w ≤ b) :
      a ≤ (∫⁻ w, f w ∂μ) ∧ (∫⁻ w, f w ∂μ) ≤ b := by
    constructor
    · simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := μ) (fun w ↦ (hf w).1)
    · simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := μ) (fun w ↦ (hf w).2)
  exact ⟨(hF.comp (measurable_const.prodMk measurable_id)).aemeasurable,
    (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable,
    (havg _ (h e)).1, (havg _ (h e)).2, (havg _ fun w ↦ h w v).1, (havg _ fun w ↦ h w v).2⟩

/-- Proof of Theorem 3.17 on a common order window. -/
theorem inviscidIncrements (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u) ∧
      ∀ (κ : ℝ), 2 / 3 < κ ∧ κ < 1 →
      ∃ γB crg γmix Cmom : ℝ,
      0 < γmix ∧ γmix ≤ γB ∧ γB ≤ γA ∧ γB ≤ 1 / 256 ∧
      0 < crg ∧ crg ≤ 1 ∧ 0 < Cmom ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      4 ≤ pstar ∧ ∃ Cpγ : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 pstar, 0 < Cpγ p) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc 2 pstar),
      (∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), ∀ e v : Sph,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) e
          (radialDisplacement r hr v) ω)) M.P.toMeasure ∧
        incrementMoment M p hp.1 r hr e v < ⊤) ∧
      ∃ ξp : ℝ,
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          (∀ (N : ℤ) (hN : 2 ≤ N),
            0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
            |Real.log (inviscidStructureFn M e' p N hN).toReal -
                γ * growthExponent d p * (N - 2) * Real.log 3| ≤
              Cmom * p * Real.sqrt γ + Cmom / h * γ * growthExponent d p * (N - 2)) ∧
          Tendsto (fun k : ℕ ↦
            Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 ξp)) ∧
        (∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
          ∀ (N : ℤ) (hN : 4 ≤ N) (r : ℝ)
            (hrlo : (3 : ℝ) ^ (-N - 1) ≤ r) (hrhi : r < (3 : ℝ) ^ (-N)),
          have hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) := by
            refine ⟨lt_of_lt_of_le (zpow_pos (by norm_num) _) hrlo, ?_⟩
            exact (hrhi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))).le
          let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            ⨆ (e : Sph) (v : Sph), ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) e
              (radialDisplacement r hr v) ω)
          AEMeasurable F M.P.toMeasure ∧
            (∫⁻ ω, F ω ∂M.P.toMeasure) ≤
              ENNReal.ofReal (Cpγ p * r ^ p) * inviscidStructureFn M e' p N (by omega)) ∧
        (∀ e v : Sph, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), r < δ →
          let F : Sph → ℝ≥0∞ := fun w ↦ incrementMoment M p hp.1 r hr e w
          let G : Sph → ℝ≥0∞ := fun w ↦ incrementMoment M p hp.1 r hr w v
          AEMeasurable F (sphereProb d) ∧ AEMeasurable G (sphereProb d) ∧
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ (∫⁻ w, F w ∂sphereProb d) ∧
          (∫⁻ w, F w ∂sphereProb d) ≤ ENNReal.ofReal (r ^ (p - ξp - ε)) ∧
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ (∫⁻ w, G w ∂sphereProb d) ∧
          (∫⁻ w, G w ∂sphereProb d) ≤ ENNReal.ofReal (r ^ (p - ξp - ε))) ∧
        (γ ≤ γmix → ∀ e v : Sph, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), r < δ →
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ incrementMoment M p hp.1 r hr e v ∧
          incrementMoment M p hp.1 r hr e v ≤ ENNReal.ofReal (r ^ (p - ξp - ε))) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, HA⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γI, hγI, HI⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨γA, hγA, HA, fun κ hκ ↦ ?_⟩
  obtain ⟨γm, cm, Cmom, hγm, hcm, hCmom, HM⟩ := log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γe, ce, Ce, hγe, hce, hCe, HE⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γu, cu, hγu, hcu, HU⟩ := inc_upper_window d hd cstar hcstar κ hκ
  obtain ⟨γl, cl, hγl, hcl, HL⟩ := inc_mixed_lower_rate d hd cstar hcstar κ hκ
  let crg := min cm (min ce (min cu (min cl 1)))
  have hcrg : 0 < crg := lt_min hcm (lt_min hce (lt_min hcu (lt_min hcl one_pos)))
  have hcrg₁ : crg ≤ 1 := by dsimp [crg]; exact min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_right _ _)))
  obtain ⟨γt, hγt, hγt₀, HT⟩ := exconv_blockLength_threshold hκ.1 (max 1 Ce)
    (c := (crg / 4) ^ 2) (by positivity)
  let γB := min γA (min γI (min γm (min γe (min γu (min γl γt)))))
  have hγB : 0 < γB := lt_min hγA (lt_min hγI (lt_min hγm (lt_min hγe (lt_min hγu (lt_min hγl hγt)))))
  have hγB₀ : γB ≤ 1 / 256 := by
    have H : γB ≤ γt := by
      dsimp [γB]
      exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_of_right_le (min_le_right _ _)))))
    exact H.trans hγt₀
  refine ⟨γB, crg, γB, Cmom, hγB, le_rfl, min_le_left _ _, hγB₀, hcrg, hcrg₁, hCmom, ?_⟩
  intro γ hγ hγle h pstar Sph
  have H := hγle
  simp only [γB, le_min_iff] at H
  obtain ⟨hA, hI, hm, he, hu, hl, ht⟩ := H
  obtain ⟨hh, hγh⟩ := HT γ hγ ht
  have hh₁ : (1 : ℝ) ≤ h := (le_max_left _ _).trans hh
  have hh₀ : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  have hhpos : 0 < h := by exact_mod_cast hh₀
  have hg : 0 < γ * (h : ℝ) := mul_pos hγ hh₀
  have hpstar : 4 ≤ pstar := by
    have H := Real.sqrt_le_sqrt hγh
    rw [Real.sqrt_sq (show 0 ≤ crg / 4 by positivity)] at H
    dsimp only [pstar]
    rw [Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hg)]
    linarith
  have hmono {a : ℝ} (ha : crg ≤ a) : pstar ≤ a * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hg.le _)
  have hmu := hmono (a := cm) (min_le_left _ _)
  have heu := hmono (a := ce) (min_le_of_right_le (min_le_left _ _))
  have huu := hmono (a := cu) (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hlu := hmono (a := cl) (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
  choose C hC HC using fun q : Set.Icc (2 : ℝ) pstar ↦ HU γ hγ hu q.val q.property.1 (q.property.2.trans huu)
  let Cpγ (p : ℝ) := if hp : p ∈ Set.Icc (2 : ℝ) pstar then C ⟨p, hp⟩ else 1
  have hCp (p : ℝ) (hp : p ∈ Set.Icc 2 pstar) : Cpγ p = C ⟨p, hp⟩ := dite_eq_left hp
  refine ⟨hpstar, Cpγ, fun p hp ↦ (hCp p hp).symm ▸ hC ⟨p, hp⟩, ?_⟩
  intro M hM hrot p hp
  have hp₀ : 0 < p := zero_lt_two.trans_le hp.1
  have hsel := HA γ hγ hA M hM hrot
  obtain ⟨_, _, Hlin⟩ := HI γ hγ hI
  have hlinear := (Hlin M hM hrot).2.mono fun ω H ↦ H 0
  have hlin : ∀ᵐ ω ∂M.P.toMeasure, ∀ e : Vec d,
      inviscidSolution 0 e ω = fun x ↦ ∑ i, e i * inviscidSolution 0 (Pi.single i 1) ω x :=
    hlinear.mono fun ω H e ↦ exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) H e
  obtain ⟨U, hU, hEq, hUc⟩ := inc_exists_measurable_solution (hsel.mono fun ω H ↦ H 0) hlinear
  have hmeas (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))) :=
    inc_sampleProperties hd M hU hUc hEq p hp.1 r hr
  have hmoment := (HM γ hγ hm).2 M hM hrot
  have hmom (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :=
    hmoment e' he' p hp.1 (hp.2.trans hmu)
  obtain ⟨_, _, Hex⟩ := HE γ hγ he
  obtain ⟨ξ, Hlim, _, _, Hξ, _⟩ := Hex M hM hrot
  obtain ⟨e', he'⟩ := exexist_unit_vec d hd
  have hξ₀ : 0 < ξ p :=
    (show 0 < p * γ / 2 by positivity).trans_le ((le_max_left _ _).trans (Hξ p hp.1 (hp.2.trans heu)).1)
  have hCeH : Ce ≤ (h : ℝ) := (le_max_right _ _).trans hh
  have hξp : ξ p < p / 2 := by
    have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := calc
      p ≤ crg * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := hp.2
      _ ≤ (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := mul_le_of_le_one_left (Real.rpow_nonneg hg.le _) hcrg₁
      _ ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hγ
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh₁ hγ.le) (by norm_num)
    have hγp : γ * p ≤ 1 / 16 := calc
      _ ≤ γ * γ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hpγ hγ.le
      _ = Real.sqrt γ := by
        conv_lhs => lhs; rw [← Real.rpow_one γ]
        rw [← Real.rpow_add hγ, Real.sqrt_eq_rpow]
        norm_num
      _ ≤ 1 / 16 := by
        have := Real.sqrt_le_sqrt (hγle.trans hγB₀)
        rwa [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have hpA := (Constants.growthExponent_bounds_of_one_le d (one_le_two.trans hp.1)).2.1
    have hf : 1 + Ce / h ≤ 2 := by linarith [(div_le_one hh₀).2 hCeH]
    have hf₀ : 0 ≤ 1 + Ce / h := by positivity
    calc
      _ ≤ γ * growthExponent d p * (1 + Ce / h) := (Hξ p hp.1 (hp.2.trans heu)).2
      _ ≤ γ * (p ^ 2 / 2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpA hγ.le) hf hf₀ (by positivity)
      _ = (γ * p) * p := by ring
      _ ≤ (1 / 16) * p := mul_le_mul_of_nonneg_right hγp hp₀.le
      _ < p / 2 := by linarith
  have Hupper := HC ⟨p, hp⟩ M hM hrot hlin
  have hpair (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
      (N : ℤ) (hN : 4 ≤ N) (r : ℝ)
      (hrlo : (3 : ℝ) ^ (-N - 1) ≤ r) (hrhi : r < (3 : ℝ) ^ (-N))
      (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))) (e v : Sph) :
      incrementMoment M p hp.1 r hr e v ≤
        ENNReal.ofReal (Cpγ p * r ^ p) * inviscidStructureFn M e' p N (by omega) := by
    rw [hCp p hp]
    refine le_trans (lintegral_mono fun ω ↦ ?_) (Hupper e' he' N hN r hrlo hrhi hr (hmeas r hr).2.1)
    exact le_iSup_of_le e (le_iSup_of_le v le_rfl)
  let S (n : ℕ) := inviscidStructureFn M e' p (n + 2) (by omega)
  have hS (n : ℕ) : 0 < S n ∧ S n < ⊤ := ⟨(hmom e' he' _ _).1, (hmom e' he' _ _).2.1⟩
  have hlim := (Hlim e' he' p hp.1 (hp.2.trans heu)).1
  let F (r : ℝ) (z : Sph × Sph) :=
    if hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) then incrementMoment M p hp.1 r hr z.1 z.2 else 0
  have hrdom (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hrlo : (3 : ℝ) ^ (-((n : ℤ) + 2) - 1) ≤ r)
      (hrhi : r < (3 : ℝ) ^ (-((n : ℤ) + 2))) : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) :=
    ⟨(zpow_pos (by norm_num) _).trans_le hrlo, hrhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  have Hlo := HL γ hγ hl hhpos M hM hrot p hp.1 (hp.2.trans hlu) e' he' hS (ξ p) hξ₀ hξp hlim U hU hEq hlin
  have HR := inc_physical_rate F S hp₀ hξ₀ ((hCp p hp).symm ▸ hC ⟨p, hp⟩) hS hlim
    (fun n hn r hrlo hrhi z ↦ by
      have hr := hrdom n hn r hrlo hrhi
      simpa only [F, dite_eq_left hr] using hpair e' he' (n + 2) (by omega) r hrlo hrhi hr z.1 z.2)
    (fun ε hε ↦ by
      filter_upwards [Hlo ε hε, eventually_ge_atTop 2] with n Hn hn r hrlo hrhi z
      have hr := hrdom n hn r hrlo hrhi
      simpa only [F, dite_eq_left hr] using Hn r hr hrlo hrhi z.1 z.2)
  have HR' (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), r < δ →
      ∀ e v : Sph, ENNReal.ofReal (r ^ (p - ξ p + ε)) ≤ incrementMoment M p hp.1 r hr e v ∧
        incrementMoment M p hp.1 r hr e v ≤ ENNReal.ofReal (r ^ (p - ξ p - ε)) := by
    obtain ⟨δ, hδ, Hδ⟩ := HR ε hε
    exact ⟨δ, hδ, fun r hr hrδ e v ↦ by simpa only [F, dite_eq_left hr] using Hδ r hr.1 hrδ (e, v)⟩
  refine ⟨?_, ξ p, ?_, ?_, ?_, ?_⟩
  · intro r hr e v
    refine ⟨(hmeas r hr).1 e v, ?_⟩
    by_cases hrhi : r < (3 : ℝ) ^ (-4 : ℤ)
    · obtain ⟨N, hN, hrlo, hrhi⟩ := inc_exists_radius_depth hr.1 hrhi
      exact (hpair e' he' N hN r hrlo hrhi hr e v).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmom e' he' N (by omega)).2.1)
    · have hEqR : r = (3 : ℝ) ^ (-4 : ℤ) := le_antisymm hr.2 (le_of_not_gt hrhi)
      subst r
      refine (inc_endpoint_le M hU hUc hEq hp.1 e v (C := ENNReal.ofReal
        (Cpγ p * ((3 : ℝ) ^ (-4 : ℤ)) ^ p) * inviscidStructureFn M e' p 4 (by norm_num)) ?_).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmom e' he' 4 (by norm_num)).2.1)
      intro r hr hrlo hrhi
      refine (hpair e' he' 4 (by norm_num) r (by norm_num at hrlo ⊢; exact hrlo) hrhi hr e v).trans ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.1.le hr.2 hp₀.le) (show 0 ≤ Cpγ p by rw [hCp p hp]; exact (hC ⟨p, hp⟩).le))) _
  · exact fun z hz ↦ ⟨hmom z hz, (Hlim z hz p hp.1 (hp.2.trans heu)).1⟩
  · intro z hz N hN r hrlo hrhi hr I
    have Hm := (hmeas r hr).2.1
    refine ⟨Hm, ?_⟩
    rw [hCp p hp]
    exact Hupper z hz N hN r hrlo hrhi hr Hm
  · intro e v ε hε
    obtain ⟨δ, hδ, Hδ⟩ := HR' ε hε
    refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
    let : IsProbabilityMeasure (sphereProb d) := Dimension.isProbabilityMeasure_sphereProb (by omega)
    exact inc_direction_average (sphereProb d) (F := fun u v ↦ incrementMoment M p hp.1 r hr u v)
      (hmeas r hr).2.2 (Hδ r hr hrδ) e v
  · intro _ e v ε hε
    obtain ⟨δ, hδ, Hδ⟩ := HR' ε hε
    exact ⟨δ, hδ, fun r hr hrδ ↦ Hδ r hr hrδ e v⟩

end

end IntermittentField.Provider
