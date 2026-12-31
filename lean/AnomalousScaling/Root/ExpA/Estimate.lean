module

import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.Ext.Roots.LowOrderProfile
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Root.ExpA.Near
import AnomalousScaling.Root.ExpA.Norm
import AnomalousScaling.Root.ExpA.Assembly
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Moments.Estimate
import AnomalousScaling.Root.Moments.Weights
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The root expansion of a homogenization error (Theorem t.root.expansion(a)) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem expA_block_facts {κ γ : ℝ} (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 256) :
    let h := (blockLength κ γ).toNat
    (h : ℤ) = blockLength κ γ ∧ 4 ≤ h := by
  intro h
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  exact ⟨hh, AnomalousScaling.Range.four_le_block_length hγ hγ' hκ hh⟩

private theorem expA_profile_powers {T p γ : ℝ} (hT : 0 ≤ T) (hpγ : p * γ ≤ 1)
    {r : ℝ≥0∞} (hr : r ≤ ENNReal.ofReal (T * Real.sqrt (p * γ))) :
    r + r ^ 2 + r ^ 3 ≤ ENNReal.ofReal ((T + T ^ 2 + T ^ 3) * Real.sqrt (p * γ)) := by
  have ht := Real.sqrt_le_one.2 hpγ
  have ht0 := Real.sqrt_nonneg (p * γ)
  refine (add_le_add (add_le_add hr (pow_le_pow_left' hr 2)) (pow_le_pow_left' hr 3)).trans ?_
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 3,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    simp only [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht (n := 1)) (show 0 ≤ T ^ 2 * √(p * γ) by positivity),
      mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht (n := 2)) (show 0 ≤ T ^ 3 * √(p * γ) by positivity)])

private theorem expA_finish_near {Ω Atom : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {Y F X countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} (atom : Atom)
    (hFout : Measurable[outside] F) (hXout : Measurable[outside] X)
    {CP : ℝ≥0∞} (hCPtop : CP ≠ ∞)
    {CF A CG CS C₂ C γ p qmax v w ζ piBound CX : ℝ} {profile : ℕ → ℝ≥0∞}
    (hCF : 0 ≤ CF) (hA : 1 ≤ A) (hCS : 0 ≤ CS) (hC₂ : 0 ≤ C₂) (hγ : 0 ≤ γ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hPi : 0 ≤ piBound)
    (hC : CP.toReal * (CF + CG * (137 * A ^ 4 + CS)) +
      C₂ * (CP.toReal * (CG * (3 * (136 * A ^ 4)))) ≤ C)
    (hvw : w * (1 + v) ^ 4 ≤ CG * piBound) (hζ : ζ ≤ CS * √γ)
    (hProf : profile 0 + profile 0 ^ 2 + profile 0 ^ 3 ≤ ENNReal.ofReal (C₂ * √(p * γ)))
    (hqγ : ∀ q ∈ Set.Icc 1 qmax, q * γ ≤ 1)
    (hFq : ∀ q ∈ Set.Icc 1 qmax,
      eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (CF * √(q * γ) * piBound))
    (hXq : ∀ q : ℝ, 1 ≤ q →
      eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * (1 + v) * √(q * γ)))
    (hPoint : ∀ ω, Y ω ≤
      CP * (F ω + ENNReal.ofReal w * ((1 + X ω) ^ 3 * X ω + X ω + ENNReal.ofReal ζ) +
        (ENNReal.ofReal w * (3 * (1 + X ω) ^ 3)) *
          (error (atom, 0) ω + error (atom, 0) ω ^ 2 + error (atom, 0) ω ^ 3))) :
    ∃ E : Expansion (m := m) (Option (Fin 3)) μ outside countExp error Y,
      (∀ j, (E.index j).rate = 0 ∧
        ∃ n ≤ 3, (E.index j).factors = List.replicate n (atom, 0)) ∧
      ∀ q ∈ Set.Icc 1 qmax, E.norm CX profile (ENNReal.ofReal q) ≤
        ENNReal.ofReal (C * √(max p q * γ) * piBound) := by
  let Z := fun ω ↦ (1 + X ω) ^ 3 * X ω + X ω + ENNReal.ofReal ζ
  let P := fun ω ↦ (1 + X ω) ^ 3
  let f₀ := fun ω ↦ CP * (F ω + ENNReal.ofReal w * Z ω)
  let f := fun ω ↦ (CP * ENNReal.ofReal w * 3) * P ω
  have hPout : Measurable[outside] P := (measurable_const.add hXout).pow_const (3 : ℕ)
  have hZout : Measurable[outside] Z := ((hPout.mul hXout).add hXout).add_const _
  have h₀out : Measurable[outside] f₀ := (hFout.add (hZout.const_mul _)).const_mul _
  have hfout : Measurable[outside] f := hPout.const_mul _
  have hdom : ∀ᵐ ω ∂μ, Y ω ≤
      f₀ ω + f ω * (error (atom, 0) ω + error (atom, 0) ω ^ 2 + error (atom, 0) ω ^ 3) := by
    refine ae_of_all _ fun ω ↦ (hPoint ω).trans_eq ?_
    change CP * (F ω + ENNReal.ofReal w * Z ω +
        ENNReal.ofReal w * (3 * P ω) * (error (atom, 0) ω + error (atom, 0) ω ^ 2 +
          error (atom, 0) ω ^ 3)) = _
    rw [mul_add]
    change _ = _ + CP * ENNReal.ofReal w * 3 * P ω *
      (error (atom, 0) ω + error (atom, 0) ω ^ 2 + error (atom, 0) ω ^ 3)
    congr 1
    ac_rfl
  obtain ⟨E, hIndex, hNorm⟩ := exists_root_cubic (m := m) (μ := μ) (outside := outside)
    (countExp := countExp) atom h₀out hfout hdom
  refine ⟨E, hIndex, fun q hq ↦ ?_⟩
  rw [hNorm]
  have hζq := hζ.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_mul_of_one_le_left hγ hq.1)) hCS)
  have hFm : Measurable[m] F := hFout.mono hout le_rfl
  have hXm : Measurable[m] X := hXout.mono hout le_rfl
  obtain ⟨hf₀q, hfq⟩ := @rootCubic_norm_coefficients Ω m μ inferInstance F X hFm hXm _ _ _ _ _ _ _ _ _ _ _
    hq.1 (hqγ q hq) hCF hA hCS hv hw hPi hCPtop hvw hζq (hFq q hq) (hXq q hq.1)
    (hXq (4 * q) (by linarith only [hq.1]))
  let C₀ := CP.toReal * (CF + CG * (137 * A ^ 4 + CS))
  let C₁ := CP.toReal * (CG * (3 * (136 * A ^ 4)))
  have hG : 0 ≤ CG * piBound := (mul_nonneg hw (by positivity)).trans hvw
  have hC₀ : 0 ≤ C₀ * piBound := by
    calc
      _ = CP.toReal * (CF * piBound + (CG * piBound) * (137 * A ^ 4 + CS)) := by dsimp [C₀]; ring
      _ ≥ 0 := by positivity
  have hC₁ : 0 ≤ C₁ * piBound := by
    calc
      _ = CP.toReal * (CG * piBound) * (3 * (136 * A ^ 4)) := by dsimp [C₁]; ring
      _ ≥ 0 := by positivity
  refine (add_le_add hf₀q (mul_le_mul' hProf hfq)).trans ?_
  change ENNReal.ofReal (C₀ * √(q * γ) * piBound) +
    ENNReal.ofReal (C₂ * √(p * γ)) * ENNReal.ofReal (C₁ * piBound) ≤ _
  rw [mul_right_comm C₀, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hqp := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_right p q) hγ)
  have hpp := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left p q) hγ)
  calc
    _ ≤ C₀ * piBound * √(max p q * γ) + (C₂ * √(max p q * γ)) * (C₁ * piBound) :=
      add_le_add (mul_le_mul_of_nonneg_left hqp hC₀)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp hC₂) hC₁)
    _ = (C₀ + C₂ * C₁) * √(max p q * γ) * piBound := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) hPi

/-- **t.root.expansion(a)** (07:98–106). A single expansion works at every permitted order.
Its rate is zero, all factors are the plus-family error at the base radius, and on a far cube
all indices have degree zero. -/
theorem root_expansion_a_pressure (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ (Nstar : ℕ) (s₀ : ℝ), s₀ ∈ Set.Ioc 0 (1 / 32) →
      ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Ct : ℝ, 1 ≤ Ct →
        ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
          ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
            ∀ (γ p : ℝ), (γ, p) ∈ pressureRange κ c γ₀ →
              ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
                ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
                  let h := (blockLength κ γ).toNat
                  IsRoot h Nstar V cV T →
                  ∀ (x : Vec d) (i L : ℤ),
                    (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ)) →
                    V.scale ≤ i → i ≤ V.scale + (Nstar : ℤ) * h + 10 → V.scale ≤ L →
                    ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                      let rs := rStar cT cstar γ h
                      let R : Mat d := V.rot
                      let Y := fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
                        (Annealed.sigmaBar M (min i L)))
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          (¬ V.IsNear (rotCube R x i) → ∀ j, (E.index j).factors = []) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            let t := max (0 : ℝ) ((i : ℝ) - L)
                            let cs := min s (2 * Chom * Real.log 3)⁻¹
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C * Real.sqrt (max p q * γ) *
                                ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ)) := by
  obtain ⟨Chom₀, hChom₀, hMom⟩ := l_root_moments d hd cstar κ hcstar hκ
  refine ⟨Chom₀, hChom₀, fun Chom hChom Nstar s₀ hs₀ cT hcT Ct hCt ↦ ?_⟩
  obtain ⟨CF, c₀, hCF, hc₀, hMom⟩ := hMom Chom hChom Nstar s₀ hs₀
  obtain ⟨CT, γT, hCT, hγT, hShift⟩ := rootShiftSize_moment d hcstar.1
  obtain ⟨CB, γB, hCB, hγB, hBsize⟩ := root_near_size d hd hcstar.1
  obtain ⟨CS, γS, hCS, hγS, hSigma⟩ :=
    sigmaBar_root_defect_le d hcstar.1 hκ.1 hκ.2 (Nstar + 10)
  obtain ⟨γP, hγP, hProfile⟩ := tProfile_rStar_le_of_one_le hκ.1 hcstar.1
  obtain ⟨CP, hCP, hCPtop, hPoint⟩ := root_error_cubic_comparison d hd hs₀.1 hs₀.2
  obtain ⟨CG, hCG, hGap⟩ := exists_root_gap_discount hs₀.1
  let G := (3 : ℝ) ^ ((Nstar : ℝ) + 10)
  have hG : 1 ≤ G := Real.one_le_rpow (by norm_num) (by positivity)
  let A := CB + CT * G
  have hA : 1 ≤ A := hCB.trans (le_add_of_nonneg_right (by positivity : 0 ≤ CT * G))
  let C₀ := CP.toReal * (CF + CG * (137 * A ^ 4 + CS))
  let C₁ := CP.toReal * (CG * (3 * (136 * A ^ 4)))
  let C₂ := 4 * Ct + (4 * Ct) ^ 2 + (4 * Ct) ^ 3
  let C := max CF (C₀ + C₂ * C₁)
  have hCPreal : 1 ≤ CP.toReal := by
    exact_mod_cast ENNReal.toReal_mono hCPtop hCP
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  obtain ⟨γH, hγH, _, hSmall⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (by norm_num : (0 : ℝ) < 1) 4 (show 0 < min 1 (4 * CS)⁻¹ by positivity)
  refine ⟨C, c₀, hCF.trans (le_max_left _ _), hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γF, hγF, hMom⟩ := hMom c hc
  obtain ⟨γQ, hγQ, hLift⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc.1
  let γ₀ := min γF (min γT (min γB (min γS (min γH (min γP γQ)))))
  have hγ₀ : γ₀ ∈ Set.Ioc 0 (1 / 256) := by
    exact ⟨lt_min hγF.1 (lt_min hγT (lt_min hγB (lt_min hγS (lt_min hγH (lt_min hγP hγQ))))),
      (min_le_left _ _).trans hγF.2⟩
  refine ⟨γ₀, hγ₀, fun γ p hr M hM hrot V cV T ↦ ?_⟩
  intro h hrV x i L hx hi hspan hL s hs CX δ ε D aStar hD rs R Y
  have hγ : 0 < γ := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  obtain ⟨hF, hT, hB, hS, hH, hP, hQ⟩ :
      γ ≤ γF ∧ γ ≤ γT ∧ γ ≤ γB ∧ γ ≤ γS ∧ γ ≤ γH ∧ γ ≤ γP ∧ γ ≤ γQ := by
    simpa only [γ₀, le_min_iff] using hr.2.1
  obtain ⟨hh, hh4⟩ := expA_block_facts hκ.1 hγ (hr.2.1.trans hγ₀.2)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hγh : γ * (h : ℝ) ^ 4 ≤ min 1 (4 * CS)⁻¹ := by
    simpa only [Real.rpow_one, Real.rpow_ofNat] using (hSmall γ hγ hH h hh).2
  have hγh₁ : γ * (h : ℝ) ≤ 1 := calc
    _ ≤ γ * (h : ℝ) ^ 4 := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hh1 (show 1 ≤ 4 by decide)) hγ.le
    _ ≤ _ := hγh.trans (min_le_left _ _)
  have hγh₂ : γ * (h : ℝ) ^ 2 ≤ Real.sqrt γ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hγ.le]
    calc
      _ = γ * (γ * (h : ℝ) ^ 4) := by ring
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left (hγh.trans (min_le_left _ _)) hγ.le
      _ = γ := mul_one _
  have hpγ : p * γ ≤ 1 := by
    have hc1 : c ≤ 1 := hc.2.trans hc₀.2
    have hp' : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have hh' : (h : ℝ) = (blockLength κ γ : ℤ) := by exact_mod_cast hh
      rw [hh']
      exact hr.2.2.2
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at hp'
    have hγsqrt : γ ≤ Real.sqrt (γ * h) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ hγ.le
      exact (hr.2.1.trans (hγ₀.2.trans (by norm_num))).trans hh1
    exact (mul_le_mul_of_nonneg_left hγsqrt (by linarith only [hp])).trans (hp'.trans hc1)
  have hrF : (γ, max p 2) ∈ admissibleRange κ c γF :=
    ⟨hγ, hF, le_max_right .., max_le hr.2.2.2 (hLift γ p hγ hQ hp).1⟩
  let j := min i L
  let t := max (0 : ℝ) ((i : ℝ) - L)
  let v : ℝ := (j : ℝ) - V.scale
  let cs := min s (2 * Chom * Real.log 3)⁻¹
  let Pi := (1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ
  have ht : 0 ≤ t := le_max_left _ _
  have hv : 0 ≤ v := sub_nonneg.2 (by exact_mod_cast le_min hi hL)
  have hPi : 0 ≤ Pi := by dsimp [Pi]; positivity
  have hiL : i - L ≤ (Nstar : ℤ) * blockLength κ γ + 10 := by
    have hh' : (h : ℤ) = blockLength κ γ := hh
    rw [← hh']
    omega
  have hqBounds {q : ℝ} (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) :
      q ∈ Set.Icc 1 (c₀ / γ) ∧ q * γ ≤ 1 := by
    have h := hq.2.trans (div_le_div_of_nonneg_left hc₀.1.le hγ
      (le_mul_of_one_le_right hγ.le (one_le_pow₀ hh1)))
    exact ⟨⟨hq.1, h⟩, ((le_div_iff₀ hγ).1 h).trans hc₀.2⟩
  have hYm : Measurable Y := ENNReal.measurable_ofReal.comp
    (measurable_rootAdjustedError M.nu_pos V.rot.2 x i L (hs₀.1.trans_le hs.1)
      (Provider.Orlicz.sigmaBar_pos M j))
  have hYq (q : ℝ) (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) :
      eLpNorm Y (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal (CF * Real.sqrt (q * γ) * Pi) := by
    rw [eLpNorm_completedLaw M hYm.aemeasurable]
    exact hMom γ (max p 2) hrF M hM hrot R V.rot.2 x i L hiL s hs q (hqBounds hq).1
  by_cases hn : V.IsNear (rotCube R x i)
  swap
  · have hYo : Measurable[outsideSigma M V] Y := ENNReal.measurable_ofReal.comp
      (measurable_rootAdjustedError_outside M V x hi L (hs₀.1.trans_le hs.1)
        (Provider.Orlicz.sigmaBar_pos M j) hn)
    refine ⟨Unit, inferInstance, Expansion.ofOutside hYo, fun _ ↦ ?_, fun _ _ ↦ rfl, ?_⟩
    · exact ⟨⟨Nat.zero_le _, Nat.zero_le _, fun _ hj ↦ (List.not_mem_nil hj).elim⟩,
        rfl, 0, by decide, rfl⟩
    · intro q hq
      rw [Expansion.norm_ofOutside]
      refine (hYq q hq).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le))
        (Real.sqrt_nonneg _) (zero_le_one.trans (hCF.trans (le_max_left _ _)))) hPi
  let B (ω : ℤ → ShellField d) := ENNReal.ofReal ((Annealed.sigmaBar M V.scale : ℝ)⁻¹ *
    (3 : ℝ) ^ (M.gamma * (V.scale : ℝ))) *
      V.radius M.gamma (fun z ↦ coeffField M.nu L ω z - coeffField M.nu cV ω z)
  let X := rootShiftSize M V x i L + B
  let F (ω : ℤ → ShellField d) := farError V x i s
    (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
    (Annealed.sigmaBar M j)
  let w := (3 : ℝ) ^ (-s * ((i : ℝ) - V.scale))
  let ζ := CS * (γ * (h : ℝ) ^ 2)
  have hζ4 : ζ ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh1 (show 2 ≤ 4 by decide)) hγ.le).trans
      (hγh.trans (min_le_right _ _))) (zero_le_one.trans hCS)
    calc
      ζ ≤ CS * (4 * CS)⁻¹ := h
      _ = 1 / 4 := by field_simp
  have hdefect : |(Annealed.sigmaBar M j : ℝ) / Annealed.sigmaBar M V.scale - 1| ≤ ζ := by
    have hspan' : j - V.scale ≤ 2 * (↑(Nstar + 10) : ℤ) * h := by
      have hh' : (1 : ℤ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      have hn' : 0 ≤ (Nstar : ℤ) * h := by positivity
      push_cast
      nlinarith only [hspan, min_le_left i L, hh', hn']
    have hhM : (h : ℤ) = blockLength κ M.gamma := hM.1.symm ▸ hh
    have h := hSigma M hM.2.1 (hM.1.symm ▸ hS) h hhM V.scale j (le_min hi hL) hspan'
    rw [hM.1] at h
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (by simpa only [ζ, mul_assoc] using h)
  have hradius : 0 ≤ rs := by
    have hcT0 : 0 ≤ cT := hcT.1.le
    unfold rs rStar
    positivity
  have hFout : Measurable[outsideSigma M V] F := measurable_farError_outside M V x hi L s _
  obtain ⟨hBout, _, hBq⟩ := hBsize M hM.2.1 (hM.1.symm ▸ hB) V cV L hrV.1 hL
  have hXout : Measurable[outsideSigma M V] X := (measurable_rootShiftSize_outside M V x hi hL).add hBout
  have hBae : AEMeasurable B M.P.toMeasure := by
    obtain ⟨_, _, hb⟩ := rootNear_eLpNorm_radius_le d
    exact (hb M V M.nu L cV hL hrV.1 1 le_rfl).1.aemeasurable.const_mul _
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hFm : Measurable F := hFout.mono (outsideSigma_le_completedSigma M V) le_rfl
  have hFq (q : ℝ) (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) :
      eLpNorm F (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (CF * Real.sqrt (q * γ) * Pi) := by
    obtain ⟨_, _, hdil⟩ := root_error_dilution d hd
    refine (eLpNorm_mono_enorm (g := Y) hFm.aestronglyMeasurable fun ω ↦ ?_).trans (hYq q hq)
    simp only [enorm_eq_self]
    exact (hdil V x i hi s (hs₀.1.trans_le hs.1) hs.2 _
      (fun R' hR' y k ↦ rootAdjusted_elliptic_on M.nu_pos R x i L ω (rotCube_isDomain hR' y k).2.1)
      _ (Provider.Orlicz.sigmaBar_pos M j)).1
  have hvbound : γ * v ≤ (Nstar : ℝ) + 10 := by
    have hvr : v ≤ (Nstar : ℝ) * h + 10 := by
      have he : j - V.scale ≤ (Nstar : ℤ) * h + 10 := by omega
      change (j : ℝ) - (V.scale : ℝ) ≤ _
      exact_mod_cast he
    have hγ1 : γ ≤ 1 := hr.2.1.trans (hγ₀.2.trans (by norm_num))
    nlinarith only [mul_le_mul_of_nonneg_left hvr hγ.le,
      mul_le_mul_of_nonneg_left hγh₁ (Nat.cast_nonneg Nstar), hγ1]
  have hXq (q : ℝ) (hq : 1 ≤ q) :
      eLpNorm X (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal ((A * (1 + v)) * Real.sqrt (q * γ)) := by
    have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
    refine (eLpNorm_add_le hq').trans ?_
    have hb : eLpNorm B (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (CB * Real.sqrt (q * γ)) := by
      rw [eLpNorm_completedLaw M hBae, ← hM.1]
      exact hBq q hq
    have ht := hShift M hM.2.1 (hM.1.symm ▸ hT) V x i L hi hL hn q hq
    rw [hM.1] at ht
    refine (add_le_add ht hb).trans ?_
    have hv1 : 0 ≤ 1 + (j : ℝ) - V.scale := by dsimp only [v] at hv; linarith only [hv]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG' : (3 : ℝ) ^ (γ * v) ≤ G := Real.rpow_le_rpow_of_exponent_le (by norm_num) hvbound
    change CT * (1 + (j : ℝ) - V.scale) * (3 : ℝ) ^ (γ * v) * √(q * γ) + CB * √(q * γ) ≤ _
    rw [show 1 + (j : ℝ) - (V.scale : ℝ) = 1 + v by dsimp [v]; ring]
    calc
      _ ≤ CT * (1 + v) * G * √(q * γ) + CB * (1 + v) * √(q * γ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (by positivity))
          (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (zero_le_one.trans hCB) (by linarith only [hv])) (Real.sqrt_nonneg _))
      _ = _ := by dsimp [A]; ring
  have hw : 0 ≤ w := Real.rpow_nonneg zero_le_three _
  have hvw : w * (1 + v) ^ 4 ≤ CG * Pi := by
    have hit : ((i : ℝ) - V.scale) = v + t := by
      dsimp only [v, j, t]
      rcases le_total i L with hik | hik
      · rw [min_eq_left hik, max_eq_left (sub_nonpos.2 (by exact_mod_cast hik)), add_zero]
      · rw [min_eq_right hik, max_eq_right (sub_nonneg.2 (by exact_mod_cast hik))]
        ring
    have hd : (3 : ℝ) ^ (-s * t) ≤ Pi := calc
      _ ≤ (3 : ℝ) ^ (-cs * t) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by have := min_le_left s (2 * Chom * Real.log 3)⁻¹; nlinarith only [mul_nonneg (sub_nonneg.2 this) ht])
      _ ≤ (1 + t) * (3 : ℝ) ^ (-cs * t) := le_mul_of_one_le_left (by positivity) (by linarith only [ht])
      _ ≤ _ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    dsimp only [w]
    rw [hit, mul_add, Real.rpow_add three_pos, mul_right_comm]
    exact mul_le_mul (hGap hs.1 hv) hd (Real.rpow_nonneg zero_le_three _) (zero_le_one.trans hCG)
  have hProfile0 : radiusProfile Ct p γ rs 0 ≤ ENNReal.ofReal (4 * Ct * √(p * γ)) := by
    simp only [radiusProfile, pow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (hProfile γ hγ hP h hh cT hcT.1.le hcT.2 Ct p (zero_le_one.trans hCt) hp)
  have hProf := expA_profile_powers (show 0 ≤ 4 * Ct by positivity) hpγ hProfile0
  have hrw : γ * (h : ℝ) ^ 2 ≤ √γ := hγh₂
  have hζBound : ζ ≤ CS * √γ := mul_le_mul_of_nonneg_left hrw (zero_le_one.trans hCS)
  let err := rootError M.nu γ (fun l ↦ Annealed.sigmaBar M l) V cV s₀ rs
  let cnt := rootCountExp M.nu (fun l ↦ Annealed.sigmaBar M l) CX δ ε h T V cV
  obtain ⟨E, hIndex, hNorm⟩ := expA_finish_near (μ := completedLaw M) (error := err)
    (countExp := cnt) (CX := CX) (profile := radiusProfile Ct p γ rs)
    (outsideSigma_le_completedSigma M V) (.plus, true) (Y := Y) hFout hXout hCPtop
    (zero_le_one.trans hCF) hA (zero_le_one.trans hCS) hC₂ hγ.le hv hw hPi (le_max_right _ _)
    hvw hζBound hProf (fun q hq ↦ (hqBounds hq).2) hFq hXq (fun ω ↦ by
      dsimp only [err]
      rw [← hM.1]
      simpa only [rootError, pow_zero, one_mul, ite_true, X, _root_.Pi.add_apply] using
        hPoint M V cV x i L hi hx s rs ζ hs.1 hs.2 hradius hdefect hζ4 ω)
  refine ⟨Option (Fin 3), inferInstance, E, fun j ↦ ?_, fun hfar ↦ (hfar hn).elim, hNorm⟩
  obtain ⟨hrate, n, hn, hfactors⟩ := hIndex j
  refine ⟨⟨?_, ?_, ?_⟩, hrate, n, hn, hfactors⟩
  · rw [hfactors, List.length_replicate]
    exact hn.trans hD
  · rw [hrate]
    exact Nat.zero_le _
  · rw [hfactors]
    intro k hk
    exact (List.eq_of_mem_replicate hk).symm ▸ rfl

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_expansion_a (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ (Nstar : ℕ) (s₀ : ℝ), s₀ ∈ Set.Ioc 0 (1 / 32) →
      ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Ct : ℝ, 1 ≤ Ct →
        ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
          ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
            ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
              ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
                ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
                  let h := (blockLength κ γ).toNat
                  IsRoot h Nstar V cV T →
                  ∀ (x : Vec d) (i L : ℤ),
                    (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ)) →
                    V.scale ≤ i → i ≤ V.scale + (Nstar : ℤ) * h + 10 → V.scale ≤ L →
                    ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                      let rs := rStar cT cstar γ h
                      let R : Mat d := V.rot
                      let Y := fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
                        (Annealed.sigmaBar M (min i L)))
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          (¬ V.IsNear (rotCube R x i) → ∀ j, (E.index j).factors = []) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            let t := max (0 : ℝ) ((i : ℝ) - L)
                            let cs := min s (2 * Chom * Real.log 3)⁻¹
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C * Real.sqrt (max p q * γ) *
                                ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ)) := by
  have H := root_expansion_a_pressure d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
