module

public import IntermittentField.Exponents.Joining.WindowB.Agree
public import IntermittentField.Exponents.Joining.WindowB.Face
public import IntermittentField.Exponents.Joining.WindowB.Arith
public import IntermittentField.Exponents.Joining.Chain.Event
public import IntermittentField.Exponents.Joining.WindowB.Pw
public import IntermittentField.Exponents.Joining.WindowB.Meas
public import IntermittentField.Exponents.Joining.WindowB.Assemble
public import IntermittentField.Exponents.Joining.Window.Expect
public import IntermittentField.Exponents.Maximal.Condition
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Exponents.Joining.WindowB.Scale
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Joining, Step 1: the window theorem (e.ex.window) (08:199–222)

For a window `w = (I, z, L)` with `I_w ⊆ A_*`, the unit vectors `e'`, `ξ` and `ν` satisfying the molecular condition at `n`,
`E[𝒞_w(∇u^ν_0[ξ])] ≤ C (N+3)^{30p} 3^{(d+γ)gp/2} 𝒮^ν_p(L;n) E[M(U_*; u^ν_0[ξ])^p] + C` (`exjwin_window`), by
`exmax_cond` (the event `G` and the conditional bound), the conditional copy `ω'` of the shells (`exjLaw`), the event `𝖤`
of the three variables `Z` (`exjchain_event`), the pointwise bound `exjwin_det` and the face bound `exjwin_face`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The window and exceptional-event comparison for one law, one window and an arbitrary majorant `S₀` of the
conditional flat observable. The event tail uses the upper endpoint `P` of the order interval; the constant
depends neither on the law, nor on the scales, nor on `S₀`. -/
theorem exjwin_window_of_majorant (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ csg : ℝ) (hcsg : 0 < csg) (jd : ℕ) (Cδ₀ : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ P : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ P →
    ∀ Cpg : ℝ, 0 < Cpg → ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 ≤ p → p ≤ P →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ), 2 ≤ N₁ → 2 ≤ N₂ →
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
    ∀ (zs : Fin d → ℤ) (S₀ : ℝ≥0∞),
      (let Qs := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd)
        let Us := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)
        let 𝒢 := sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qsᶜ
        w.carrier ⊆ Qs ∧ Us ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) ∧
        ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
          completedLaw M Gᶜ ≤
            ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
          ∀ᵐ ω ∂completedLaw M, ω ∈ G →
            condLExp 𝒢 (completedLaw M)
              (flatObservable (sigmaBar M) Cδ₀ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
              ENNReal.ofReal Cpg * S₀) →
      cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
          (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
          S₀ *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation
            (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
          ∂M.P.toMeasure +
        ENNReal.ofReal C := by
  obtain ⟨Cdet, γdet, hCdet, hγdet, Hpw⟩ := exjwin_pw d hd cstar hcstar jd
  obtain ⟨γE, hγE, Hev⟩ := exjchain_event d hd hcstar.1
  refine ⟨min γdet (min γE (1 / 4)), lt_min hγdet (lt_min hγE (by norm_num)),
    fun {γ P} hγ0 hγ1 hP Cpg hCpg ↦ ?_⟩
  have hγdet' : γ ≤ γdet := hγ1.trans (min_le_left _ _)
  have hγE' : γ ≤ γE := (hγ1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ4 : γ ≤ 1 / 4 := (hγ1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨Cev, hCev, Hev'⟩ := Hev ((P + 1) * Real.log 3) (by nlinarith only [hP, hlog3])
  set K : ℝ := (d : ℝ) * (1 + 2 * d) with hK
  have hK0 : 0 < K := by positivity
  let aP : ℝ := P * Real.log 3
  let Cmain := (max 1 (Cdet * Cev ^ 5)) ^ P * Cpg
  let Ctail := (max 1 K) ^ P * (2 * Real.exp (aP * (1 + aP / csg)) + 3 * Cev)
  let C' := max Cmain Ctail
  refine ⟨C', lt_max_of_lt_left (by positivity), fun {p} hp1 hpP ↦ ?_⟩
  let a : ℝ := p * Real.log 3
  intro M hM hrot N₁ N₂ h₁ h₂ h g e' ξ he hξ w hw hws zs S₀ ⟨hwQ, hUb, G, hG, hGc, hcond⟩
  set x₀ : Vec d := (3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ) with hx₀
  set Q : Set (Vec d) := cube x₀ (-N₁ + g + jd) with hQ
  have hwQ : w.carrier ⊆ Q := hwQ
  have hUb : cube x₀ (-N₁ + g + jd + 4) ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) := hUb
  have hG : MeasurableSet[sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qᶜ] G := hG
  set S := flatObservable (sigmaBar M) Cδ₀ M.nu (-(N₁ + N₂)) e' p 0 w with hS
  have hcond : ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qᶜ) (completedLaw M) S ω ≤
        ENNReal.ofReal Cpg * S₀ := hcond
  have hGc : completedLaw M Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) := hGc
  have hlog : 0 ≤ Real.logb 3 ((N₁ : ℝ) + N₂ + 2) :=
    Real.logb_nonneg (by norm_num) (by have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
                                       have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
                                       linarith)
  have hg0 : 0 ≤ g := add_nonneg (by positivity) (Int.ceil_nonneg (by positivity))
  have hN4 : (4 : ℝ) ≤ (N₁ : ℝ) + N₂ := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    linarith
  have hi4 : -N₁ + g + jd + 4 ≤ 0 := exjwin_scale_le hUb
  have hs0 : w.scale ≤ 0 := by omega
  have hn : -(N₁ + N₂) + 2 ≤ w.scale := by omega
  have hUsub : cube x₀ (-N₁ + g + jd + 4) ⊆ cube 0 0 := fun y hy ↦ by
    have := hUb hy
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(this i (Set.mem_univ _)).1.le, (this i (Set.mem_univ _)).2.le⟩
  have hQU : Q ⊆ cube x₀ (-N₁ + g + jd + 4) := exjwin_cube_mono x₀ (by omega)
  have hcar : w.carrier ⊆ cube 0 0 := hwQ.trans (hQU.trans hUsub)
  have hp0 : 0 < p := by linarith
  have hs0' : -N₁ ≤ 0 := by omega
  have he0 : e' ≠ 0 := fun h0 ↦ by simp [h0, vecNorm] at he
  have hdet := Hpw γ hγ0 hγdet' M hM hrot Cδ₀ (Cev * (1 + ((N₁ : ℝ) + N₂ + 2)) ^ 6) (n := -(N₁ + N₂)) he0 hp0
    w hw hws x₀ g hg0 (by omega) hs0' hwQ hUsub
  have hball : cube x₀ (-N₁ + g + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) := fun y hy ↦ by
    have := hUb hy
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨(this i (Set.mem_univ _)).1, (this i (Set.mem_univ _)).2⟩
  refine ⟨hball, ?_⟩
  have hE := Hev' γ M hM hrot hγE' (exjLaw M (-N₁ + g) Q)
    Prod.fst Prod.snd measurable_fst.aemeasurable measurable_snd.aemeasurable
    (exjLaw_map_fst M _ Q) (exjLaw_map_snd M _ Q) (-N₁) (-N₁ + g + jd) w.centre x₀ (by omega)
    hi4 ((N₁ : ℝ) + N₂ + 2) (by linarith)
  have hEtail : ENNReal.ofReal (3 * Cev * Real.exp (-((P + 1) * Real.log 3 * ((N₁ : ℝ) + N₂ + 2)))) ≤
      ENNReal.ofReal (3 * Cev * Real.exp (-((p + 1) * Real.log 3 * ((N₁ : ℝ) + N₂ + 2)))) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show p + 1 ≤ P + 1 by linarith) (by linarith)) (by linarith))
  have hS := exjwin_measurable_flat M Cδ₀ e' w hn hp0.le
  have hH := exjwin_measurable_osc M x₀ (-N₁ + g + jd + 4) ξ p hUsub
  refine (exjwin_assemble M (-N₁ + g) Q hG
    (c := ENNReal.ofReal Cpg * S₀)
    (A := ENNReal.ofReal (Cdet * (Cev * (1 + ((N₁ : ℝ) + N₂ + 2)) ^ 6) ^ 5 *
      (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) / 2)) ^ p)
    (B := ENNReal.ofReal ((K * (3 : ℝ) ^ (-(-(N₁ + N₂)))) ^ p))
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hS hH hcond _ hGc (hE.trans hEtail) ?_
    (fun ω ↦ ENNReal.ofReal_le_ofReal (exjwin_face M.nu_pos hw hn hs0 hcar he hξ hp0.le ω))).trans ?_
  · filter_upwards [exjwin_coeff_agree M (-N₁ + g) Q] with q hag hq1 hqE
    simp only [not_or, not_lt] at hqE
    exact hdet q.1 q.2 hag ξ hqE.1 hqE.2.1 hqE.2.2
  · set I := ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube x₀ (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p ∂M.P.toMeasure with hI
    have hNR : (0 : ℝ) ≤ (N₁ : ℝ) + N₂ := by linarith
    have hgl : 2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2) ≤ (g : ℝ) := by
      have h1 := Int.le_ceil (2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2))
      have h2 : ((⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ : ℤ) : ℝ) ≤ (g : ℝ) := by
        change _ ≤ (((h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ : ℤ) : ℝ)
        push_cast
        linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      linarith
    have hmain : (Cdet * Cev ^ 5) ^ p * Cpg ≤ Cmain := by
      refine mul_le_mul_of_nonneg_right ?_ hCpg.le
      exact (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp0.le).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpP)
    have htail : K ^ p * (2 * Real.exp (a * (1 + a / csg)) + 3 * Cev) ≤ Ctail := by
      have hKp : K ^ p ≤ (max 1 K) ^ P :=
        (Real.rpow_le_rpow hK0.le (le_max_right _ _) hp0.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpP)
      have ha0 : 0 ≤ a := by dsimp [a]; positivity
      have haP : a ≤ aP := mul_le_mul_of_nonneg_right hpP (by linarith)
      unfold Ctail
      gcongr
    have hAc : ENNReal.ofReal (Cdet * (Cev * (1 + ((N₁ : ℝ) + N₂ + 2)) ^ 6) ^ 5 *
        (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) / 2)) ^ p * (ENNReal.ofReal Cpg * S₀ * I) ≤
        ENNReal.ofReal (C' * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) * (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
          S₀ * I := by
      rw [show ∀ x y z w : ℝ≥0∞, x * (y * z * w) = x * y * z * w from fun x y z w ↦ by ring,
        exjwin_A_eq hCdet.le hCev.le (by linarith) hp0.le]
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      rw [show (1 : ℝ) + ((N₁ : ℝ) + N₂ + 2) = (N₁ + N₂ : ℝ) + 3 by ring,
        show ((d : ℝ) + γ) * (g : ℝ) / 2 * p = ((d : ℝ) + γ) * (g : ℝ) * p / 2 by ring]
      exact (mul_le_mul_of_nonneg_right (hmain.trans (le_max_left _ _)) (by positivity)).trans_eq (by ring)
    have hBt : ENNReal.ofReal ((K * (3 : ℝ) ^ (-(-(N₁ + N₂)))) ^ p) *
        (ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) +
          ENNReal.ofReal (3 * Cev * Real.exp (-((p + 1) * Real.log 3 * ((N₁ : ℝ) + N₂ + 2))))) ≤
        ENNReal.ofReal C' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (htail.trans (le_max_right _ _)))
      rw [neg_neg, show ((3 : ℝ) ^ (N₁ + N₂)) = (3 : ℝ) ^ (((N₁ : ℝ) + N₂)) by
        rw [← Real.rpow_intCast]; push_cast; rfl]
      exact exjwin_tail_arith hcsg hγ4 hp0.le hK0.le hCev.le hNR hgl
    exact add_le_add hAc hBt

/-- The window and exceptional-event comparison from the conditional flat-observable
estimate. The event tail uses the upper endpoint `P` of the order interval. -/
theorem exjwin_window_of_cond (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ csg : ℝ) (hcsg : 0 < csg)
    (jd cd : ℕ) (Cδ₀ : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ P : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ P →
    ∀ Cpg : ℝ, 0 < Cpg → ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 1 ≤ p → p ≤ P →
    (
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂),
      let h := (blockLength κ γ).toNat
      let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
      (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
      molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
        cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
      ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
      let Qs := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd)
      let Us := cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)
      let 𝒢 := sigmaGT M (-N₁ + g) ⊔ sigmaLE M (-N₁ + g) Qsᶜ
      w.carrier ⊆ Qs ∧ Us ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) ∧
      ∃ G : Set (ℤ → ShellField d), MeasurableSet[𝒢] G ∧
        completedLaw M Gᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
        ∀ᵐ ω ∂completedLaw M, ω ∈ G →
          condLExp 𝒢 (completedLaw M)
            (flatObservable (sigmaBar M) Cδ₀ M.nu (-(N₁ + N₂)) e' p 0 w) ω ≤
            ENNReal.ofReal Cpg * structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega)) →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
    molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
      cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
      cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
          (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
          structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation
            (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
          ∂M.P.toMeasure +
        ENNReal.ofReal C := by
  obtain ⟨γ₀, hγ₀, HW⟩ := exjwin_window_of_majorant d hd cstar hcstar κ csg hcsg jd Cδ₀
  refine ⟨γ₀, hγ₀, fun {γ P} hγ hγ₁ hP Cpg hCpg ↦ ?_⟩
  obtain ⟨C, hC, HW⟩ := HW hγ hγ₁ hP Cpg hCpg
  refine ⟨C, hC, fun {p} hp1 hpP H4 ↦ ?_⟩
  intro M hM hrot N₁ N₂ h₁ h₂ h g hh hgc hmol e' ξ he hξ w hw hws hI zs hzs
  exact HW hp1 hpP M hM hrot N₁ N₂ h₁ h₂ e' ξ he hξ w hw hws zs _
    (H4 M hM hrot N₁ N₂ h₁ h₂ hh hgc hmol e' he w hw hws hI zs hzs)

theorem exjwin_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ jd cd : ℕ, 1 ≤ jd ∧ 2 ≤ cd ∧ ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
    let h := (blockLength κ γ).toNat
    let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
    (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
    molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
    ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
      cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
    ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
      cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
          (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
          structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation
            (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
          ∂M.P.toMeasure +
        ENNReal.ofReal C := by
  obtain ⟨csg, hcsg, -, jd, cd, hjd, hcd, H1⟩ := exmax_cond d hd
  obtain ⟨Cδ₀, -, H2⟩ := H1 (cstar := cstar) (κ := κ) hcstar hκ
  obtain ⟨c, hc, γ₁, hγ₁, H3⟩ := H2 Cδ₀ le_rfl
  obtain ⟨γ₂, hγ₂, Hwin⟩ := exjwin_window_of_cond d hd cstar hcstar κ csg hcsg.1 jd cd Cδ₀
  refine ⟨jd, cd, hjd, hcd, c, min γ₁ γ₂, hc.1, lt_min hγ₁.1 hγ₂, fun {γ p} hr ↦ ?_⟩
  obtain ⟨hγ, hγmin, hp, hpc⟩ := hr
  obtain ⟨Cpg, hCpg, H⟩ := H3 (γ := γ) (p := p) ⟨hγ, hγmin.trans (min_le_left _ _), hp, hpc⟩
  obtain ⟨C, hC, HC⟩ := Hwin (P := p) hγ (hγmin.trans (min_le_right _ _)) (by linarith) Cpg hCpg
  exact ⟨C, hC, HC (by linarith) le_rfl H⟩

end IntermittentField
