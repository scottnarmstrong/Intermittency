module

public import LagrangianIntermittency.Decay.Low.Frequencies
public import AnomalousScaling.Frozen.Defs.IsShellModel
import LagrangianIntermittency.Decay.Bind.Pointwise
import SpontaneousStochasticity.Viscous.Exist.Representative

/-!
# The mean square over the environment and the cube (Proposition 4.8, Step 6)

`sections/12-decay.tex:82`: `‖P_{t_*} g‖² ≤ 4` off the good event `𝒢`, and the per-sample bound
`lldec_pointwise` on `𝒢`, integrated against the bounds `e.decay.average`, `e.decay.gauss`,
`e.decay.mid` and `e.decay.high`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ρ χ₀ : ℝ → ℝ}

/-- `𝔼 ‖P_{t_*} g‖²_U / |U| ≤ 4 ℙ[𝒢ᶜ] + (2 + 8R₁/π) a + (8R₁/π) b + (2/π) (c + h)`, where `a`, `b`,
`c` and `h` bound the mean squares of `g_ρ − g`, of `I_ϑ` for `|ϑ| ≤ R₁`, and the intermediate and
high frequencies. -/
theorem lldec_average (M : ABKModel d) {cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (m : ℤ) (z : Vec d) {r : ℝ} (hr : 0 < r) {g : (ℤ → ShellField d) → Vec d → ℝ}
    (hg : Measurable (Function.uncurry g)) (hC : ∀ ω y, ‖g ω y‖ ≤ 2)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0)
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (hχmid : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), χ₀ t = 1) {T R₁ Λ : ℝ} (hT : 0 < T) (hR : 0 ≤ R₁)
    {G : Set (ℤ → ShellField d)} (hG : MeasurableSet G) (hGreg : G ⊆ OmegaReg d γ)
    {p a b c h : ℝ} (hp : 0 ≤ p) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hh0 : 0 ≤ h)
    (hpG : M.P.toMeasure Gᶜ ≤ ENNReal.ofReal p)
    (ha : ∫⁻ ω, (volume (openCube z r))⁻¹ * (∫⁻ x in openCube z r, ENNReal.ofReal
        ((lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ (g ω) 0 x - g ω x) ^ 2))
        ∂M.P.toMeasure ≤ ENNReal.ofReal a)
    (hb : ∀ ϑ ∈ Set.Icc (-R₁) R₁, ∫⁻ ω, (∫⁻ x in openCube z r, ENNReal.ofReal
        (‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) χ₀ T (g ω) ϑ x‖ ^ 2))
        ∂M.P.toMeasure ≤ volume (openCube z r) * ENNReal.ofReal b)
    (hmid : ∫⁻ ω in G, ENNReal.ofReal (T⁻¹ * ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ Λ},
        ∫ x in openCube z r, ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ (g ω)
          (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2) ∂M.P.toMeasure ≤
      ENNReal.ofReal (c * volume.real (openCube z r)))
    (hhigh : ∀ ω ∈ G, T⁻¹ * (∫ μ in {μ : ℝ | Λ < |μ|},
        ∫ x in openCube z r, ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ (g ω)
          (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2) ≤ h * volume.real (openCube z r)) :
    ∫⁻ ω, (volume (openCube z r))⁻¹ * (∫⁻ x in openCube z r, ENNReal.ofReal
        (killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) T.toNNReal (g ω) x ^ 2))
        ∂M.P.toMeasure ≤
      ENNReal.ofReal (4 * p + (2 + 8 * R₁ / Real.pi) * a + 8 * R₁ / Real.pi * b +
        2 / Real.pi * (c + h)) := by
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩ with hν
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hne : (openCube z r).Nonempty :=
    ⟨z, fun _ _ ↦ ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩⟩
  have hV0 : volume (openCube z r) ≠ 0 := (hQ.measure_pos volume hne).ne'
  have hgm (ω : ℤ → ShellField d) : Measurable (g ω) := hg.comp measurable_prodMk_left
  set V : ℝ≥0∞ := volume (openCube z r) with hVdef
  set Vr : ℝ := volume.real (openCube z r) with hVr
  have hVr0 : 0 ≤ Vr := measureReal_nonneg
  have hVV : V = ENNReal.ofReal Vr := (ENNReal.ofReal_toReal hfin).symm
  have hπ := Real.pi_pos
  set α : ℝ := 2 + 8 * R₁ / Real.pi with hα
  have hα0 : 0 ≤ α := by positivity
  -- the squared averaging error and the low frequencies
  set u : (ℤ → ShellField d) → Vec d → ℝ := fun ω x ↦
    lldec1a_avg hd hγ ν m ω (openCube z r) ρ (g ω) 0 x with hu
  have hum : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ u q.1 q.2 :=
    (lldec1a_measurable_avg_joint hd hγ ν m M hM hc hQ hρ.continuous.measurable hg hC).comp
      (f := fun q : (ℤ → ShellField d) × Vec d ↦ ((q.1, (0 : ℝ)), q.2)) (by fun_prop)
  set D : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ∫⁻ x in openCube z r, ENNReal.ofReal ((u ω x - g ω x) ^ 2) with hD
  have hDm : Measurable D :=
    (((hum.sub hg).pow_const 2).ennreal_ofReal).lintegral_prod_right'
      (ν := volume.restrict (openCube z r))
  set I : ((ℤ → ShellField d) × ℝ) × Vec d → ℝ≥0∞ := fun q ↦ ENNReal.ofReal
    (‖lldec3_I hd hγ ν m q.1.1 (openCube z r) χ₀ T (g q.1.1) q.1.2 q.2‖ ^ 2) with hI
  have hIm : Measurable I := ((lldec3_measurable_I_joint hd hγ ν m M hM hc hQ
    hs.continuous.measurable hg hC).norm.pow_const 2).ennreal_ofReal
  have hIm' : Measurable fun q : (ℤ → ShellField d) × ℝ ↦
      ∫⁻ x in openCube z r, I (q, x) :=
    hIm.lintegral_prod_right' (ν := volume.restrict (openCube z r))
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ∫⁻ ϑ in Set.Icc (-R₁) R₁, ∫⁻ x in openCube z r, I ((ω, ϑ), x) with hX
  have hXm : Measurable X := hIm'.lintegral_prod_right' (ν := volume.restrict (Set.Icc (-R₁) R₁))
  set Mid : (ℤ → ShellField d) → ℝ := fun ω ↦ T⁻¹ * ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ Λ},
    ∫ x in openCube z r, ‖lldec1b_wHat hd hγ ν m ω (openCube z r) ρ (g ω)
      (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 with hMid
  have hMid0 (ω : ℤ → ShellField d) : 0 ≤ Mid ω :=
    mul_nonneg (inv_nonneg.2 hT.le) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  set P : (ℤ → ShellField d) → Vec d → ℝ := fun ω x ↦
    killedIntegral hd hγ ν m ω (openCube z r) T.toNNReal (g ω) x with hP
  have hPb (ω : ℤ → ShellField d) (x : Vec d) : P ω x ^ 2 ≤ 4 := by
    have h2 : |P ω x| ≤ 2 := llmarkov_killedIntegral_norm_le hd hγ ν m ω (hC ω) _ _
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq (by norm_num)
  -- the bound off `𝒢`
  have hoff (ω : ℤ → ShellField d) :
      ∫⁻ x in openCube z r, ENNReal.ofReal (P ω x ^ 2) ≤ 4 * V := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hPb ω x)).trans_eq ?_
    rw [setLIntegral_const, ENNReal.ofReal_ofNat]
  -- the bound on `𝒢`
  have hon (ω : ℤ → ShellField d) (hω : ω ∈ G) :
      ∫⁻ x in openCube z r, ENNReal.ofReal (P ω x ^ 2) ≤
        ENNReal.ofReal α * D ω + ENNReal.ofReal (4 / Real.pi) * X ω +
          ENNReal.ofReal (2 / Real.pi * (h * Vr)) +
          ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (Mid ω) := by
    have hpt := lldec_pointwise hd hγ m ω M z (hGreg hω) hr (hgm ω) (hC ω) hρ hρc hρs hρ0 hρ1 hs
      h0 h1 hχmid hT hR (hhigh ω hω)
    -- integrability
    have iP : IntegrableOn (fun x ↦ P ω x ^ 2) (openCube z r) := by
      refine Integrable.of_bound (((lldec1a_measurable_killed hd hγ ν m ω hQ (hgm ω)).comp
        (measurable_prodMk_left (x := T))).pow_const 2).aestronglyMeasurable 4
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPb ω x
    have iD : IntegrableOn (fun x ↦ (g ω x - u ω x) ^ 2) (openCube z r) := by
      refine Integrable.of_bound (((hgm ω).sub (hum.comp measurable_prodMk_left)).pow_const
        2).aestronglyMeasurable (4 ^ 2) (ae_of_all _ fun x ↦ ?_)
      have h2 : |g ω x| ≤ 2 := hC ω x
      have h3 : |u ω x| ≤ 2 := lldec1b_abs_avg_le hd hγ ν m ω hρ0 hρ1 (hC ω) 0 x
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    obtain ⟨iI, iI'⟩ := lldec3_integrable_sq hd hγ ν m ω (T := T) hQ hfin (hgm ω) (hC ω)
      hs.continuous.measurable h0 h1
    have eP : ∫⁻ x in openCube z r, ENNReal.ofReal (P ω x ^ 2) =
        ENNReal.ofReal (∫ x in openCube z r, P ω x ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal iP (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have eD : ENNReal.ofReal (∫ x in openCube z r, (g ω x - u ω x) ^ 2) = D ω := by
      rw [ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [← neg_sub, neg_sq]
    have eX : ENNReal.ofReal (∫ ϑ in Set.Icc (-R₁) R₁, ∫ x in openCube z r,
        ‖lldec3_I hd hγ ν m ω (openCube z r) χ₀ T (g ω) ϑ x‖ ^ 2) = X ω := by
      rw [ofReal_integral_eq_lintegral_ofReal (iI' _ _)
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ϑ ↦
        ofReal_integral_eq_lintegral_ofReal (iI ϑ) (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [eP, ← eD, ← eX, ← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (hpt.trans_eq (?_ : _ = α * (∫ x in openCube z r,
      (g ω x - u ω x) ^ 2) + 4 / Real.pi * (∫ ϑ in Set.Icc (-R₁) R₁, ∫ x in openCube z r,
        ‖lldec3_I hd hγ ν m ω (openCube z r) χ₀ T (g ω) ϑ x‖ ^ 2) +
      2 / Real.pi * (h * Vr) + 2 / Real.pi * Mid ω))).trans ?_
    · simp only [hMid, hu, hα, ← hν]
      ring
    · exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
  -- integration over the environment
  have hall (ω : ℤ → ShellField d) :
      ∫⁻ x in openCube z r, ENNReal.ofReal (P ω x ^ 2) ≤
        (Gᶜ.indicator (fun _ ↦ 4 * V) ω + ENNReal.ofReal α * D ω +
          ENNReal.ofReal (4 / Real.pi) * X ω + ENNReal.ofReal (2 / Real.pi * (h * Vr))) +
          G.indicator (fun ω ↦ ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (Mid ω)) ω := by
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), Set.indicator_of_mem hω, zero_add]
      exact hon ω hω
    · rw [Set.indicator_of_mem (Set.mem_compl hω)]
      exact (hoff ω).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have iD : ∫⁻ ω, D ω ∂M.P.toMeasure ≤ V * ENNReal.ofReal a := by
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0), mul_comm,
      ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hV0) (Or.inl hfin),
      mul_comm (ENNReal.ofReal a)] at ha
    exact ha
  have iX : ∫⁻ ω, X ω ∂M.P.toMeasure ≤ V * ENNReal.ofReal b * ENNReal.ofReal (2 * R₁) := by
    rw [lintegral_lintegral_swap (by exact hIm'.aemeasurable)]
    refine (setLIntegral_mono' measurableSet_Icc fun ϑ hϑ ↦ hb ϑ hϑ).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  have iMid : ∫⁻ ω, G.indicator
      (fun ω ↦ ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (Mid ω)) ω ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 / Real.pi) * ENNReal.ofReal (c * Vr) := by
    rw [lintegral_indicator hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hmid _
  have hm1 : Measurable fun ω ↦ Gᶜ.indicator (fun _ ↦ 4 * V) ω :=
    measurable_const.indicator hG.compl
  have hm2 : Measurable fun ω ↦ ENNReal.ofReal α * D ω := hDm.const_mul _
  have hm3 : Measurable fun ω ↦ ENNReal.ofReal (4 / Real.pi) * X ω := hXm.const_mul _
  have hm12 : Measurable fun ω ↦ Gᶜ.indicator (fun _ ↦ 4 * V) ω + ENNReal.ofReal α * D ω :=
    hm1.add hm2
  have hm123 : Measurable fun ω ↦ Gᶜ.indicator (fun _ ↦ 4 * V) ω + ENNReal.ofReal α * D ω +
      ENNReal.ofReal (4 / Real.pi) * X ω := hm12.add hm3
  have hm : Measurable fun ω ↦ Gᶜ.indicator (fun _ ↦ 4 * V) ω + ENNReal.ofReal α * D ω +
      ENNReal.ofReal (4 / Real.pi) * X ω + ENNReal.ofReal (2 / Real.pi * (h * Vr)) :=
    hm123.add_const _
  have htot : ∫⁻ ω, (∫⁻ x in openCube z r, ENNReal.ofReal (P ω x ^ 2)) ∂M.P.toMeasure ≤
      V * ENNReal.ofReal (4 * p + α * a + 8 * R₁ / Real.pi * b + 2 / Real.pi * (c + h)) := by
    refine (lintegral_mono hall).trans ?_
    rw [lintegral_add_left hm, lintegral_add_left hm123, lintegral_add_left hm12,
      lintegral_add_left hm1, lintegral_indicator_const hG.compl, lintegral_const_mul _ hDm,
      lintegral_const_mul _ hXm, lintegral_const, measure_univ, mul_one]
    refine (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right hpG _)
      (mul_le_mul_right iD _)) (mul_le_mul_right iX _)) le_rfl) iMid).trans_eq ?_
    rw [hVV, ← ENNReal.ofReal_ofNat 4]
    have h4 : (0 : ℝ) ≤ 4 * Vr := by positivity
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul h4,
      ← ENNReal.ofReal_mul hVr0, ← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hVr0,
      ← ENNReal.ofReal_mul (mul_nonneg hVr0 hb0), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hVr0]
    congr 1
    ring
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0)]
  refine (mul_le_mul_right htot _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hfin, one_mul]

end LagrangianIntermittency.Decay
