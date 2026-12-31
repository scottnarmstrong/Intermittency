module

public import AnomalousScaling.Root.Moments.Centre
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Root.Moments.Perturbed
import AnomalousScaling.Root.Moments.Cubic
import AnomalousScaling.Root.Moments.Maximum
import AnomalousScaling.Root.Moments.Levels
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Error moments when the cutoff is at or above the observation scale

AZ 07:241–247. The cutoff increment is centred on the observation cube,
and the radius estimate on a neighbourhood controls its size on the cube.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem rootMoment_skewSize_restrict {Q U : Set (Vec d)} (hQU : Q ⊆ U)
    (σ : ℝ) (i : ℤ) (K : Vec d → Mat d) :
    skewSize σ i Q K ≤ skewSize σ i U K := by
  have hμ : volume.restrict Q ≤ volume.restrict U := Measure.restrict_mono hQU le_rfl
  unfold skewSize
  gcongr <;> exact essSup_mono_measure' hμ

/-- The matching and higher cutoff case of the root moment bound. -/
theorem rootMoment_ultraviolet (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C A γ₀ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (i L : ℤ), i ≤ L → ∀ (s : ℝ), s ∈ Set.Icc s₀ (1 / 4) →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (q : ℝ),
            1 ≤ q → q ≤ (A * γ)⁻¹ →
              eLpNorm (fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
                (Annealed.sigmaBar M i))) (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨CE, γE, hCE, hγE, hEmom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨CB, γB, hCB, hγB, hBmom⟩ := root_near_size d hd hcstar
  obtain ⟨CP, hCP, hpert⟩ := rootMoment_perturb_centred (d := d) hd
  obtain ⟨_, _, hRadius⟩ := rootNear_eLpNorm_radius_le d
  let r := s₀ / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr32 : r ≤ 1 / 32 := by dsimp only [r]; linarith only [hs₀']
  let C₀ := CE * r⁻¹ + CB
  have hC₀ : 0 ≤ C₀ := by
    exact add_nonneg (mul_nonneg (zero_le_one.trans hCE) (inv_nonneg.mpr hr.le))
      (zero_le_one.trans hCB)
  let C := 1 + CP * r⁻¹ * (4 * (C₀ + 8 * C₀ ^ 3))
  let A := 3 * CE
  have hE0 := zero_lt_one.trans_le hCE
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCE]
  refine ⟨C, A, min (min γE γB) (s₀ / 16),
    le_add_of_nonneg_right (by positivity), hA,
    ⟨lt_min (lt_min hγE.1 hγB) (by positivity),
      (min_le_left _ _).trans ((min_le_left _ _).trans hγE.2)⟩,
    fun γ M hM hrot hγ₀ i L hiL s hs R hR x q hq hqA ↦ ?_⟩
  let R₀ : Mat d := 1
  have hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  let σ : ℝ := Annealed.sigmaBar M i
  have hσ : 0 < σ := Provider.Orlicz.sigmaBar_pos M i
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hq0 := zero_lt_one.trans_le hq
  have hqInv := hqA.trans (inv_anti₀ hγ (le_mul_of_one_le_left hγ.le hA))
  have hqγ : q * γ ≤ 1 := (le_div_iff₀ hγ).1 (by simpa only [one_div] using hqInv)
  have hq3 : 3 * q ≤ (CE * γ)⁻¹ := by
    have hqA' : q ≤ 1 / (A * γ) := by simpa only [one_div] using hqA
    have h := (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hA) hγ)).1 hqA'
    rw [← one_div, le_div_iff₀ (mul_pos hE0 hγ)]
    dsimp only [A] at h
    linarith only [h, show 3 * q * (CE * γ) = q * (3 * CE * γ) by ring]
  let X (s' : ℝ) (ω : Cutoff.ShellSeq d) : ℝ≥0∞ :=
    ENNReal.ofReal (homogErrorS s' R₀ 0 i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R₀ 0 i L ω) σ)
  have hXm {s'} (hs' : 0 < s') : Measurable (X s') :=
    ENNReal.measurable_ofReal.comp (measurable_rootAdjustedError M.nu_pos hR₀ 0 i L hs' hσ)
  have hmp : MeasurePreserving (envPull R x) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull R x, map_envPull M hrot hR x⟩
  have hspos := hs₀.trans_le hs.1
  have hLaw : (fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω) σ)) =
      X s ∘ envPull R x := funext fun ω ↦ congrArg ENNReal.ofReal
    (rootAdjustedError_pull M.nu hR x i L ω s σ)
  rw [hLaw, eLpNorm_comp_measurePreserving (hXm hspos).aestronglyMeasurable hmp]
  refine (eLpNorm_mono_enorm (g := X r) (hXm hspos).aestronglyMeasurable fun ω ↦ ?_).trans ?_
  · simp only [enorm_eq_self, X]
    exact ENNReal.ofReal_le_ofReal (homogErrorS_antitone hr
      ((show r ≤ s₀ by dsimp only [r]; linarith only [hs₀]).trans hs.1) R₀ 0 i _ σ)
  let V : Window d := ⟨⟨R₀, hR₀⟩, 0, i, 0, by ext j; simp⟩
  let Q := rotCube R₀ 0 i
  let U := V.nbhd (rhoC d + 3)
  let K (ω : Cutoff.ShellSeq d) (z : Vec d) := coeffField M.nu L ω z - coeffField M.nu i ω z
  let B (ω : Cutoff.ShellSeq d) : ℝ≥0∞ :=
    ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (M.gamma * (i : ℝ))) * V.radius M.gamma (K ω)
  let E (ω : Cutoff.ShellSeq d) : ℝ≥0∞ :=
    ENNReal.ofReal (homogErrorS r R₀ 0 i (coeffField M.nu i ω).toFun σ)
  have hQ := isOpenBoundedConvexDomain_rotCube hR₀ (0 : Vec d) i
  have hQ' := rotCube_isDomain hR₀ (0 : Vec d) i
  have hQU : Q ⊆ U := by
    intro z hz
    refine ⟨z, hz, ?_⟩
    have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
    simp only [sub_self, Homogenization.Book.Ch02.vecNorm, WithLp.toLp_zero, norm_zero]
    unfold rhoC rho2
    exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hdpos)) (zpow_pos three_pos _)
  have hKQ ω := rootNear_isSkewW2Infty M.nu L i ω hQ.convex hQ'.2.1
  have hKU ω : IsSkewW2Infty U (K ω) :=
    rootNear_isSkewW2Infty M.nu L i ω (rootNear_convex_nbhd V (rhoC d + 3))
      (rootNear_isBounded_nbhd V (rhoC d + 3))
  have hBfin ω : B ω ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rootNear_radius_ne_top V M.gamma (hKU ω))
  have hBa : AEStronglyMeasurable B M.P.toMeasure :=
    ((hRadius M V M.nu L i hiL le_rfl q hq).1.aemeasurable.const_mul _).aestronglyMeasurable
  let B' := hBa.mk B
  have hB'm := hBa.stronglyMeasurable_mk.measurable
  let Y := E + B'
  have hEm : Measurable E :=
    ENNReal.measurable_ofReal.comp (measurable_rootHomogError M hR₀ _ _ _ hr hσ)
  have hYm : Measurable Y := hEm.add hB'm
  have hYmom (m : ℝ) (hm : 1 ≤ m) (hm' : m ≤ (CE * γ)⁻¹) :
      eLpNorm Y (ENNReal.ofReal m) M.P.toMeasure ≤ ENNReal.ofReal (C₀ * Real.sqrt (m * γ)) := by
    have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm
    have hγE' := hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hγB' := hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hγr : 8 * γ ≤ r := by
      have hh := hγ₀.trans (min_le_right _ _)
      dsimp only [r]
      linarith only [hh]
    have hEl := rootMoment_lp_le hEm (zero_lt_one.trans_le hm)
      ((hEmom γ M hM hrot hγE' i r ⟨hγr, hr32.trans (by norm_num)⟩ R₀ hR₀ 0).2 m hm hm')
    have hBl : eLpNorm B (ENNReal.ofReal m) M.P.toMeasure ≤
        ENNReal.ofReal (CB * Real.sqrt (m * γ)) := by
      rw [← hM.1]
      exact (hBmom M hM.2.1 (hM.1.trans_le hγB') V i L le_rfl hiL).2.2 m hm
    rw [eLpNorm_congr_ae hBa.ae_eq_mk] at hBl
    refine (eLpNorm_add_le hm1).trans ((add_le_add hEl hBl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C₀]
    ring
  have hpoly := rootMoment_cubic_le hYm hq hC₀ hqγ
    (hYmom q hq ((by linarith only [hq] : q ≤ 3 * q).trans hq3))
    (hYmom (3 * q) (by linarith only [hq]) hq3)
  have hpoint : ∀ᵐ ω ∂M.P.toMeasure, X r ω ≤ ENNReal.ofReal (CP * r⁻¹) *
      ((1 + Y ω) ^ 2 * Y ω) := by
    filter_upwards [hBa.ae_eq_mk] with ω hω
    let a : CoeffField d := (coeffField M.nu i ω).toFun
    have ha := coeffField_isUniformlyElliptic M.nu_pos i ω hQ'.2.1
    have he : (fun z ↦ a z + (K ω z - volumeAverageMat Q (K ω))) =
        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R₀ 0 i L ω) := by
      funext z
      simp only [rootCutoffShift, ite_eq_left hiL, K, Q, a]
      abel
    have hb := he.symm ▸ rootAdjusted_elliptic M.nu_pos hR₀ 0 i L ω
    have hp := hpert hR₀ i hr hr32 hσ ha hb (hKQ ω)
    rw [he] at hp
    have hsize := (rootMoment_skewSize_restrict hQU σ i (K ω)).trans
      (rootNear_skewSize_le V M.gamma hσ (K ω))
    have hsize0 := ne_top_of_le_ne_top (hBfin ω) hsize
    let b := (skewSize σ i Q (K ω)).toReal
    let e := homogErrorS r R₀ 0 i a σ
    have he0 : 0 ≤ e := homogErrorS_nonneg hr ..
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hY : ENNReal.ofReal (e + b) ≤ Y ω := by
      rw [ENNReal.ofReal_add he0 hb0, show ENNReal.ofReal b = skewSize σ i Q (K ω) from
        ENNReal.ofReal_toReal hsize0]
      exact add_le_add_right (hsize.trans_eq hω) _
    refine (ENNReal.ofReal_le_ofReal hp).trans ?_
    have he1 : 0 ≤ 1 + e + b := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (sq_nonneg _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow he1,
      show 1 + e + b = 1 + (e + b) by ring, ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_one, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (add_le_add_right hY 1) 2) hY) _
  have hP : Measurable fun ω ↦ (1 + Y ω) ^ 2 * Y ω :=
    ((measurable_const.add hYm).pow_const (2 : ℕ)).mul hYm
  refine (eLpNorm_mono_enorm_ae (g := fun ω ↦ ENNReal.ofReal (CP * r⁻¹) * ((1 + Y ω) ^ 2 * Y ω))
    (hXm hr).aestronglyMeasurable (hpoint.mono fun ω hω ↦ by
      simpa only [enorm_eq_self] using hω)).trans ?_
  rw [rootMoment_const_mul hP hq0]
  refine (mul_le_mul_right hpoly _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; nlinarith only [Real.sqrt_nonneg (q * γ)])

end AnomalousScaling.Root
