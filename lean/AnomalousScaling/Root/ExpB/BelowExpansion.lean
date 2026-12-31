module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.ExpB.CubeFamilies
import AnomalousScaling.Root.ExpB.NearInverse
import AnomalousScaling.Root.ExpA.Assembly
import AnomalousScaling.Root.ExpA.Polynomial
import AnomalousScaling.Root.Near.NearFamilies
import AnomalousScaling.Root.Moments.Weights
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The expansion of the near maximum below the root (07:328–334, 348) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise

namespace AnomalousScaling.Root

/-- Below the root, one cubic controls every near cube at that level. -/
theorem root_nearBelow_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar s₀ : ℝ}
    (hcstar : 0 < cstar) (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ B₀ γ₀ : ℝ, 0 < B₀ ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (V : Window d) (cV L l : ℤ), V.scale ≤ cV → V.scale ≤ L → l < V.scale →
          ∀ (S : Finset (Vec d)),
            (∀ x ∈ S, ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) →
            (∀ x ∈ S, V.IsNear (rotCube (V.rot : Mat d) x l)) →
            ∀ (CX δcnt ε₀ rs : ℝ), 0 ≤ rs → ∀ (h : ℕ) (T : Finset ℤ),
              let Y := fun ω ↦ (⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l l L ω) ^
                (1 / 2 : ℝ)
              ∃ E : RootExpansion M M.nu M.gamma (fun k ↦ Annealed.sigmaBar M k)
                  CX δcnt ε₀ h T V cV s₀ rs (Option (Fin 3)) Y,
                (∀ j, (E.index j).rate = 0 ∧
                  ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                ∀ (P : ℝ) (prof : ℕ → ℝ≥0∞), 0 ≤ P → prof 0 ≤ ENNReal.ofReal P →
                  ∀ q : ℝ, 1 ≤ q → q * M.gamma ≤ 1 →
                    E.norm CX prof (ENNReal.ofReal q) ≤ ENNReal.ofReal
                      ((2 + B₀ * (1 + 3 * (P + P ^ 2 + P ^ 3))) *
                        (3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ))) := by
  obtain ⟨C, hC, hpoint⟩ := root_nearBelow_inverseEllipticity_le d hd hs₀ hs₀'
  obtain ⟨CB, γB, hCB, hγB, hsize⟩ := root_near_size d hd hcstar
  obtain ⟨_, γS, _, hγS, hcomp⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨C * (136 * CB ^ 4), min γB γS, by positivity, lt_min hγB hγS, ?_⟩
  intro M hM hγ V cV L l hcV hL hl S hgrid hnear CX δ ε rs hrs h T Y
  let σ (k : ℤ) : ℝ := Annealed.sigmaBar M k
  let w := ENNReal.ofReal ((3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ)))
  let B (ω : ℤ → ShellField d) := ENNReal.ofReal ((σ V.scale)⁻¹ *
    (3 : ℝ) ^ (M.gamma * (V.scale : ℝ))) *
      V.radius M.gamma (fun y ↦ coeffField M.nu L ω y - coeffField M.nu cV ω y)
  let cExp := rootCountExp M.nu σ CX δ ε h T V cV
  let error := rootError M.nu M.gamma σ V cV s₀ rs
  let atom : RootAtom := (.plus, true)
  let f₀ (ω : ℤ → ShellField d) := w * (2 + ENNReal.ofReal C * ((1 + B ω) ^ 3 * B ω))
  let f (ω : ℤ → ShellField d) := w * (ENNReal.ofReal C * 3 * (1 + B ω) ^ 3)
  obtain ⟨hBo, _, hBmo⟩ := hsize M hM (hγ.trans (min_le_left _ _)) V cV L hcV hL
  have hw : 1 ≤ w := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num)
      (mul_nonneg hs₀.le (by exact_mod_cast sub_nonneg.2 hl.le)))
  have hσ := (hcomp M hM (hγ.trans (min_le_right _ _)) l V.scale hl.le).2.1
  have hB3 : Measurable[outsideSigma M V] (fun ω ↦ (1 + B ω) ^ 3) :=
    (measurable_const.add hBo).pow_const (3 : ℕ)
  have hf₀ : Measurable[outsideSigma M V] f₀ :=
    (measurable_const.add ((hB3.mul hBo).const_mul _)).const_mul _
  have hf : Measurable[outsideSigma M V] f := (hB3.const_mul _).const_mul _
  have hy (ω : ℤ → ShellField d) :
      Y ω ≤ f₀ ω + f ω *
        (error (atom, 0) ω + error (atom, 0) ω ^ 2 + error (atom, 0) ω ^ 3) := by
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    change (⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l l L ω) ^ (1 / 2 : ℝ) ≤ _
    rw [← ENNReal.orderIsoRpow_apply _ hh, (ENNReal.orderIsoRpow _ hh).map_iSup]
    refine iSup_le fun x ↦ ?_
    obtain ⟨z, hz⟩ := hgrid x x.property
    have hn := hnear x x.property
    rw [hz] at hn
    have h := hpoint M.nu_pos M.gamma σ V (Annealed.sigmaBar M V.scale).2
      cV L l hl hσ z rs hrs ω hn
    let e := error (atom, 0) ω
    have he : e = canonicalError M.nu M.gamma σ V cV .plus s₀ rs ω := by
      simp only [e, error, rootError, atom, ite_true, pow_zero, one_mul]
    have hnell : 0 ≤ lowerEllipticity (1 / 8) (.finite 2) (V.rot : Mat d) (x : Vec d) l
        (coeffField M.nu L ω) := by
      unfold lowerEllipticity
      exact Homogenization.Book.Ch02.lambdaSq_nonneg _ _ (by norm_num) (by norm_num)
    have hcost : rootInverseEllipticity M (V.rot : Mat d) x l l L ω ^ (1 / 2 : ℝ) ≤
        2 + w * ENNReal.ofReal C * ((1 + B ω + e) ^ 2 * (B ω + e)) := by
      unfold rootInverseEllipticity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Annealed.sigmaBar M l).2.le
        (inv_nonneg.2 hnell)) hh.le, ← Real.sqrt_eq_rpow, hz]
      rw [← he, ENNReal.ofReal_mul hC.le] at h
      simpa only [B, w, mul_assoc, mul_comm (ENNReal.ofReal C) w] using h
    change rootInverseEllipticity M (V.rot : Mat d) x l l L ω ^ (1 / 2 : ℝ) ≤ _
    refine hcost.trans ?_
    have hpoly : (1 + B ω + e) ^ 2 * (B ω + e) ≤
        (1 + B ω) ^ 3 * B ω + 3 * (1 + B ω) ^ 3 * (e + e ^ 2 + e ^ 3) := by
      refine le_trans (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 1 + B ω from le_self_add)) ?_
      simpa only [← mul_assoc] using rootCubic_bound (B ω) e
    have htwo : (2 : ℝ≥0∞) ≤ w * 2 := le_mul_of_one_le_left' hw
    refine (add_le_add htwo (mul_le_mul_right hpoly _)).trans_eq ?_
    dsimp only [f₀, f, e]
    ring
  obtain ⟨E, hE, hnorm⟩ := exists_root_cubic (μ := completedLaw M) (countExp := cExp)
    (error := error) (Y := Y) atom hf₀ hf (ae_of_all _ hy)
  refine ⟨E, hE, ?_⟩
  intro P prof hP hprof q hq hqγ
  have hq0 := zero_lt_one.trans_le hq
  have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hBm : Measurable[completedSigma M] B := hBo.mono (outsideSigma_le_completedSigma M V) le_rfl
  have hBAE : AEMeasurable B M.P.toMeasure :=
    (show NullMeasurable B M.P.toMeasure from hBm).aemeasurable
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hBq (r : ℝ) (hr : 1 ≤ r) : eLpNorm B (ENNReal.ofReal r) (completedLaw M) ≤
      ENNReal.ofReal (CB * Real.sqrt (r * M.gamma)) := by
    rw [eLpNorm_completedLaw M hBAE]
    exact hBmo r hr
  have h4q : 1 ≤ 4 * q := by linarith only [hq]
  obtain ⟨hZ, hG⟩ := rootCubic_moments (μ := completedLaw M) hBm hCB hq
    hqγ (hBq q hq) (hBq (4 * q) h4q)
  let G : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ (1 + B ω) ^ 3
  let Z : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ G ω * B ω
  have hGm : Measurable G := hB3.mono (outsideSigma_le_completedSigma M V) le_rfl
  have hZm : Measurable Z := hGm.mul hBm
  have hZ' : eLpNorm Z (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (136 * CB ^ 4) :=
    hZ.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.2 hqγ)))
  have hf₀' : eLpNorm f₀ (ENNReal.ofReal q) (completedLaw M) ≤
      w * (2 + ENNReal.ofReal C * ENNReal.ofReal (136 * CB ^ 4)) := by
    let g : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal C * Z ω
    let two : (ℤ → ShellField d) → ℝ≥0∞ := fun _ ↦ 2
    have hgm : Measurable g := hZm.const_mul _
    change eLpNorm (fun ω ↦ w * (two + g) ω) _ _ ≤ _
    rw [rootMoment_const_mul (measurable_const.add hgm) hq0]
    refine mul_le_mul_right ((eLpNorm_add_le hq').trans ?_) _
    rw [show eLpNorm two (ENNReal.ofReal q) (completedLaw M) = 2 from
      by
        change eLpNorm (fun _ ↦ (2 : ℝ≥0∞)) _ (completedLaw M) = _
        rw [eLpNorm_const (2 : ℝ≥0∞) (by simp [hq0]) (IsProbabilityMeasure.ne_zero _)]
        simp, show eLpNorm g (ENNReal.ofReal q) (completedLaw M) =
      ENNReal.ofReal C * eLpNorm Z (ENNReal.ofReal q) (completedLaw M) from rootMoment_const_mul hZm hq0 _]
    exact add_le_add_right (mul_le_mul_right hZ' _) _
  have hf' : eLpNorm f (ENNReal.ofReal q) (completedLaw M) ≤
      w * (ENNReal.ofReal C * 3 * ENNReal.ofReal (136 * CB ^ 4)) := by
    change eLpNorm (fun ω ↦ w * (ENNReal.ofReal C * 3 * G ω)) _ _ ≤ _
    rw [rootMoment_const_mul (hGm.const_mul (ENNReal.ofReal C * 3)) hq0,
      rootMoment_const_mul hGm hq0]
    exact mul_le_mul_right (mul_le_mul_right hG _) _
  rw [hnorm]
  let u := ENNReal.ofReal P
  have hpowers : prof 0 + (prof 0) ^ 2 + (prof 0) ^ 3 ≤ u + u ^ 2 + u ^ 3 :=
    add_le_add (add_le_add hprof (pow_le_pow_left' hprof 2)) (pow_le_pow_left' hprof 3)
  refine (add_le_add hf₀' (mul_le_mul' hpowers hf')).trans_eq ?_
  have hB : 0 ≤ C * (136 * CB ^ 4) := by positivity
  have hSum : 0 ≤ P + P ^ 2 + P ^ 3 := by positivity
  have hFac : 0 ≤ 1 + 3 * (P + P ^ 2 + P ^ 3) := by positivity
  have hterm : 0 ≤ C * (136 * CB ^ 4) * (1 + 3 * (P + P ^ 2 + P ^ 3)) := mul_nonneg hB hFac
  conv_rhs =>
    rw [ENNReal.ofReal_mul (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) hterm),
      ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) hterm,
      ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hSum),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_add (add_nonneg hP (sq_nonneg _)) (pow_nonneg hP 3),
      ENNReal.ofReal_add hP (sq_nonneg _), ENNReal.ofReal_pow hP, ENNReal.ofReal_pow hP,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  change _ = _ * w
  dsimp only [u]
  ring

end AnomalousScaling.Root
