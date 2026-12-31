module

public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Robust
import AnomalousScaling.Weighted.RootCor.Corollary
import AnomalousScaling.Weighted.Moments.Normalization
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The unweighted and weighted maximal-observable bounds of Theorem t.wt.moments -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Interfaces AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- AZ §8 (`sections/08-weighted.tex`, the maximal-observable bounds of Theorem `t.wt.moments`):
a window `V` whose own scale is the marked scale `m_b = residueScale n h r b` (`m_a = L₀ + r + a h`)
is a root at its own cutoff, with adapted marked scales. Precisely, there is a finite set `T` of
integers with `IsAdapted n h r b T` (`T` contains `m_1, …, m_b`, and `m_0` if `b = 0`) and
`IsRoot h Nstar V V.scale T` (cutoff `c_V = l_V`, `V.scale ∈ T`, and distinct elements of `T`
differ by at least `h`). The witness is `T = {m_0, …, m_b}`. -/
theorem marked_residue_root {n : ℤ} {h r b Nstar : ℕ} {V : Window d}
    (hV : V.scale = residueScale n h r b) :
    ∃ T : Finset ℤ, IsAdapted n h r b T ∧ IsRoot h Nstar V V.scale T := by
  let T := (Finset.range (b + 1)).image (fun a : ℕ ↦ residueScale n h r a)
  have ht (a : ℕ) (ha : a ≤ b) : residueScale n h r a ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  refine ⟨T, ⟨fun a _ ha ↦ ht a ha, fun _ ↦ ht 0 (Nat.zero_le _)⟩,
    le_rfl, ?_, hV ▸ ht b le_rfl, ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  intro s hs t htm hst
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htm
  have hij : (i : ℤ) - j ≠ 0 := by
    intro he
    apply hst
    rw [sub_eq_zero.mp he]
  rw [show residueScale n h r i - residueScale n h r j = ((i : ℤ) - j) * h by
    unfold residueScale; ring, abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
  exact le_mul_of_one_le_left (Int.natCast_nonneg h) (Int.one_le_abs hij)

theorem robustMax_le_structure_max {p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    {R S : ℝ≥0∞} (hS : ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ S)
    (hR : R ^ (1 / p) ≤ 2 + 2 * ENNReal.ofReal A * S ^ (1 / p)) :
    R ≤ ENNReal.ofReal ((8 / 3 + 2 * A) ^ p) * S := by
  have h34 : ENNReal.ofReal (3 / 4 : ℝ) ≤ S ^ (1 / p) := by
    rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    exact hS
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (8 / 3 : ℝ) * S ^ (1 / p) := by
    calc
      _ = ENNReal.ofReal (8 / 3 : ℝ) * ENNReal.ofReal (3 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ _ := mul_le_mul' le_rfl h34
  have h := hR.trans (add_le_add h2 (le_refl _))
  rw [← add_mul, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity)] at h
  have hp' : 0 ≤ p := hp.le
  rw [← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'] at h
  exact h

private theorem residue_scale_ge {n : ℤ} {h r b : ℕ} :
    n + 2 ≤ residueScale n h r b := by
  have hh : (0 : ℤ) ≤ b * h := by positivity
  unfold residueScale
  omega

private theorem blockLength_toNat_cast {κ γ : ℝ} (hκ : 0 ≤ κ) :
    ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
  Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg _)))

/-- The moments of the maximal observable against the running maximum of the structure functions,
before using almost monotonicity or the Haar bounds, at the orders with `√(pγ) ≤ γ ^ β`. The
constant `C` depends on `d` and `cstar` only. -/
theorem root_moments_of_rarePower
    (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Cδ₀ cb C : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
    ∀ {κ β : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → β ∈ Set.Ioc 0 (1 / 4) →
    ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∀ (Estar : ℝ) (N D : ℕ), splitRareExponent d CX aStar ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      Estar * κ / Real.log 3 + 20 < β * N → Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
      2 * N ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (V : Window d),
      V.scale = residueScale n (blockLength κ M.gamma) r b →
      let h := (blockLength κ M.gamma).toNat
      let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
      let Smax := max (structureFunction M n e e' p (n + 2))
        ((Finset.range b).sup fun a ↦
          structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a))
      (∫⁻ ω, S ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * Smax ∧
      ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
          (rStar cT cstar M.gamma h) ι Y),
        (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
        ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
            (ENNReal.ofReal (2 * p))) ^ p * Smax := by
  obtain ⟨Csl, hCsl, cbl, hcbl, hleaf⟩ := robustMax_root_le_of_rarePower hd hcstar
  obtain ⟨Ctr, hCtr, cbr, hcbr, Cδ₀, hCδ₀, hroot⟩ := wtRoot_of_rarePower d hd hcstar
  obtain ⟨γi, hγi, hinner⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  let A := chiConstant d * Csl
  let L : ℝ := 8 / 3 + 2 * A
  let C := Real.sqrt 8 * Ctr * L
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (zero_le_one.trans hCsl)
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hA]
  have hCtr' : 1 ≤ Real.sqrt 8 * Ctr :=
    one_le_mul_of_one_le_of_one_le (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) hCtr
  refine ⟨Cδ₀, min cbl cbr, C, hCδ₀, ⟨lt_min hcbl.1 hcbr.1, (min_le_left ..).trans hcbl.2⟩,
    one_le_mul_of_one_le_of_one_le hCtr' hL, ?_⟩
  intro κ β hκ hβ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ Estar N D hE hN
    hNβ hNcap hD
  obtain ⟨Cfr, hCfr, hroot⟩ :=
    hroot hκ hs₀ hCX hδcnt hε₀ Nstar aStar D N hNstar hD hE hN hβ hNβ hNcap
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  obtain ⟨γl, hγl, hleaf⟩ := hleaf hκ hβ cT ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  obtain ⟨γr, hγr, hroot⟩ := hroot hCδ ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩ hCt
  refine ⟨min γi (min γl γr), ⟨lt_min hγi.1 (lt_min hγl.1 hγr.1),
    (min_le_left ..).trans hγi.2⟩, ?_⟩
  intro γ p hr hp hpow M hM hrot n e e' he he' r b V hV h S Smax
  have hg := hM.1
  have hκ₀ : 0 ≤ κ := (by norm_num : (0 : ℝ) ≤ 2 / 3).trans hκ.1.le
  have hhM : (h : ℤ) = blockLength κ M.gamma := blockLength_toNat_cast hκ₀
  have hh : (h : ℤ) = blockLength κ γ := hhM.trans (congrArg (blockLength κ) hg)
  have hV' : V.scale = residueScale n h r b := by rw [hhM]; exact hV
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hl := hleaf ⟨hr.1, hr.2.trans ((min_le_right ..).trans (min_le_left ..))⟩ hp hpow
    M hM hrot h hh n r r.isLt e e' he he' b ((b : ℤ) - 1) (by omega)
  have hSmax : ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ Smax :=
    (hinner hr.1 (hr.2.trans (min_le_left ..)) M hM hrot (n := n) le_rfl he he' hp).trans
      (le_max_left ..)
  have hrob := robustMax_le_structure_max hp₀ hA hSmax (by simpa only [hhM] using hl)
  have hweighted : ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
          (rStar cT cstar M.gamma h) ι Y),
        (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
        ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
            (ENNReal.ofReal (2 * p))) ^ p * Smax := by
    intro T cV hT hRootV ι hι Y E hE
    let N := E.norm CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
      (ENNReal.ofReal (2 * p))
    have hrV := hroot ⟨hr.1, hr.2.trans ((min_le_right ..).trans (min_le_right ..))⟩ hp hpow
      M hM hrot h hh n r r.isLt e' he' b V hV' cV T hRootV hT
    rw [← hg] at hrV
    have hrY := hrV Y ι E hE
    have hbound : (∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M) ≤
        (ENNReal.ofReal (Real.sqrt 8 * Ctr) * N) ^ p *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
      simpa only [← hV', ← hg] using hrY
    refine hbound.trans ((mul_le_mul' le_rfl hrob).trans_eq ?_)
    change (ENNReal.ofReal (Real.sqrt 8 * Ctr) * N) ^ p *
      (ENNReal.ofReal (L ^ p) * Smax) = (ENNReal.ofReal C * N) ^ p * Smax
    rw [← mul_assoc, ← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hL) hp₀.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, mul_right_comm,
      ← ENNReal.ofReal_mul (zero_le_one.trans hCtr')]
  refine ⟨?_, hweighted⟩
  obtain ⟨T, hT, hrootV⟩ := marked_residue_root (Nstar := Nstar) hV'
  have hm : Measurable[outsideSigma M V] (fun _ : ℤ → ShellField d ↦ (1 : ℝ≥0∞)) :=
    measurable_const
  have hone := hweighted T V.scale hT hrootV Unit _ (Expansion.ofOutside hm) (by
    simp [Expansion.ofOutside])
  rw [Expansion.norm_ofOutside, eLpNorm_const (μ := completedLaw M) _
    (ENNReal.ofReal_pos.2 (by positivity)).ne' (NeZero.ne (completedLaw M))] at hone
  simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, one_mul, mul_one] at hone
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at hone
  have hS : Measurable S :=
    measurable_maximalObservable M.nu_pos (sigmaBar M) Cδ e' (hV' ▸ residue_scale_ge)
      hp₀.le (fun ω ↦ (continuous_coeffField M.nu V.scale ω).matrix_elem)
      (fun ω ↦ coeffField_add_swap M.nu V.scale ω) fun y _ i j ↦
        (measurable_apply_entry y i j).comp (measurable_coeffField M.nu V.scale)
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ (trim_measurableSet_eq _ hs).trans rfl
  rwa [← lintegral_trim (pi_le_completedSigma M) hS, htrim] at hone

/-- Theorem t.wt.moments(a). Use the expansion of the constant one. -/
theorem weightedMomentsA_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Cδ₀ : ℝ, 1 ≤ Cδ₀ ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (V : Window d),
    V.scale = residueScale n (blockLength κ M.gamma) r b →
    (∫⁻ ω, maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
        ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p * normalization e' p) *
        max (structureFunction M n e e' p (n + 2))
          ((Finset.range b).sup fun a ↦
            structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a)) := by
  intro d hd₀ hd cstar κ hcstar hκ
  obtain ⟨Cδ₀, cb, C, hCδ₀, hcb, hC, hroot⟩ := root_moments_of_rarePower hd hcstar
  obtain ⟨H, hH, hHaar⟩ := exists_normalization_bounds d
  obtain ⟨N, hN, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := κ) (s₀ := 1 / 32768)
    (E := splitRareExponent d 1 32) (β := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨Cδ₀, hCδ₀, ?_⟩
  intro Cδ hCδ
  obtain ⟨Cfr, hCfr, hroot⟩ := hroot hκ ⟨by norm_num, le_rfl⟩ Cδ hCδ cb ⟨hcb.1, le_rfl⟩
    (1 / 4) 1 1 (by norm_num) (by norm_num) le_rfl
    10 32 (1 / 32768) (by norm_num) (by norm_num [Set.mem_Ioc]) _ N (2 ^ 12 * N) le_rfl
    hN hNβ hNcap (Nat.mul_le_mul_right N (by norm_num))
  obtain ⟨γ₀, hγ₀, hroot⟩ := hroot Cfr le_rfl
  refine ⟨C * H, 1, one_le_mul_of_one_le_of_one_le hC hH, ⟨one_pos, le_rfl⟩, ?_⟩
  intro c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b V hV
  obtain ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hγ₀.2 hr
  refine (hroot γ p hγ hp hpow M hM hR n e e' he he' r b V hV).1.trans (mul_le_mul' ?_ le_rfl)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (zero_le_one.trans hC) (zero_le_one.trans hH), mul_assoc]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hC) _)
    (hHaar he' hr.2.2.1).1

omit [NeZero d] in
theorem residue_max_le_of_almostMonotone (M : ABKModel d) {n : ℤ} {e e' : Vec d}
    {p κ : ℝ} {r : Fin (blockLength κ M.gamma).toNat} {K : ℝ} {b : ℕ}
    (hK : K ≤ 2) (hmon : AlmostMonotone M n e e' p κ r K b) :
    max (structureFunction M n e e' p (n + 2))
      ((Finset.range b).sup fun a ↦
        structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a)) ≤
      2 * structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b) := by
  have hK' : ENNReal.ofReal K ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hK
  refine (max_le ?_ (Finset.sup_le ?_)).trans (mul_le_mul' hK' le_rfl)
  · exact (hmon b b le_rfl le_rfl).2.2.2
  · intro a ha
    exact (hmon a b (Finset.mem_range.mp ha).le le_rfl).2.2.1

/-- Theorem t.wt.moments(b). The lower mean bound absorbs the normalization inverse
when converting the root estimate to one relative to `E S`. -/
theorem t_wt_moments_b_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
  ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
    AlmostMonotone M n e e' p κ r K b →
  ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
    (0 < ∫⁻ ω, S ω ∂M.P.toMeasure ∧
      ∫⁻ ω, S ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar) →
      ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
        (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
            (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
          ∫⁻ ω, S ω ∂M.P.toMeasure := by
  intro d hd₀ hd cstar κ hcstar hκ
  obtain ⟨Cδ₀, cb, C, hCδ₀, hcb, hC, hroot⟩ := root_moments_of_rarePower hd hcstar
  obtain ⟨H, hH, hHaar⟩ := exists_normalization_bounds d
  refine ⟨Cδ₀, cb, hCδ₀, hcb, ?_⟩
  intro Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨splitRareExponent d CX aStar, ?_⟩
  intro Estar N D hE hN hN₄ hD
  have hND : 2 * N ≤ D := (Nat.mul_le_mul_right N (by norm_num : 2 ≤ 2 ^ 12)).trans hD
  obtain ⟨hNβ, hNcap⟩ := max_lt_iff.1 hN₄
  obtain ⟨Cfr, hCfr, hroot⟩ := hroot hκ (β := 1 / 4) ⟨by norm_num, le_rfl⟩ Cδ hCδ cT hcT
    ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ Estar N D hE hN
    (by simpa only [one_div_mul_eq_div] using hNβ) hNcap hND
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  obtain ⟨γ₀, hγ₀, hroot⟩ := hroot Ct hCt
  let A := (d : ℝ) * chiConstant d
  let J := H * max 1 A
  let L : ℝ := 2 * C * J
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le hH (le_max_left ..)
  have hHJ : H ≤ J := le_mul_of_one_le_right (zero_le_one.trans hH) (le_max_left ..)
  have hAJ : A ≤ J := (le_max_right ..).trans
    (le_mul_of_one_le_left ((le_max_left ..).trans' zero_le_one) hH)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) hJ
  refine ⟨L, 1, hL, ⟨one_pos, le_rfl⟩, ?_⟩
  intro c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b K hK hmon V hV h rs S
  let P := structureFunction M n e e' p V.scale
  let B := normalization e' p
  let ES := ∫⁻ ω, S ω ∂M.P.toMeasure
  have hp₁ := hr.2.2.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  have hC₀ := zero_le_one.trans hC
  have hJ₀ := zero_le_one.trans hJ
  have hχ : 0 ≤ chiConstant d :=
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hHaar' : 1 ≤ H ^ p * B := (hHaar he' hp₁).1
  have hB : 0 < B := pos_of_mul_pos_right (zero_lt_one.trans_le hHaar')
    (Real.rpow_nonneg (zero_le_one.trans hH) p)
  have hBJ : 1 ≤ J ^ p * B := hHaar'.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hH) hHJ hp₀) hB.le)
  have hP : 0 < P := by
    dsimp only [P]
    rw [hV]
    exact (hmon b b le_rfl le_rfl).1
  have hloc : n + 2 ≤ V.scale := by
    have hh : (h : ℤ) = blockLength κ M.gamma := blockLength_toNat_cast
      ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hκ.1.le)
    simpa only [hh, ← hV] using (residue_scale_ge (n := n) (h := h) (r := r) (b := b))
  have hES' : P ≤ ENNReal.ofReal (J ^ p) * ES := by
    let W := baseWindow d V.scale
    change structureFunction M n e e' p V.scale ≤ ENNReal.ofReal (J ^ p) *
      ∫⁻ ω, S ω ∂M.P.toMeasure
    rw [show (∫⁻ ω, S ω ∂M.P.toMeasure) =
        ∫⁻ ω, maximalObservable (sigmaBar M) Cδ n e' p W
          (coeffField M.nu V.scale ω) ∂M.P.toMeasure from
      lintegral_maximalObservable_coeffField M hR (sigmaBar M) Cδ e' hp₀ hloc V.scale]
    rw [← lintegral_windowCellMatrixMoment_of_pos hd hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩
      M hM hR hloc 0 he he' (zero_lt_one.trans_le hp₁),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ (ofReal_windowCellMatrixMoment_le M.nu_pos (sigmaBar M) Cδ
      (V := W) hloc rfl (by funext i; simp [W, baseWindow, Pi.smul_apply]) e' hp₁ ω).trans (mul_le_mul' ?_ le_rfl)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg d) hχ) hAJ hp₀)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p :=
    (Real.rpow_one 2).ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₁)
  have h2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2
  have hmax := residue_max_le_of_almostMonotone M hK.2 hmon
  rw [← hV] at hmax
  obtain ⟨hγ, -, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hγ₀.2 hr
  obtain ⟨hbare, hweighted⟩ := hroot γ p hγ hp₁ hpow M hM hR n e e' he he' r b V hV
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra! h
    change ES ≤ 0 at h
    rw [nonpos_iff_eq_zero.mp h, mul_zero] at hES'
    exact hP.not_ge hES'
  · calc
      ES ≤ ENNReal.ofReal (C ^ p) * (2 * P) := hbare.trans (mul_le_mul' le_rfl hmax)
      _ ≤ ENNReal.ofReal (L ^ p * B) * P := by
        rw [← mul_assoc]
        refine mul_le_mul' ?_ le_rfl
        calc
          _ ≤ ENNReal.ofReal (C ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p) :=
            mul_le_mul' le_rfl h2'
          _ = ENNReal.ofReal (C ^ p * (2 : ℝ) ^ p) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC₀ _)]
          _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [L]
            rw [Real.mul_rpow (by positivity) hJ₀, Real.mul_rpow (by norm_num) hC₀, mul_assoc]
            rw [mul_comm ((2 : ℝ) ^ p) (C ^ p)]
            exact le_mul_of_one_le_right (by positivity) hBJ
  intro T cV hT hRootV ι hι Y E hE
  let ρ := radiusProfile Ct p M.gamma rs
  let N := E.norm CX ρ (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))
  have hNle : E.norm CX ρ (ENNReal.ofReal (2 * p)) ≤ N := by
    refine E.norm_mono _ _ (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) D]) hp₀
  have hy := hweighted T cV hT hRootV ι Y E (fun α ↦ ⟨(hE α).1, (hE α).2.1⟩)
  calc
    _ ≤ (ENNReal.ofReal C * N) ^ p * (2 * P) := hy.trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hNle) hp₀) hmax)
    _ ≤ (ENNReal.ofReal C * N) ^ p *
        (ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (J ^ p) * ES)) :=
      mul_le_mul' le_rfl (mul_le_mul' h2' hES')
    _ = (ENNReal.ofReal L * N) ^ p * ES := by
      simp only [← mul_assoc, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp₀,
        ← ENNReal.ofReal_rpow_of_nonneg hJ₀ hp₀, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀]
      apply congrArg (fun x : ℝ≥0∞ ↦ x ^ p * ES)
      dsimp only [L]
      rw [ENNReal.ofReal_mul (p := 2 * C) (by positivity),
        ENNReal.ofReal_mul (p := 2) (q := C) (by norm_num)]
      ac_rfl

/-- The order-two specialization of Theorem t.wt.moments(a). -/
theorem weightedMomentsA_of_if (hLeaf : wtLeafStmt) (hTree : wtTreeStmt) :
    WeightedMomentsAStmt := by
  have := And.intro hLeaf hTree
  intro d _ hd cstar κ hcstar hκ
  have H := weightedMomentsA_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

/-- The order-two specialization of Theorem t.wt.moments(b). -/
theorem weightedMomentsB_of_if (hLeaf : wtLeafStmt) (hTree : wtTreeStmt) :
    WeightedMomentsBStmt := by
  have := And.intro hLeaf hTree
  intro d _ hd cstar κ hcstar hκ
  have H := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Weighted
