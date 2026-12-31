module

public import AnomalousScaling.Interfaces.ChainDefs
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import Algsuperdiff.Section4.Support.NormalizedL2
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.A2.RootAssembly
import AnomalousScaling.TwoLevel.A2.Scaling
import AnomalousScaling.TwoLevel.A1.ChainRange
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Root.CountBC.Range
import AnomalousScaling.TwoLevel.WindowAB.Top
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# The child's zero-trace defect

AZ 09:440 uses the top-cube estimate also at a root whose scale equals
the cube scale. The quadratic majorant is expanded at each such root.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

private theorem twoLevel_child_defect_norm {Ω Atom ι : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m}
    {X : Ω → ℝ≥0∞} {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    (hout : out ≤ m) (E : Expansion (m := m) ι μ out ce error X)
    (hE : ∀ i, (E.index i).Admissible 3 0) {K G a : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ F : Expansion (m := m) (ι ⊕ (ι × ι)) μ out ce error
        (fun ω ↦ ENNReal.ofReal K * (X ω + 2 * (X ω * X ω))),
      (∀ j, (F.index j).Admissible 6 0) ∧
      ∀ CX rad q, 1 ≤ q → q ≠ ⊤ →
        E.norm CX rad q ≤ ENNReal.ofReal (G * a) →
        E.norm CX rad (2 * q) ≤ ENNReal.ofReal (G * a) →
        F.norm CX rad q ≤ ENNReal.ofReal (K * (G + 2 * G ^ 2) * a) := by
  let L := E.mul E le_rfl le_rfl
  let J := L.mulOutside (Z := fun _ ↦ (2 : ℝ≥0∞)) measurable_const
  let F := (E.add J).mulOutside (Z := fun _ ↦ ENNReal.ofReal K) measurable_const
  have hL (j : ι × ι) : (L.index j).Admissible 6 0 :=
    E.admissible_mul E le_rfl le_rfl (add_le_add (hE j.1).1 (hE j.2).1)
      (add_le_add (hE j.1).2.1 (hE j.2).2.1) (hE j.1).2.2 (hE j.2).2.2
  refine ⟨F, E.admissible_add J (fun i ↦ ⟨(hE i).1.trans (by decide), (hE i).2⟩) hL, ?_⟩
  intro CX rad q hq hqt hq1 hq2
  have hmul := (E.norm_mul_le E le_rfl le_rfl hout CX rad hq hqt).trans (mul_le_mul' hq2 hq2)
  have hJ := (L.norm_mulOutside_const_le hout 2 CX rad q).trans (mul_le_mul' le_rfl hmul)
  have hF := (E.add J).norm_mulOutside_const_le hout (ENNReal.ofReal K) CX rad q
  rw [E.norm_add J] at hF
  refine hF.trans ((mul_le_mul' le_rfl (add_le_add hq1 hJ)).trans ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg hG ha), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have hp := mul_nonneg (mul_nonneg hK (sq_nonneg G)) (mul_nonneg ha (sub_nonneg.2 ha1))
  nlinarith only [hp]

/-- The child defect has a rate-zero two-level expansion at any root
of scale at most that of the child, in the stated scale span. -/
theorem exists_twoLevel_child_defect (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct Q : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) (hQ : 1 ≤ Q) :
    ∃ C c₀ : ℝ, 0 < C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
      ∀ (z : Vec d) (L : ℤ),
      ∃ χ : (ℤ → ShellField d) → ℝ≥0∞, Measurable χ ∧
        (∀ (ω : ℤ → ShellField d) (ξ : Vec d),
          let U := cube z L
          let hU := cube_isDomain z L
          let a := coeffField M.nu L ω
          let ha := coeffField_isUniformlyElliptic M.nu_pos L ω hU.2.1
          ENNReal.ofReal ((3 : ℝ) ^ (-L) * normalizedL2On U
            (fun x ↦ solutionFun U hU a ha ξ 0 x - vecDot ξ x)) ≤ χ ω * ENNReal.ofReal (vecNorm ξ)) ∧
        ∀ (V : Window d), (V.rot : Mat d) = 1 → V.scale ≤ L → L ≤ V.scale + Nstar * h →
        (∃ j : Fin d → ℤ, z = latticePt (V.scale - 2) j) →
        ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → ∀ CX δcnt ε₀ : ℝ,
        IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p 96 0 χ
          (orderBound Q p (C * Real.sqrt (p * γ))) := by
  obtain ⟨K, hK, Htop⟩ := exists_two_window_top_defect d hd
  obtain ⟨A, c₀, hA, hc₀, HE⟩ := exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  obtain ⟨γS, hγS, HS⟩ := exists_parentChain_smallness hκ.1
    (show 0 < 2 * Q by linarith only [hQ]) hc₀.1
  let G := A * Real.sqrt (2 * Q)
  let C := K * (G + 2 * G ^ 2)
  have hG : 0 < G := mul_pos (zero_lt_one.trans_le hA) (Real.sqrt_pos.2 (by linarith only [hQ]))
  refine ⟨C, c₀, mul_pos hK (add_pos_of_pos_of_nonneg hG (by positivity)), hc₀, ?_⟩
  intro c hc
  obtain ⟨γE, hγE, HE⟩ := HE c hc
  refine ⟨min γE γS, ⟨lt_min hγE.1 hγS.1, (min_le_left _ _).trans hγE.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs z L
  let X (ω : ℤ → ShellField d) := ENNReal.ofReal (cubeError M (1 / 16) z L L ω)
  let χ (ω : ℤ → ShellField d) := ENNReal.ofReal K * (X ω + 2 * (X ω * X ω))
  have hX : Measurable X := (two_window_cubeError_measurable M (by norm_num) z L L le_rfl).ennreal_ofReal
  have hχ : Measurable χ := measurable_const.mul (hX.add ((hX.mul hX).const_mul 2))
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro ω ξ U hU a ha
    obtain ⟨e, he, hξ⟩ := exists_twoLevel_unit_direction ξ
    obtain ⟨u, huf, _, hu, hbc⟩ := exists_twoLevel_affine_h1 (isBox_cube z L).isDomain hU a ha e
    have H := Htop z L a ha M.nu M.nu_pos
      (Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu L ω))
      (sigmaBar M L : ℝ) (Annealed.sigmaBar M L).2 e he u hu hbc
    have heq : X ω = ENNReal.ofReal (homogErrorS (1 / 16) 1 z L a (sigmaBar M L)) := by
      exact congrArg ENNReal.ofReal (two_window_cubeError_self M (1 / 16) z L ω)
    have hpos : 0 ≤ homogErrorS (1 / 16) 1 z L a (sigmaBar M L) := homogErrorS_nonneg (by norm_num) ..
    have hc : ENNReal.ofReal ((3 : ℝ) ^ (-L) * normalizedL2On U
        (fun x ↦ u.toFun x - vecDot e x)) ≤ χ ω := by
      refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
      dsimp only [χ]
      rw [heq, ← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add hpos (by positivity),
        ← ENNReal.ofReal_mul hK.le]
      congr 1
      ring
    have hs := (twoLevel_solution_smul hU a ha (vecNorm ξ) e).1
    have hf : (fun x ↦ solutionFun U hU a ha ξ 0 x - vecDot ξ x)
        =ᵐ[volume.restrict U] fun x ↦ vecNorm ξ * (u.toFun x - vecDot e x) := by
      filter_upwards [huf, hs] with x hx hxs
      rw [hx, mul_sub, ← vecDot_smul_left]
      exact congrArg₂ (· - ·) ((congrArg (fun v ↦ solutionFun U hU a ha v 0 x) hξ).trans hxs)
        (congrArg (fun v ↦ vecDot v x) hξ)
    rw [Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hf,
      normalizedL2On_const_mul, abs_of_nonneg (vecNorm_nonneg ξ), mul_left_comm,
      ENNReal.ofReal_mul (vecNorm_nonneg ξ), mul_comm]
    exact mul_le_mul' hc le_rfl
  · intro V hV hVL hspan hz cV T hroot CX δcnt ε₀
    have hrE : (γ, p) ∈ admissibleRange κ c γE :=
      ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩
    obtain ⟨ι, hι, E, hE, hEn⟩ := HE hrE M hM hrot V hV cV T hroot z L L hz hVL
      (hspan.trans (le_add_of_nonneg_right (by norm_num))) le_rfl (1 / 16)
      ⟨hs₀.2.trans (by norm_num), by norm_num⟩ CX δcnt ε₀
    let : Countable ι := hι
    have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg (by
      unfold blockLength
      exact Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
    obtain ⟨h4, _, hs, _⟩ := HS ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩
      ⟨hc.1, hc.2.trans hc₀.2⟩ h hh
    have hγ1 := hrE.2.1.trans (hγE.2.trans (by norm_num : (1 / 256 : ℝ) ≤ 1))
    have hpγ := count_gamma_mul_p_le hr hc.1.le (hc.2.trans hc₀.2) hh (by omega)
    have ha1 : Real.sqrt (p * γ) ≤ 1 := Real.sqrt_le_one.2 (hpγ.trans (Real.sqrt_le_one.2 hγ1))
    obtain ⟨F, hF, hFn⟩ := twoLevel_child_defect_norm (outsideSigma_le_completedSigma M V) E
      (fun i ↦ (hE i).1) hK.le hG.le (Real.sqrt_nonneg _) ha1
    have hFn' (q : ℝ≥0∞) : F.norm CX (radiusProfile Ct p γ rs) q ≤ orderBound Q p (C * Real.sqrt (p * γ)) q := by
      unfold orderBound
      split_ifs with hq
      · have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
        have h1 : 1 ≤ q.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ht hq.1
        have h2 : q.toReal ≤ Q * p :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hQ) (zero_le_two.trans hr.2.2.1)))
        have hn (r : ℝ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * Q * p) :
            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (G * Real.sqrt (p * γ)) := by
          refine (hEn r ⟨hr1, hr2.trans hs⟩).trans (ENNReal.ofReal_le_ofReal ?_)
          have hp : 0 ≤ p := zero_le_two.trans hr.2.2.1
          have hm : max p r ≤ 2 * Q * p := max_le (le_mul_of_one_le_left hp (by linarith only [hQ])) hr2
          have hx := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm hr.1.le)
          rw [mul_assoc (2 * Q), Real.sqrt_mul (by positivity : 0 ≤ 2 * Q)] at hx
          change A * Real.sqrt (max p r * γ) ≤ (A * Real.sqrt (2 * Q)) * Real.sqrt (p * γ)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hx (zero_le_one.trans hA)
        have hq1 := hn q.toReal h1 (by linarith only [h2, mul_nonneg (zero_le_one.trans hQ) (zero_le_two.trans hr.2.2.1)])
        have hq2 := hn (2 * q.toReal) (by linarith only [h1]) (by linarith only [h2])
        rw [ENNReal.ofReal_toReal ht] at hq1
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_toReal ht] at hq2
        exact hFn CX _ q hq.1 ht hq1 hq2
      · exact le_top
    have heq := hM.1
    subst γ
    exact twoLevel_admissible_of_domination M (by decide : 16 * 6 ≤ 96) (by decide : 16 * 0 ≤ 0)
      hχ.aemeasurable F hF (Filter.Eventually.of_forall fun _ ↦ le_rfl) hFn'

end AnomalousScaling.TwoLevel
