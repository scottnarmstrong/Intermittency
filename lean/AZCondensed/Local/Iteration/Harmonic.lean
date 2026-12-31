module

public import AZCondensed.Local.Iteration.SmallError
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Harmonic approximation on each concentric scale. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Local.Iteration

variable {d : ℕ}

private theorem holderHalf_congr_ae {U : Set (Vec d)} {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') :
    holderHalfSeminorm U g = holderHalfSeminorm U g' := by
  unfold holderHalfSeminorm
  exact iInf_congr fun f ↦ by
    have he : (f =ᵐ[volume.restrict U] g) = (f =ᵐ[volume.restrict U] g') :=
      propext ⟨fun hf ↦ hf.trans h, fun hf ↦ hf.trans h.symm⟩
    rw [he]

/-- Equation (3.54). The truncated harmonic comparator has both the local error estimate and the
estimate with the outer forcing budget decayed to its scale. -/
theorem harmonic_approximation_at_scale_of_inputs (d : ℕ) [NeZero d]
    (caccioppoli :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
          C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
            (oscillationScaled n (cube y n) w.toFun +
              (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal))
    (inherit :
      ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
        (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
        (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
        (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
        (_hs : 0 < s) (_hst : s ≤ t)
        (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (partition :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (_hc : c ≤ n),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) u g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
        HasZeroTraceDifferenceOn (cube y n) u v →
        let B := ⨆ j : {j // j ∈ cellIndex d c n},
          homogenizationError (y + (3 : ℝ) ^ c • fun i ↦ (j.1 i : ℝ)) c (1 / 16) a σ
        (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
          C * homogenizationError y n (1 / 16) a σ *
            Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
          C * σ⁻¹ * (B * (1 + B) *
            (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
            vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ (j : ℤ) (hj : j ≤ b),
    let ε := min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    ∃ v : H1Function (cube x (j - 2)),
      IsWeaklyHarmonicOn (cube x (j - 2)) v ∧
      (ε = 1 → v.toFun = fun _ ↦ volumeAverage (cube x j) u.toFun) ∧
      (ε < 1 → HasZeroTraceDifferenceOn (cube x (j - 2))
        (u.restrict (Model.cube_isDomain x (j - 2)).1
          (concentric_cube_subset x ((sub_le_self j (by norm_num)).trans hj))) v) ∧
      ((3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y) ≤
        C * ε * oscillationScaled j (cube x j) u.toFun + C * (sizeDelta M j (cube x j) g).toReal) ∧
      ((3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y) ≤
        C * ε * oscillationScaled j (cube x j) u.toFun +
        C * (3 : ℝ) ^ (-((b : ℝ) - j) / 4) * (sizeDelta M b (cube x b) g).toReal) := by
  obtain ⟨A, hA, hcomp⟩ := exists_truncated_harmonic_comparator d
  obtain ⟨B, hB, hcomparison⟩ := comparison_small_error_le_of_inputs d inherit partition
  obtain ⟨D, hD, hgradient⟩ := gradient_small_error_le_of_inputs d caccioppoli
  let C := A + 2 * B * (D + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro M cstar Cscalar hcstar _ hscalar x b L _ ω u g hu hN j hj ε
  let Q := cube x j
  let hQ : IsOpen Q := (Model.cube_isDomain x j).1
  let hsub : Q ⊆ cube x b := concentric_cube_subset x hj
  let w : H1Function Q := u.restrict hQ hsub
  have hg : MemVectorL2 Q g := (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  let G := hg.toLp g
  have hG : G =ᵐ[volume.restrict Q] g := hg.coeFn_toLp
  have hδeq : sizeDelta M j Q G = sizeDelta M j Q g := by
    unfold sizeDelta
    rw [holderHalf_congr_ae hG]
  have hb : sizeDelta M b (cube x b) g < ⊤ :=
    (le_add_left le_rfl : sizeDelta M b (cube x b) g ≤ normalizedSize M b (cube x b) u g).trans_lt hN
  have hdesc := iteration_sizeDelta_descent M cstar hcstar
    (fun k ↦ (hscalar k).1.trans (hscalar k).2.1) x x j b hj hsub g
  have hjfin : sizeDelta M j Q g < ⊤ :=
    hdesc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)
  have hGfin : sizeDelta M j Q G < ⊤ := hδeq ▸ hjfin
  have hdesc' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne) hdesc
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hdesc'
  let δ := (sizeDelta M j Q g).toReal
  let δb := (sizeDelta M b (cube x b) g).toReal
  let θ := (3 : ℝ) ^ (-((b : ℝ) - j) / 4)
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hδb : 0 ≤ δb := ENNReal.toReal_nonneg
  have hθ : 0 ≤ θ := by positivity
  have hdesc'' : δ ≤ 2 * θ * δb := hdesc'
  have hEqg : IsDivFormWeakSolutionOn (coeffField M.nu L ω) Q w g :=
    isDivFormWeakSolutionOn_restrict hQ hsub hu
  have hEq : IsDivFormWeakSolutionOn (coeffField M.nu L ω) Q w G := by
    intro φ
    refine (hEqg φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact hG.symm.mono fun y hy ↦ congrArg (fun z ↦ vecDot z (φ.grad y)) hy
  have he : ε ≤ 1 := min_le_left _ _
  have he0 : 0 ≤ ε := le_min zero_le_one (Real.sqrt_nonneg _)
  obtain ⟨v, hv, hconst, htrace⟩ := hcomp x j w ε he
  refine ⟨v, hv, fun h ↦ (hconst h).1, ?_, ?_⟩
  · intro h
    obtain ⟨z, hz, hz'⟩ := htrace h
    exact ⟨z, hz, hz'⟩
  let r := (3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y)
  let O := oscillationScaled j Q u.toFun
  have hO : 0 ≤ O := oscillationScaled_nonneg ..
  have hCA : A ≤ C := le_add_of_nonneg_right (by positivity)
  have hCD : B * D ≤ C := by dsimp only [C]; nlinarith only [hA, hB, mul_pos hB hD]
  have hCB : 2 * B * (D + 1) ≤ C := le_add_of_nonneg_left hA.le
  have hCB' : B * (D + 1) ≤ C := by linarith only [hCB, mul_nonneg hB.le (by linarith only [hD] : 0 ≤ D + 1)]
  have hmain : r ≤ C * ε * O + B * (D + 1) * δ := by
    rcases he.eq_or_lt with heq | hlt
    · have h := (hconst heq).2
      change r ≤ A * ε * O at h
      exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA he0) hO).trans
        (le_add_of_nonneg_right (by positivity)))
    · have heq : ε = homogenizationError x j (1 / 16)
          (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j) := by
        dsimp only [ε] at hlt ⊢
        exact min_eq_right (by
          by_contra hn
          have hge : 1 ≤ homogenizationError x j (1 / 16)
              (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j) :=
            le_of_not_ge hn
          rw [min_eq_left hge] at hlt
          exact (lt_irrefl _ hlt))
      have hc := hcomparison M x j L ω w G v hEq hGfin (heq ▸ hlt) hv (htrace hlt)
      have hd := hgradient M x j L ω w G hEq hGfin (heq ▸ hlt)
      rw [← heq, hδeq] at hc
      rw [hδeq] at hd
      change r ≤ B * ε * Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x (j - 2)) u.grad + B * δ at hc
      rw [mul_assoc (B * ε)] at hc
      change _ ≤ D * (O + δ) at hd
      calc
        r ≤ B * ε * (D * (O + δ)) + B * δ :=
          hc.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) le_rfl)
        _ = B * D * ε * O + (B * D * ε + B) * δ := by ring
        _ ≤ C * ε * O + B * (D + 1) * δ := by
          refine add_le_add (by gcongr) (mul_le_mul_of_nonneg_right ?_ hδ)
          have h := mul_le_of_le_one_right (mul_nonneg hB.le hD.le) he
          linarith only [h]
  refine ⟨hmain.trans (by gcongr), hmain.trans ?_⟩
  refine add_le_add le_rfl ?_
  calc
    B * (D + 1) * δ ≤ B * (D + 1) * (2 * θ * δb) := by gcongr
    _ = 2 * B * (D + 1) * θ * δb := by ring
    _ ≤ C * θ * δb := by gcongr

end AZCondensed.Local.Iteration
