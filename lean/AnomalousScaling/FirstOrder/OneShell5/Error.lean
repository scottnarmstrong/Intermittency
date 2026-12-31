module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.Moments.Family
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Root.ExpA.Estimate
import AnomalousScaling.Root.ExpA.Far

/-!
# Root expansions of the lattice-cube errors

The cubic expansion in AZ 13:419 uses the root comparator at the smaller
of the cube scale and the cutoff. Changing to the comparator at the
root scale adds a degree-zero term.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- At the root scale (L'), every lattice-cube error of a cutoff between
(L') and (L' + N_* h) has a rate-zero expansion in the four common
monomials. Both the cube and the cutoff may be above the other. -/
theorem exists_oneShell_error_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (T : Finset ℤ), IsRoot h Nstar V V.scale T →
              ∀ (x : Vec d) (i L : ℤ),
                (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ)) →
                i ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h) →
                L ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h) →
                ∀ t ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  ∃ (ι : Type) (hι : Countable ι),
                    let : Countable ι := hι
                    ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs ι
                        (fun ω ↦ ENNReal.ofReal (foError t (sigmaBar M V.scale) x i
                          (coeffField M.nu L ω).toFun)),
                      (∀ a, (E.index a).rate = 0 ∧
                        ∃ n ≤ 3, (E.index a).factors = List.replicate n ((.plus, true), 0)) ∧
                      ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                        E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                          ENNReal.ofReal (C * Real.sqrt (max p q * γ)) := by
  obtain ⟨Chom, hChom, HA⟩ := root_expansion_a d hd cstar κ hcstar hκ
  obtain ⟨CA, c₀, hCA, hc₀, HA⟩ := HA Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨CI, γI, hCI, hγI, HI⟩ := fo_input d hcstar.1 hκ.1 hκ.2 Nstar
  obtain ⟨γH, hγH, hγH256, HH⟩ := Range.exists_block_length_threshold hκ.1 0
    (a := 1 / 2) (by norm_num) 2 (show 0 < (4 * CI)⁻¹ by positivity)
  -- With (t) fixed, (3^{-ct}(1+t)) need not be at most one.
  -- Its uniform bound uses the lower bound (s₀) on the error index.
  let a := min s₀ (2 * Chom * Real.log 3)⁻¹
  have hChom0 : 0 < Chom := (by norm_num : (0 : ℝ) < 8).trans_le hChom
  have ha : 0 < a := lt_min hs₀.1 (by positivity)
  let K := 2 + (a * Real.log 3)⁻¹
  have hK : 1 ≤ K := by dsimp only [K]; linarith [inv_nonneg.2 (mul_nonneg ha.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))]
  let C := Real.sqrt 5 * CA * K + 2
  have hC : 1 ≤ C := by dsimp only [C]; linarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 5)
    (zero_le_one.trans hCA)) (zero_le_one.trans hK)]
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, HA⟩ := HA c hc
  refine ⟨min γA (min γI γH), ⟨lt_min hγA.1 (lt_min hγI hγH),
    (min_le_right _ _).trans ((min_le_right _ _).trans hγH256)⟩, ?_⟩
  intro γ p hr M hM hR h rs V hV T hroot x i L hx hi hL t ht CX δcnt ε₀
  obtain ⟨hA, hI, hH⟩ : γ ≤ γA ∧ γ ≤ γI ∧ γ ≤ γH := by simpa only [le_min_iff] using hr.2.1
  have hrA : (γ, p) ∈ admissibleRange κ c γA := ⟨hr.1, hA, hr.2.2⟩
  have hγ : 0 < γ := hr.1
  have hγ1 : γ ≤ 1 := hA.trans (hγA.2.trans (by norm_num))
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have ht0 : 0 < t := hs₀.1.trans_le ht.1
  have hσ (k : ℤ) : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hmin : |V.scale - min i L| ≤ Nstar * h := by
    rw [abs_of_nonpos (sub_nonpos.2 (le_min hi.1 hL.1))]
    have h := min_le_left i L
    linarith only [h, hi.2]
  let ϑ := CI * γ * (h : ℝ) ^ 2
  have hθ : |sigmaBar M V.scale / sigmaBar M (min i L) - 1| ≤ ϑ := by
    have H := (HI M hM.2.1 (hM.1.trans_le hI) h (by rw [hM.1]; exact hh)
      (min i L) V.scale hmin).2.1
    rwa [hM.1] at H
  have hsmall := (HH γ hγ hH h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  have hθ' : ϑ ≤ Real.sqrt γ / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ CI * Real.sqrt γ from by positivity)
    have hleft : CI * Real.sqrt γ * (Real.sqrt γ * (h : ℝ) ^ 2) = ϑ := by
      rw [mul_assoc, ← mul_assoc (Real.sqrt γ), Real.mul_self_sqrt hγ.le, ← mul_assoc]
    have hright : CI * Real.sqrt γ * (4 * CI)⁻¹ = Real.sqrt γ / 4 := by
      field_simp [hCI.ne']
    rwa [hleft, hright] at hmul
  have hθ4 : ϑ ≤ 1 / 4 := hθ'.trans (div_le_div_of_nonneg_right (Real.sqrt_le_one.2 hγ1) (by norm_num))
  obtain ⟨ι, hι, E, hE, -, Hnorm⟩ :=
    HA γ p hrA M hM hR V V.scale T hroot x i L hx hi.1
      (hi.2.trans (le_add_of_nonneg_right (by norm_num))) hL.1 t ht CX δcnt ε₀ 3 0 le_rfl
  let : Countable ι := hι
  let A := ENNReal.ofReal (Real.sqrt 5)
  let b := ENNReal.ofReal (2 * ϑ)
  let F := (E.mulOutside (Z := fun _ ↦ A) measurable_const).add
    (Expansion.ofOutside (Y := fun _ ↦ b) measurable_const)
  have hpt (ω : ℤ → ShellField d) :
      foError t (sigmaBar M V.scale) x i (coeffField M.nu L ω).toFun ≤
        Real.sqrt 5 * homogErrorS t V.rot x i
          (fun y ↦ coeffField M.nu L ω y - rootCutoffShift M.nu V.rot x i L ω) (sigmaBar M (min i L)) +
          2 * ϑ := by
    rw [hV]
    exact (foError_le ht0 _ _ _ _ (rootCutoffShift_isSkew M.nu 1 x i L ω)).trans
      (foHomogErrorS_comparator_le
        (rootAdjusted_elliptic_on M.nu_pos 1 x i L ω (cube_isDomain x i).2.1)
        ht0 (hσ _) (hσ _) hθ hθ4)
  let G : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs (ι ⊕ Unit)
      (fun ω ↦ ENNReal.ofReal (foError t (sigmaBar M V.scale) x i (coeffField M.nu L ω).toFun)) :=
    ⟨F.coeff, F.measurable_coeff, F.index, F.dominates.mono fun ω hw ↦
      (ENNReal.ofReal_le_ofReal (hpt ω)).trans (by
        rw [ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _)
            (homogErrorS_nonneg ht0 ..)) (mul_nonneg zero_le_two ((abs_nonneg _).trans hθ)),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        exact hw)⟩
  refine ⟨ι ⊕ Unit, inferInstance, G, ?_, ?_⟩
  · intro j
    cases j with
    | inl a => exact (hE a).2
    | inr _ => exact ⟨rfl, 0, by decide, rfl⟩
  intro q hq
  let u := max (0 : ℝ) ((i : ℝ) - L)
  let v := min t (2 * Chom * Real.log 3)⁻¹
  have hu : 0 ≤ u := le_max_left _ _
  have hv : a ≤ v := min_le_min ht.1 le_rfl
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdecay : (1 + u) * (3 : ℝ) ^ (-v * u) ≤ 1 + (a * Real.log 3)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hu) hlog.le
    have he : Real.exp (Real.log 3 * (-v * u)) ≤ Real.exp (-(a * Real.log 3 * u)) :=
      Real.exp_le_exp.mpr (by linarith only [hmul])
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hu' : 1 + a * Real.log 3 * u ≤ Real.exp (a * Real.log 3 * u) :=
      (add_comm _ _).le.trans (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left hu'
      (show 0 ≤ 1 + (a * Real.log 3)⁻¹ by positivity)
    refine le_trans ?_ h
    have hap := mul_pos ha hlog
    have heq : (1 + (a * Real.log 3)⁻¹) * (1 + a * Real.log 3 * u) =
        1 + u + (a * Real.log 3)⁻¹ + a * Real.log 3 * u := by
      field_simp [hap.ne']
      ring
    rw [heq]
    linarith only [inv_nonneg.2 hap.le, mul_nonneg hap.le hu]
  have hn := Hnorm q hq
  change _ ≤ ENNReal.ofReal (CA * Real.sqrt (max p q * γ) *
    ((1 + u) * (3 : ℝ) ^ (-v * u) + Real.sqrt γ)) at hn
  have hn' := hn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (show (1 + u) * 3 ^ (-v * u) + Real.sqrt γ ≤ K by
      dsimp only [K]
      linarith only [hdecay, Real.sqrt_le_one.2 hγ1])
      (mul_nonneg (zero_le_one.trans hCA) (Real.sqrt_nonneg _))))
  have hb : 2 * ϑ ≤ 2 * Real.sqrt (max p q * γ) := by
    have hrq : γ ≤ max p q * γ :=
      le_mul_of_one_le_left hγ.le (hq.1.trans (le_max_right _ _))
    linarith only [hθ', Real.sqrt_nonneg γ, Real.sqrt_le_sqrt hrq]
  change F.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤ _
  rw [Expansion.norm_add, Expansion.norm_ofOutside,
    eLpNorm_const _ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq.1)).ne' (IsProbabilityMeasure.ne_zero _),
    measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
  refine (add_le_add ((E.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) A _ _ _).trans
    (mul_le_mul_right hn' A)) (ENNReal.ofReal_le_ofReal hb)).trans_eq ?_
  dsimp only [A, C]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end AnomalousScaling.FirstOrder
