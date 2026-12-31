module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Root.ExpA.Estimate
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Root expansions for the comparison errors

The cubic expansion from Theorem `t.root.expansion`(a) on the unrotated
comparison cubes of AZ (09:234–235). At scales up to the cutoff the
gap-dependent factor is bounded by two.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem windowAB_cubeError_eq [NeZero d] (M : ABKModel d) (s : ℝ)
    (x : Vec d) (i L : ℤ) (hiL : i ≤ L) (ω : ℤ → ShellField d) :
    cubeError M s x i L ω = homogErrorS s 1 x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu 1 x i L ω) (sigmaBar M i) := by
  have hband : (fun y ↦ coeffField M.nu L ω y - coeffField M.nu i ω y) = shellBand ω i L := by
    funext y
    rw [coeffField_eq_add_shellBand M.nu ω i L y, add_sub_cancel_left]
  simp only [cubeError, rootCutoffShift, ite_eq_left hiL, min_eq_left hiL, compare_rotCube_one, hband]

/-- At the cutoff scale the shift vanishes. -/
theorem two_window_cubeError_self [NeZero d] (M : ABKModel d) (s : ℝ)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) :
    cubeError M s z m m ω = homogErrorS s 1 z m (coeffField M.nu m ω) (sigmaBar M m) := by
  have h : volumeAverageMat (cube z m) (shellBand ω m m) = 0 := by
    ext a b
    simp [volumeAverageMat, volumeAverage, shellBand]
  simp only [cubeError, min_self, le_refl, ite_true, h, sub_zero]

/-- The window error is measurable on the shell configuration space. -/
theorem two_window_cubeError_measurable [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) (i L : ℤ) (hiL : i ≤ L) :
    Measurable (cubeError M s x i L) := by
  have h := measurable_rootAdjustedError M.nu_pos (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
    x i L hs (Annealed.sigmaBar M i).2
  have he : (fun ω ↦ homogErrorS s 1 x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu 1 x i L ω) (sigmaBar M i)) =
      cubeError M s x i L := funext fun ω ↦ (windowAB_cubeError_eq M s x i L hiL ω).symm
  exact he ▸ h

private theorem windowAB_retarget_error {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {cnt : Ω → ℝ≥0∞}
    {err : Atom × ℕ → Ω → ℝ≥0∞} {X Y : Ω → ℝ≥0∞} (E : Expansion ι μ outside cnt err X)
    (hXY : ∀ ω, Y ω ≤ X ω) :
    ∃ F : Expansion ι μ outside cnt err Y, F.index = E.index ∧
      ∀ CX rad q, F.norm CX rad q = E.norm CX rad q := by
  refine ⟨⟨E.coeff, E.measurable_coeff, E.index, ?_⟩, rfl, fun _ _ _ ↦ rfl⟩
  exact E.dominates.mono fun ω hω ↦ (hXY ω).trans hω

private theorem windowAB_no_gap_bound {A a γ : ℝ} (hA : 0 ≤ A) (hγ : γ ≤ 1) :
    A * Real.sqrt a * (1 + Real.sqrt γ) ≤ 2 * A * Real.sqrt a := by
  have hc : 0 ≤ A * Real.sqrt a := mul_nonneg hA (Real.sqrt_nonneg _)
  have hs : 1 + Real.sqrt γ ≤ 2 := by linarith only [Real.sqrt_le_one.2 hγ]
  linarith only [mul_le_mul_of_nonneg_left hs hc]

/-- Each lattice comparison error has a rate-zero cubic expansion, with the
same four possible monomials at every grid point. -/
theorem exists_two_window_error_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
              ∀ (x : Vec d) (i L : ℤ),
                (∃ j : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j a : ℝ)) →
                V.scale ≤ i → i ≤ V.scale + (Nstar : ℤ) * h + 10 → i ≤ L →
                ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  ∃ (ι : Type) (hι : Countable ι),
                    let : Countable ι := hι
                    ∃ E : RootExpansion M M.nu γ (fun l ↦ (Annealed.sigmaBar M l : ℝ)) CX δcnt ε₀ h T V cV s₀ rs ι
                        (fun ω ↦ ENNReal.ofReal (cubeError M s x i L ω)),
                      (∀ j, (E.index j).Admissible 3 0 ∧
                        ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                      ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                        E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                          ENNReal.ofReal (C * Real.sqrt (max p q * γ)) := by
  obtain ⟨Chom, _, HA⟩ := root_expansion_a d hd cstar κ hcstar hκ
  obtain ⟨CA, c₀, hCA, hc₀, HA⟩ := HA Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  refine ⟨2 * CA, c₀, by linarith only [hCA], hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, HA⟩ := HA c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h rs V hR cV T hroot x i L hx hVi hspan hiL s hs CX δcnt ε₀
  obtain ⟨ι, hι, E₀, hE, -, Hnorm⟩ :=
    HA γ p hr M hM hrot V cV T hroot x i L hx hVi hspan (hVi.trans hiL) s hs CX δcnt ε₀ 3 0 le_rfl
  let : Countable ι := hι
  have hY (ω) : cubeError M s x i L ω = homogErrorS s (V.rot : Mat d) x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu V.rot x i L ω)
      (Annealed.sigmaBar M (min i L)) := by
    rw [hR, min_eq_left hiL]
    exact windowAB_cubeError_eq M s x i L hiL ω
  let Y := fun ω ↦ ENNReal.ofReal (cubeError M s x i L ω)
  obtain ⟨E, hIndex, hNorm⟩ := windowAB_retarget_error (Y := Y) E₀
    (fun ω ↦ ENNReal.ofReal_le_ofReal (hY ω).le)
  refine ⟨ι, hι, E, fun j ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hIndex]
    exact ⟨(hE j).1, (hE j).2.2⟩
  · rw [hNorm]
    have hgap : max (0 : ℝ) ((i : ℝ) - L) = 0 :=
      max_eq_left (sub_nonpos.2 (by exact_mod_cast hiL))
    have h := Hnorm q hq
    simp only [hgap, mul_zero, Real.rpow_zero, add_zero, one_mul] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (windowAB_no_gap_bound (zero_le_one.trans hCA)
      (hr.2.1.trans (hγ₀.2.trans (by norm_num)))))

end AnomalousScaling.TwoLevel
