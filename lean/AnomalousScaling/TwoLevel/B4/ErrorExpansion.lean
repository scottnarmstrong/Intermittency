module

public import AnomalousScaling.Interfaces.ChainDefs
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.ExpA.Estimate
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Above-cutoff error expansions for the remainder chains

At every scale of a remainder cube the comparison cutoff lies strictly
below the cube. The skew shift vanishes, and the normalization is at the
cutoff. The cubic expansion is therefore the one for the very error that
appears in the chain defect. This supplies AZ 09:568 at all unrotated
roots of the cutoff scale.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Above the cutoff the chain error is the error of the unshifted coefficient. -/
theorem twoRem_cubeError_of_above_cutoff {d : ℕ} [NeZero d] (M : ABKModel d)
    (s : ℝ) (x : Vec d) (c j : ℤ) (hcj : c < j) (ω : ℤ → ShellField d) :
    cubeError M s x j c ω = homogErrorS s 1 x j (coeffField M.nu c ω) (sigmaBar M c) := by
  simp only [cubeError, ite_eq_right (not_le_of_gt hcj), min_eq_right hcj.le, sub_zero]

private theorem twoRem_admissible_of_cubic {d : ℕ} [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ s₀ rs Ct p : ℝ} {D h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {ι : Type} [Countable ι] {X Y : (ℤ → ShellField d) → ℝ≥0∞}
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι X)
    (hXY : X = Y) (hm : AEMeasurable Y M.P.toMeasure) (hD : 48 ≤ D)
    (hE : ∀ i, (E.index i).Admissible 3 0) {B : ℝ≥0∞ → ℝ≥0∞}
    (hB : ∀ q, E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ B q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 0 Y B := by
  subst Y
  refine ⟨hm, ι, inferInstance, E, fun a ↦ ?_, fun a ↦ ?_, hB⟩
  · exact ⟨(hE a).1.trans (by omega), (hE a).2⟩
  · have H := E.admissible_power hE 15 a
    exact ⟨H.1.trans hD, H.2⟩

private theorem twoRem_profile_order_bound {N : ℝ≥0∞ → ℝ≥0∞}
    {p Q γ C cap cs t : ℝ} (hp : 0 ≤ p) (hQ : 1 ≤ Q) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hQp : Q * p ≤ cap)
    (hnorm : ∀ q ∈ Set.Icc (1 : ℝ) cap, N (ENNReal.ofReal q) ≤
      ENNReal.ofReal (C * Real.sqrt (max p q * γ) * ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ))) :
    ∀ q, N q ≤ orderBound Q p (C * Real.sqrt (Q * p * γ) *
      ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ)) q := by
  intro q
  by_cases hq : q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))
  · rw [orderBound, ite_eq_left hq]
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
    have hqp : q.toReal ≤ Q * p :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hQ) hp))
    have hq1 : 1 ≤ q.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq.1
    have hq' := hnorm q.toReal ⟨hq1, hqp.trans hQp⟩
    rw [ENNReal.ofReal_toReal hqt] at hq'
    refine hq'.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpQ : p ≤ Q * p := le_mul_of_one_le_left hp hQ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (max_le hpQ hqp) hγ)) hC) (by positivity)
  · rw [orderBound, ite_eq_right hq]
    exact le_top

/-- Every remainder-chain error above `c` is admissible at scale `c`, with
the gap-dependent profile of Theorem 7.3(a). -/
theorem exists_twoRem_cubeError_admissible (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ (Nstar : ℕ) (s₀ cT Ct : ℝ), s₀ ∈ Set.Ioc 0 (1 / 32) → cT ∈ Set.Ioc 0 1 →
      1 ≤ Ct → ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
        ∀ cRange ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ γ p, (γ, p) ∈ admissibleRange κ cRange γ₀ →
          ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ M.gamma).toNat
          let rs := rStar cT cstar M.gamma h
          ∀ (Q : ℝ), 1 ≤ Q → Q * p ≤ c₀ / (γ * (h : ℝ) ^ 2) →
          ∀ (c j : ℤ) (x : Vec d), c < j → j ≤ c + (Nstar : ℤ) * h + 10 →
          (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (c - 2) • fun a ↦ (z a : ℝ)) →
          ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ, ∀ D : ℕ, 48 ≤ D →
            let t := ((j - c : ℤ) : ℝ)
            let cs := min s (2 * Chom * Real.log 3)⁻¹
            IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D c
              (fun ω ↦ ENNReal.ofReal (cubeError M s x j c ω))
              (orderBound Q p (C * Real.sqrt (Q * p * γ) *
                ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ))) := by
  obtain ⟨Chom₀, hChom₀, H⟩ := root_expansion_a d hd cstar κ hcstar hκ
  refine ⟨Chom₀, hChom₀, fun Chom hChom Nstar s₀ cT Ct hs₀ hcT hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Chom hChom Nstar s₀ hs₀ cT hcT Ct hCt
  refine ⟨C, c₀, hC, hc₀, fun cRange hcRange ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H cRange hcRange
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h rs Q hQ hQmax c j x hcj hjmax hx s hs CX δcnt ε₀ D hD t cs
  have hγ := hM.1
  subst γ
  intro V hV hR cV T hroot
  have hx' : ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ) := hV ▸ hx
  obtain ⟨ι, hι, E, hE, _, hnorm⟩ :=
    H M.gamma p hr M hM hrot V cV T hroot x j c hx' (hV.trans_le hcj.le)
      (by rw [hV]; exact hjmax) hV.le s hs CX δcnt ε₀ 3 0 le_rfl
  let : Countable ι := hι
  have hshift : ∀ ω : ℤ → ShellField d, rootCutoffShift M.nu (V.rot : Mat d) x j c ω = 0 :=
    fun ω ↦ ite_eq_right (not_le_of_gt hcj)
  have heq : ∀ ω, homogErrorS s (V.rot : Mat d) x j
      (fun z ↦ coeffField M.nu c ω z - rootCutoffShift M.nu (V.rot : Mat d) x j c ω) (Annealed.sigmaBar M (min j c)) =
        cubeError M s x j c ω := by
    intro ω
    rw [hshift ω, hR, min_eq_right hcj.le, twoRem_cubeError_of_above_cutoff M s x c j hcj]
    simp only [sub_zero, sigmaBar]
  have hm := measurable_rootAdjustedError M.nu_pos V.rot.2 x j c
    (hs₀.1.trans_le hs.1) (Annealed.sigmaBar M (min j c)).2
  have heq' := funext heq
  rw [heq'] at hm
  have hretarget :
      (fun ω ↦ ENNReal.ofReal (homogErrorS s (V.rot : Mat d) x j
        (fun z ↦ coeffField M.nu c ω z - rootCutoffShift M.nu (V.rot : Mat d) x j c ω)
        (Annealed.sigmaBar M (min j c)))) =
      (fun ω ↦ ENNReal.ofReal (cubeError M s x j c ω)) :=
    congrArg (fun f ω ↦ ENNReal.ofReal (f ω)) heq'
  refine twoRem_admissible_of_cubic E hretarget hm.ennreal_ofReal.aemeasurable hD
    (fun a ↦ (hE a).1) ?_
  have hgap : (0 : ℝ) ≤ (j : ℝ) - c := sub_nonneg.2 (by exact_mod_cast hcj.le)
  refine twoRem_profile_order_bound (zero_le_two.trans hr.2.2.1) hQ hr.1.le
    (zero_le_one.trans hC) (by dsimp only [t]; exact_mod_cast sub_nonneg.2 hcj.le) hQmax (fun q hq ↦ ?_)
  have Hq := hnorm q hq
  dsimp only at Hq
  rw [max_eq_right hgap, ← Int.cast_sub] at Hq
  exact Hq


end AnomalousScaling.TwoLevel
