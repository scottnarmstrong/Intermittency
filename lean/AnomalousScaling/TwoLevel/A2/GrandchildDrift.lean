module

public import AnomalousScaling.TwoLevel.A2.DriftMajorant
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The grandchild drift in the two-level configuration

The last clause of Theorem 9.2(a), AZ 09:474–480. The solution and its
forcing are restricted to the cube one scale above the grandchild.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling.Root AnomalousScaling.Prelim
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoLevel_grandchild_succ_subset {n L' L m : ℤ} (hLm : L < m) (hgap : L' + 2 ≤ L)
    (i : pairIndex d n L' L m) :
    cube (latticePt n i.1.2) (L' + 1) ⊆ cube (latticePt n i.1.1) L := by
  intro x hx
  have hc := (twoLevel_pairIndex_centre_bounds hLm i).2
  rw [mem_cube_iff_norm_sub_lt] at hx ⊢
  have hz : (3 : ℝ) ^ (L' + 1) ≤ (3 : ℝ) ^ L / 3 := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hc
  norm_num at hc
  have hnorm := norm_sub_le_norm_sub_add_norm_sub x (latticePt n i.1.2) (latticePt n i.1.1)
  linarith only [hnorm, hx, hc, hz, zpow_pos (three_pos (α := ℝ)) L]

private theorem twoLevel_window_eq {V W : Window d}
    (hR : (V.rot : Mat d) = W.rot) (hz : V.centre = W.centre) (hl : V.scale = W.scale) :
    V = W := by
  cases V
  cases W
  cases Subtype.ext hR
  cases hz
  cases hl
  rfl

/-- The receiving-window bound at the grandchild, for arbitrary weak
solutions on the child and all marked sets of the grandchild root. -/
theorem exists_twoLevel_grandchild_drift (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hCX : 1 ≤ CX)
    (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∃ H C : ℝ, 8 ≤ H ∧ 1 ≤ C ∧
      ∀ {κ γ cT : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → 0 < γ → γ ≤ γ₀ →
      cT ∈ Set.Ioc 0 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {h : ℕ}, H ≤ (h : ℝ) → (h : ℤ) = blockLength κ γ →
      ∀ {n L' L m : ℤ} {J0 Nstar h3 : ℕ} (_hs : IsTwoScales n h J0 Nstar h3 L' L m)
        (i : pairIndex d n L' L m),
      let Wz := cube (latticePt n i.1.1) L
      let z := latticePt n i.1.2
      let W' := cube z L'
      let decay := fun (top l : ℤ) ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((top - l : ℤ) : ℝ))))
      ∃ (Y : (ℤ → ShellField d) → ℝ≥0∞),
      (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = z →
        Wr.scale = L' → IsRoot h Nstar Wr L T →
        ∀ (s₀ rs Ct p : ℝ) (D : ℕ),
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D 16 Y
            (fun q ↦ if 1 ≤ q ∧ q ≠ ⊤ then ENNReal.ofReal (C * Real.sqrt (q.toReal * γ)) else ⊤)) ∧
      ∀ ω (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ≥0∞),
        MemVectorL2 Wz g₀ → IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤ 𝔡 * decay L l) →
        ∀ (x : Vec d) (l : ℤ), l ≤ L' → cube x l ⊆ W' →
          sizeDelta (sigmaBar M) l (cube x l)
              (fun y ↦ (f y - volumeAverage W' f) • bandForcing ω L L' y) ≤
            Y ω * (ENNReal.ofReal (cubeOscillation (cube z (L' + 1)) (L' + 1) f) + 𝔡) * decay L' l := by
  obtain ⟨γ₀, hγ₀, H, C, _, hH, hC, _, hband⟩ := exists_twoLevel_band_drift d hcstar hCX hTriple
  refine ⟨γ₀, hγ₀, H, C, hH, hC, ?_⟩
  intro κ γ cT hκ hγpos hγ hcT M hM h hh hh' n L' L m J0 Nstar h3 hs i Wz z W' decay
  have hdvd (k : Fin d) : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k := by
    have hmono := pow_dvd_pow (3 : ℤ)
      (Int.toNat_le_toNat (show L' - 2 - n ≤ L - 2 - n by have := hs.1; omega))
    simpa [Pi.sub_apply] using dvd_add (i.2.2.1 k) (hmono.trans (i.2.1.1 k))
  let V := rootWindow n L' i.1.2 hs.order.1 hdvd
  have hcar : V.carrier = W' := compare_rotCube_one z L'
  have hU : rotCube (V.rot : Mat d) V.centre (V.scale + 1) = cube z (L' + 1) :=
    compare_rotCube_one z (L' + 1)
  obtain ⟨Y, _, hY, hpoint⟩ := hband hκ hγpos hγ hcT M hM hh hh' V L hs.order.2.1
  refine ⟨Y, ?_, ?_⟩
  · intro Wr T hR hz hl hr s₀ rs Ct p D
    have hWr : Wr = V := twoLevel_window_eq hR hz hl
    subst Wr
    exact hY T hr.2.2.1 hr.2.2.2 s₀ rs Ct p D
  intro ω f g₀ 𝔡 hg hf h𝔡 x l hl hx
  have hh2 : (2 : ℤ) ≤ h := by
    exact_mod_cast (show (2 : ℝ) ≤ h from (by norm_num : (2 : ℝ) ≤ 8).trans (hH.trans hh))
  have hgap := hs.2.2.2.2.1
  have hsub := twoLevel_grandchild_succ_subset hs.2.1 (by omega) i
  have hUo := (cube_isDomain z (L' + 1)).1
  let u := f.restrict hUo hsub
  have hu := isDivFormWeakSolutionOn_restrict hUo hsub hf
  have hg' := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hSl : rotCube (1 : Mat d) x l = cube x l := compare_rotCube_one x l
  have hV : V.scale = L' := rfl
  have hpoint' := hpoint ω
  rw [hU] at hpoint'
  have hb := hpoint' u g₀ hg' hu 1 (one_mem _) x l (hV.symm ▸ hl) (hSl.symm ▸ hcar.symm ▸ hx)
  rw [hSl, hcar, hV] at hb
  have hd : sizeDelta (sigmaBar M) (L' + 1) (cube z (L' + 1)) g₀ ≤ 𝔡 :=
    (h𝔡 z (L' + 1) (by omega) hsub).trans
      (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
        (by norm_num) (neg_nonpos.2 (mul_nonneg (by linarith only [hγ, hγ₀.2])
          (by exact_mod_cast (show 0 ≤ L - (L' + 1) by omega)))))))
  have hn : normalizedSize (sigmaBar M) 1 (L' + 1) (cube z (L' + 1)) u.toFun g₀ ≤
      ENNReal.ofReal (cubeOscillation (cube z (L' + 1)) (L' + 1) f) + 𝔡 := by
    rw [normalizedSize, ENNReal.ofReal_one, one_mul]
    exact add_le_add le_rfl hd
  refine hb.trans ?_
  have hcast : ((L' - l : ℤ) : ℝ) = (L' : ℝ) - l := Int.cast_sub _ _
  rw [show decay L' l = ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L' : ℝ) - l)))) by
    dsimp only [decay]
    rw [hcast]]
  exact mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl

end AnomalousScaling.TwoLevel
