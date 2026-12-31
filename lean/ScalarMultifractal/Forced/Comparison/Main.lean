module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Size
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Forced.Comparison.Stream
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.Defs.ShellBand
import IntermittentField.Frozen.pathError_eq_cubeError
import QuenchedIntermittency.Lower.Cells.Good
import ScalarMultifractal.Forced.Comparison.Cutoff
import ScalarMultifractal.Forced.Comparison.Top
import ScalarMultifractal.Forced.Cube.Slope

/-! # Slope, excess and local comparison with a source, for a stream (Lemmas 13.3 and 13.7)

Source: `sections/14-forced.tex:76-88` and `215-238`. The stream `k` contains the shells up to every
scale: it is a cutoff `k_m`, or the field with all shells, whose errors are the `e(V; ∞)` of the
source. The statements hold for every solution `φ` of `-∇·(ν Id + k)∇φ = ∇·F` with a load of size at
most `Φ`. The condition `3^{γb} ≤ 2` of the source is not needed. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open ScalarMultifractal.Dimension.Local
open scoped Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A solution for the stream `k` solves the equation of a cutoff field `ν Id + k + C`. -/
private theorem weak_of_stream {ν : ℝ} (hν : 0 < ν) {k : Vec d → Mat d} {C : Mat d} {r : ℤ}
    {ω : ℤ → ShellField d}
    (hC : matTranspose C = -C) (ha : ∀ y, coeffField ν r ω y = ν • (1 : Mat d) + k y + C)
    {x : Vec d} {i : ℤ}
    {φ : H1Function (cube x i)} {F : Vec d → Vec d}
    (hφ : IsDivFormWeakSolutionOn (fun y ↦ ν • (1 : Mat d) + k y) (cube x i) φ F) :
    IsDivFormWeakSolutionOn (coeffField ν r ω) (cube x i) φ F := by
  have hD := cube_isDomain x i
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 hD.2.1.measure_lt_top.ne
  have hC' : matTranspose (-C) =
    -(-C) := by rw [matTranspose, Matrix.transpose_neg, ← matTranspose, hC]
  have he := (coeffField_isUniformlyElliptic hν r ω hD.2.1).add_constant_skew hC'
  simp only [ha, add_neg_cancel_right] at he
  have h := FirstOrder.isDivFormWeakSolutionOn_sub_const_skew (compare_cube_domain x i).1 he hC' hφ
  convert h using 1
  exact funext fun y ↦ by rw [ha, sub_neg_eq_add]

/-- **Lemma 13.3 for a stream**: slope and excess with a load, under `e(x + □_r; ∞) ≤ ε₂`,
`l + 2 ≤ r ≤ l + 2 + b`. The constants `k₀`, `ε_*`, `C_exc`, `C_s` depend only on `d`. -/
theorem streamSlope (d : ℕ) [NeZero d] :
    ∃ (k₀ : ℕ) (εs Cexc Cs : ℝ), 4 ≤ k₀ ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Cs ∧
    ∀ {cstar : ℝ}, 0 < cstar → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ : ℝ), k₀ + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 →
    ∀ {ω : ℤ → ShellField d}, Cutoff.LowerTailGood ω → ∀ {k : Vec d → Mat d},
    (∀ r, ContDiff ℝ 2 fun y ↦ k y - cutoffSum r ω y) →
    (∀ r y, matTranspose (k y - cutoffSum r ω y) = -(k y - cutoffSum r ω y)) →
    ∀ (l : ℤ) (z : Fin d → ℤ),
    let x := latticePt l z
    let L := l + 2 + (b : ℤ)
    (∀ r ∈ Finset.Icc (l + 2) L, streamError M k x r ω ≤ ε₂) →
    ∀ (φ : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 (cube x L) F →
    IsDivFormWeakSolutionOn (fun y ↦ M.nu • (1 : Mat d) + k y) (cube x L) φ F →
    (∀ r ∈ Finset.Icc (l + 2) L, sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
    let Mst := cubeOscillation (cube x L) L φ.toFun + ε₂⁻¹ * Φ
    sigmaBar M (l + 2) * cubeOscillation (cube x L) L φ.toFun ^ 2 ≤
        Cs * (volumeAverage (cube x L) (fun y ↦ M.nu * vecNormSq (φ.grad y)) +
          sigmaBar M (l + 2) * Φ ^ 2) ∧
      (∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) φ.toFun c ζ → vecNorm ζ ≤
        Cs * Mst) ∧
      affineExcessScaled (l + 2) (cube x (l + 2)) φ.toFun ≤ Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) *
        Mst := by
  obtain ⟨k₀, εs, Cexc, Cs, hk₀, hεs, hCexc, hCs, H⟩ := foCube_slope d
  refine ⟨k₀, εs, Cexc, Cs, hk₀, hεs, hCexc, hCs, fun hcstar ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H hcstar
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ M hM hγ b ε₂ hb hε hsmall ω hω k hk hskew l z x L he φ F Φ hΦ hF hφ hload
  obtain ⟨ω', C, hC, -, hcoef, herr⟩ := exists_cutoffs_of_stream M hω (l + 1) (hk _) (hskew _) x
  have ht : LowTopErrors M ω' ε₂ b l z := fun r hr m hrm ↦ by
    have h2 := (Finset.mem_Icc.1 hr).1
    exact (herr r m (by lia) hrm (by lia)).trans_le (he r hr)
  exact H M hM hγ b ε₂ hb hε hsmall ω' l L z le_rfl ht φ F Φ hΦ hF
    (weak_of_stream M.nu_pos (hC L) (hcoef L (by lia)) hφ) hload

/-- **Lemma 13.7 for a stream** (local comparison with a source). Let `I = x + □_l`,
`W = x + □_{l+2}`, `V = x + □_{l+2+b}`, `Ψ = σ̄_{l+2} Φ²`, and assume (T1∞): `e(x + □_r; ∞) ≤ ε₂`
for `l + 2 ≤ r ≤ l + 2 + b` and `e(W; l+2) ≤ ε₂`. Then (e.fo.cmp) holds for the energies
`y_Q = ⨍_Q ν|∇φ|²` of a solution `φ` on `V`. The constants `k₀`, `ε_*`, `C_exc` depend only on `d`,
and `C_cmp` only on `d` and `c_*`. -/
theorem streamComparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (k₀ : ℕ) (εs Cexc : ℝ), 4 ≤ k₀ ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧
    ∀ {cstar : ℝ}, 0 < cstar → ∃ Ccmp γ₀ : ℝ, 1 ≤ Ccmp ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ q : ℝ), k₀ + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 → q ∈ Set.Ioo 0 1 →
    ∀ {ω : ℤ → ShellField d}, Cutoff.LowerTailGood ω → ∀ {k : Vec d → Mat d},
    (∀ r, ContDiff ℝ 2 fun y ↦ k y - cutoffSum r ω y) →
    (∀ r y, matTranspose (k y - cutoffSum r ω y) = -(k y - cutoffSum r ω y)) →
    ∀ (l n : ℤ) (hn : n ≤ l) (z : Fin d → ℤ),
    let x := latticePt l z
    let L := l + 2 + (b : ℤ)
    (∀ r ∈ Finset.Icc (l + 2) L, streamError M k x r ω ≤ ε₂) → cubeError M (l + 2) x (l + 2)
    (1 / 32) ω ≤ ε₂ →
    ∀ (φ : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 (cube x L) F →
    IsDivFormWeakSolutionOn (fun y ↦ M.nu • (1 : Mat d) + k y) (cube x L) φ F →
    (∀ r ∈ Finset.Icc (l + 2) L, sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
    let y := fun Q : Set (Vec d) ↦ volumeAverage Q fun p ↦ M.nu * vecNormSq (φ.grad p)
    let T := ((cubeCells z l n hn).card : ℝ)⁻¹ *
      ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M x (l + 2) Q ω) ^ q
    let Z := shellFieldSize γ x l fun p ↦ k p - cutoffSum (l + 2) ω p
    ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, y Q ^ q ≤
      Ccmp * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2)) + ε₂ ^ (2 * q) +
          (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ q * Z ^ (2 * q)) * y (cube x L) ^ q +
        Ccmp * (ε₂ ^ (-(2 * q)) * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2))) + 1 + γ ^ q * Z ^ (2 * q)) *
          (sigmaBar M (l + 2) * Φ ^ 2) ^ q := by
  obtain ⟨k₀, εs, Cexc, hk₀, hεs, hCexc, H⟩ := cutoffComparison d hd
  refine ⟨k₀, εs, Cexc, hk₀, hεs, hCexc, fun hcstar ↦ ?_⟩
  obtain ⟨Ccmp, γ₀, hCcmp, hγ₀, H⟩ := H hcstar
  refine ⟨Ccmp, γ₀, hCcmp, hγ₀, ?_⟩
  intro γ M hM hγ b ε₂ q hb hε hsmall hq ω hω k hk hskew l n hn z x L he heW φ F Φ hΦ hF hφ
    hload y T Z
  obtain ⟨ω', C, hC, hlow, hcoef, herr⟩ := exists_cutoffs_of_stream M hω (l + 2) (hk _) (hskew _) x
  have hsame : coeffField M.nu (l + 2) ω' = coeffField M.nu (l + 2) ω := RegCoeffField.ext hlow
  have hL : l + 2 < L := by lia
  have ht : LowTopErrors M ω' ε₂ b l z := fun r hr m hrm ↦ by
    have h2 := (Finset.mem_Icc.1 hr).1
    rcases (h2.trans hrm).eq_or_lt with rfl | hm
    · obtain rfl : r = l + 2 := le_antisymm hrm h2
      rw [pathError_eq_cubeError M ∅ ω' _ le_rfl, pathCentre_empty]
      simp only [cubeError, Root.rootCutoffShift, hsame] at heW ⊢
      exact heW
    · exact (herr r m h2 hrm hm).trans_le (he r hr)
  have h := H M hM hγ b ε₂ q hb hε hsmall hq ω' l L n hn z le_rfl ht φ F Φ hΦ hF
    (weak_of_stream M.nu_pos (hC L) (hcoef L hL) hφ) hload
  have hZ : shellFieldSize γ x l (shellBand ω' (l + 2) L) = Z := by
    refine Eq.trans (congrArg _ (funext fun p ↦ ?_)) (shellFieldSize_add_const γ x l _ (C L))
    have h₁ := coeffField_eq_add_shellBand M.nu ω' (l + 2) L p
    have h₂ : coeffField M.nu (l + 2) ω p = M.nu • (1 : Mat d) + cutoffSum (l + 2) ω p := by
      simp only [coeffField, cutoffSum, dite_eq_left hω, Cutoff.coefficientCutoff_apply]
    rw [hcoef L hL, hlow, h₂] at h₁
    rw [← sub_eq_iff_eq_add'.2 h₁]
    abel
  have hT (Q : Set (Vec d)) : windowEnergyTensor M x (l + 2) Q ω' =
    windowEnergyTensor M x (l + 2) Q ω := by
    simp only [windowEnergyTensor, windowGradMatrix, hsame]
  simp only [hT, x, L] at h
  rw [hZ] at h
  exact h

end ScalarMultifractal.Forced
