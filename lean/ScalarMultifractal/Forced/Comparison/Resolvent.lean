module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Size
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Forced.Comparison.Stream
public import ScalarMultifractal.Forced.Resolvent.Local
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Forced.Comparison.Main
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.LoadSize
import SpontaneousStochasticity.ABKHomogenization.UpperShells
import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Slope, excess and local comparison for the viscous resolvent (Lemmas 13.3 and 13.7)

Source: `sections/14-forced.tex:19-26`, `76-88` and `215-238`. The resolvent `θ^ν` solves on every
cube the equation of the field with all shells, with the load of (e.fo.load); so the statements for
a stream hold for it. For `|f| ≤ c` the size of the load on `V_I` is
`Φ = C_F √γ 3^{(1-γ)(l+2+b)} c`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The shells of a regular sample have summable lower tails, and the part of the stream above any
scale `r` is of class `C²`, with antisymmetric values. -/
theorem anchoredStream_shells {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) :
    Cutoff.LowerTailGood j.1 ∧
      (∀ r, ContDiff ℝ 2 fun y ↦ anchoredStream hγ j y - cutoffSum r j.1 y) ∧
      ∀ r y, matTranspose (anchoredStream hγ j y - cutoffSum r j.1 y) =
        -(anchoredStream hγ j y - cutoffSum r j.1 y) := by
  have hj := Gauge.lowerTailGood_of_omegaReg hγ.1 j
  have hc (r : ℤ) (y : Vec d) : cutoffSum r j.1 y = Cutoff.cutoff r ⟨j.1, hj⟩ y := by
    simp only [cutoffSum, dite_eq_left hj]
  refine ⟨hj, fun r ↦ ?_, fun r y ↦ ?_⟩
  · have h := (ABKHomogenization.anchoredStream_sub_cutoff_sub_upperShellField hγ j r 0).2
    refine (congrArg (ContDiff ℝ 2) (funext fun y ↦ ?_)).mpr
      ((ABKHomogenization.upperShellField_contDiff
      (by linarith only [hγ.2]) j r 0).add
        (contDiff_const (c := anchoredStream hγ j 0 - Cutoff.cutoff r ⟨j.1, hj⟩ 0)))
    rw [hc, h y]
    change Cutoff.cutoff r ⟨j.1, hj⟩ y + _ + (_ - Cutoff.cutoff r ⟨j.1, hj⟩ 0) - _ = _
    abel
  · have h₁ := Viscous.anchoredStream_skew hγ j y
    have h₂ := Cutoff.cutoff_skew r ⟨j.1, hj⟩ y
    rw [hc]
    change (_ - _ : Mat d).transpose = _
    rw [Matrix.transpose_sub, h₂, show (anchoredStream hγ j y).transpose = _ from h₁]
    abel

/-- **(e.fo.loc) and (e.fo.load).** On a cube `V = x + □_m` the viscous resolvent at the viscosity
`ν` of the model solves the equation of the field with all shells, with a load `F` with
`δ_r(U; F) ≤ C_F √γ 3^{(1-γ)m} c` for all cubes `U ⊆ V` of scale `r ≤ m`, if `|f| ≤ c`. The constant
`C_F` and the threshold of `γ` depend only on `d` and `c_*`. The printed decay factor
`3^{-(1/2-γ)(m-r)}` of (e.fo.load) is dropped. -/
theorem viscousResolvent_load (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ CF γ₀ : ℝ, 0 < CF ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ j ⟨M.nu, M.nu_pos⟩ lam f u → (∀ᵐ x, |f x| ≤ c) →
      ∀ (x : Vec d) (m : ℤ),
    ∃ (U : H1Function (cube x m)) (F : Vec d → Vec d), U.toFun = u.1 ∧
      (U.grad = fun y ↦ WithLp.ofLp (u.2 y)) ∧
      MemVectorL2 (cube x m) F ∧
      IsDivFormWeakSolutionOn (fun y ↦ M.nu • (1 : Mat d) + anchoredStream hγ j y) (cube x m) U F ∧
      ∀ (x' : Vec d) (r : ℤ), r ≤ m → cube x' r ⊆ cube x m →
        sizeDelta (sigmaBar M) r (cube x' r) F ≤
        ENNReal.ofReal (CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (m : ℝ)) * c) := by
  obtain ⟨C, hC, H⟩ := viscousResolvent_local hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hdiff⟩ := hdiff cstar hcstar
  refine ⟨3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * C, γ₀, by positivity, hγ₀.1, ?_⟩
  intro γ M hM hγ0 hγ j lam c hlam hc f u hu hf x m
  obtain ⟨U, F, -, hUg, hF, hw, hhol⟩ := H hγ j ⟨M.nu, M.nu_pos⟩ hlam hc f u hu hf x m
  obtain ⟨w, hw1, hw2⟩ := exists_h1Function_viscousResolvent hu
  let V := w.restrict (cube_isDomain x m).1 (Set.subset_univ _)
  have hVg : V.grad = fun y ↦ WithLp.ofLp (u.2 y) := hw2
  refine ⟨V, F, hw1, hVg, hF, fun ψ ↦ (integral_congr_ae ?_).trans (hw ψ), fun x' r hr hsub ↦ ?_⟩
  · filter_upwards [hUg] with y hy
    rw [hVg, hy]
  · have h := ((hdiff γ M hM).2 hγ0 r r le_rfl).2.2
    refine (sizeDelta_le_of_holder (K := 3 / 2 * cstar ^ (-(1 / 2 : ℝ))) hγ.2
      (by positivity) hC hc hr (Annealed.sigmaBar M r).2 ?_ hsub
      hhol).trans_eq (congrArg _ (by ring))
    rw [Real.rpow_neg zero_le_three]
    exact (le_mul_inv_iff₀ (by positivity)).2 h

/-- **Lemma 13.3 (slope and excess with a load).** `M(V_I; θ^ν)`, the slope of the affine function
closest to `θ^ν` on `W_I = x + □_{l+2}` and the excess `E(θ^ν, W_I)`, under `e(x + □_r; ∞) ≤ ε₂` for
`l + 2 ≤ r ≤ l + 2 + b`. The constants `k₀`, `ε_*`, `C_exc`, `C_s` depend only on `d`, and `C_F`
only on `d` and `c_*`. -/
theorem viscousResolvent_slope (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (k₀ : ℕ) (εs Cexc Cs : ℝ), 4 ≤ k₀ ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Cs ∧
    ∀ {cstar : ℝ}, 0 < cstar → ∃ CF γ₀ : ℝ, 0 < CF ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ : ℝ), k₀ + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ j ⟨M.nu, M.nu_pos⟩ lam f u → (∀ᵐ x, |f x| ≤ c) →
      ∀ (l : ℤ) (z : Fin d → ℤ),
    let x := latticePt l z
    let L := l + 2 + (b : ℤ)
    (∀ r ∈ Finset.Icc (l + 2) L, streamError M (anchoredStream hγ j) x r j.1 ≤ ε₂) →
    let Φ := CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * c
    let Mst := cubeOscillation (cube x L) L u.1 + ε₂⁻¹ * Φ
    sigmaBar M (l + 2) * cubeOscillation (cube x L) L u.1 ^ 2 ≤
        Cs * (volumeAverage (cube x L) (fun y ↦ M.nu * vecNormSq (WithLp.ofLp (u.2 y))) +
          sigmaBar M (l + 2) * Φ ^ 2) ∧
      (∀ (c' : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) u.1 c' ζ → vecNorm ζ ≤ Cs * Mst) ∧
      affineExcessScaled (l + 2) (cube x (l + 2)) u.1 ≤ Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) *
        Mst := by
  obtain ⟨k₀, εs, Cexc, Cs, hk₀, hεs, hCexc, hCs, H⟩ := streamSlope d
  refine ⟨k₀, εs, Cexc, Cs, hk₀, hεs, hCexc, hCs, fun hcstar ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H⟩ := H hcstar
  obtain ⟨CF, γ₂, hCF, hγ₂, HF⟩ := viscousResolvent_load d hd hcstar
  refine ⟨CF, min γ₁ γ₂, hCF, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ0 b ε₂ hb hε hsmall hγ j lam c hlam hc f u hu hf l z x L he Φ
  obtain ⟨hj, hk, hskew⟩ := anchoredStream_shells hγ j
  obtain ⟨U, F, hU, hUg, hF, hw, hload⟩ := HF M hM (hγ0.trans (min_le_right _ _)) hγ j hlam hc f
    u hu hf x L
  have h := H M hM (hγ0.trans (min_le_left _ _)) b ε₂ hb hε hsmall hj hk hskew l z he U F Φ
    (by positivity) hF hw
    fun r hr ↦ hload x r (Finset.mem_Icc.1 hr).2
      (TwoLevel.chainA_cube_subset x (Finset.mem_Icc.1 hr).2)
  rwa [hU, hUg] at h

/-- **Lemma 13.7 (local comparison with a source).** Let `I = x + □_l`, `x = 3^l z`, `n ≤ l`,
`W_I = x + □_{l+2}`, `V_I = x + □_{l+2+b}`, `y_Q = ⨍_Q ν|∇θ^ν|²` and `Ψ_I = σ̄_{l+2} Φ²`, and assume
(T1∞): `e(x + □_r; ∞) ≤ ε₂` for `l + 2 ≤ r ≤ l + 2 + b` and `e(W_I; l+2) ≤ ε₂`. Then (e.fo.cmp)
holds, with `T` the average of `(tr 𝕐^{(W_I)}_Q)^q` over the cells of scale `n` and `Z = Z^∞_I`. The
constants `k₀`, `ε_*`, `C_exc` depend only on `d`, and `C_cmp`, `C_F` only on `d` and `c_*`. -/
theorem viscousResolvent_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (k₀ : ℕ) (εs Cexc : ℝ), 4 ≤ k₀ ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧
    ∀ {cstar : ℝ}, 0 < cstar → ∃ Ccmp CF γ₀ : ℝ, 1 ≤ Ccmp ∧ 0 < CF ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ q : ℝ), k₀ + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 → q ∈ Set.Ioo 0 1 →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ j ⟨M.nu, M.nu_pos⟩ lam f u → (∀ᵐ x, |f x| ≤ c) →
    ∀ (l n : ℤ) (hn : n ≤ l) (z : Fin d → ℤ),
    let x := latticePt l z
    let L := l + 2 + (b : ℤ)
    (∀ r ∈ Finset.Icc (l + 2) L, streamError M (anchoredStream hγ j) x r j.1 ≤ ε₂) →
    cubeError M (l + 2) x (l + 2) (1 / 32) j.1 ≤ ε₂ →
    let Φ := CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * c
    let y := fun Q : Set (Vec d) ↦ volumeAverage Q fun p ↦ M.nu * vecNormSq (WithLp.ofLp (u.2 p))
    let T := ((cubeCells z l n hn).card : ℝ)⁻¹ *
      ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M x (l + 2) Q j.1) ^ q
    let Z := shellFieldSize γ x l fun p ↦ anchoredStream hγ j p - cutoffSum (l + 2) j.1 p
    ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, y Q ^ q ≤
      Ccmp * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2)) + ε₂ ^ (2 * q) +
          (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ q * Z ^ (2 * q)) * y (cube x L) ^ q +
        Ccmp * (ε₂ ^ (-(2 * q)) * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2))) + 1 + γ ^ q * Z ^ (2 * q)) *
          (sigmaBar M (l + 2) * Φ ^ 2) ^ q := by
  obtain ⟨k₀, εs, Cexc, hk₀, hεs, hCexc, H⟩ := streamComparison d hd
  refine ⟨k₀, εs, Cexc, hk₀, hεs, hCexc, fun hcstar ↦ ?_⟩
  obtain ⟨Ccmp, γ₁, hCcmp, hγ₁, H⟩ := H hcstar
  obtain ⟨CF, γ₂, hCF, hγ₂, HF⟩ := viscousResolvent_load d hd hcstar
  refine ⟨Ccmp, CF, min γ₁ γ₂, hCcmp, hCF, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ0 b ε₂ q hb hε hsmall hq hγ j lam c hlam hc f u hu hf l n hn z x L he heW Φ
  obtain ⟨hj, hk, hskew⟩ := anchoredStream_shells hγ j
  obtain ⟨U, F, -, hUg, hF, hw, hload⟩ := HF M hM (hγ0.trans (min_le_right _ _)) hγ j hlam hc f
    u hu hf x L
  have h := H M hM (hγ0.trans (min_le_left _ _)) b ε₂ q hb hε hsmall hq hj hk hskew l n hn z
    he heW U F Φ
    (by positivity) hF hw fun r hr ↦ hload x r (Finset.mem_Icc.1 hr).2
      (TwoLevel.chainA_cube_subset x (Finset.mem_Icc.1 hr).2)
  rwa [hUg] at h

end ScalarMultifractal.Forced
