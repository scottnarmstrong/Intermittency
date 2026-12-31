module

public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import QuenchedIntermittency.Separation.CameronMartin.Shift
public import QuenchedIntermittency.Separation.DirField.Strain
public import AnomalousScaling.Exports.CutoffP3
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Separation.DirMain.Direction
import QuenchedIntermittency.Separation.Growth.Induction.Event
import QuenchedIntermittency.Separation.Growth.Main.Moment
import QuenchedIntermittency.Separation.Growth.Main.ShiftedField
import QuenchedIntermittency.Separation.Growth.Symmetric.Shift

/-! # The joint shifted growth and structure function bounds, with the symmetric cost

Proposition 10.3 of *Quenched intermittency* (`08-separation.tex:57-75, 123-128`), with the
Cameron–Martin direction of Lemma 10.2 and the common background event of Lemma 10.1. The event is
invariant under the change of sign of all shells, so the shift costs only `exp (-K² S / 2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Separation

private theorem qigrowD_depth_weight {d : ℕ} (hd : 0 < (d : ℝ))
    (p N S c X K B : ℝ) :
    ENNReal.ofReal ((d : ℝ) ^ (-p / 2) * (3 : ℝ) ^ (-(d * (N - 2))) *
        (1 / 4 * Real.exp (c * X * S)) ^ p) *
        (ENNReal.ofReal (Real.exp (-(K ^ 2 * S) / 2)) * ENNReal.ofReal (Real.exp (-B * (N + 1)))) =
      ENNReal.ofReal ((4 * Real.sqrt (d : ℝ)) ^ (-p) *
        (3 : ℝ) ^ (-(d * (N - 2))) * Real.exp ((c * p * X - K ^ 2 / 2) * S - B * (N + 1))) := by
  have hbase : (4 * Real.sqrt (d : ℝ)) ^ (-p) = (d : ℝ) ^ (-p / 2) * (1 / 4 : ℝ) ^ p := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hd.le, show (1 / 2 : ℝ) * -p = -p / 2 by ring,
      mul_comm, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.inv_rpow (by norm_num)]
    norm_num
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity), hbase,
    Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_add,
    show (c * p * X - K ^ 2 / 2) * S - B * (N + 1) =
      c * X * S * p + (-(K ^ 2 * S) / 2 + -B * (N + 1)) by ring, Real.exp_add (c * X * S * p)]
  congr 1
  ring

/-- Proposition 10.3(a,b). On the background event the shifted affine Dirichlet solution has a large
central-cell mean gradient. The unshifted annealed structure function has the finite-depth lower
bound with the exponent `(cpK√γ − K²/2)S − B(N + 1)`. -/
theorem qib2_shifted_growth_and_structureFn_lower_bound_v2 (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ cG : ℝ, 0 < cG → ∀ rstar : ℕ,
    ∃ (c : ℝ) (r₀ Ls Ds : ℤ) (Kmin : ℝ)
      (_hr₀ : 0 < r₀) (_hLs : 0 < Ls) (_hDs : 0 < Ds),
      0 < c ∧ (rstar : ℤ) ≤ r₀ ∧ 1 ≤ Kmin ∧
      ∃ C : ℝ, 0 < C ∧
      ∃ (direction : ∀ Mg : ABKModel d, IsShellModel Mg Mg.gamma cG → IsRotationInvariant Mg →
        IsCentredGaussianProcess qicm_coord Mg.P.toMeasure → ShellField d),
      ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∀ K : ℝ, Kmin ≤ K → ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γK →
      ∀ M Mg : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (hMg : IsShellModel Mg γ cG) (hRotg : IsRotationInvariant Mg)
        (hGauss : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure),
      ∀ (R : Measure (ℤ → ShellField d)) (_ : IsProbabilityMeasure R),
      M.P.toMeasure = (Mg.P.toMeasure.prod R).map (fun pair ↦ qicm_addShells pair.1 pair.2) →
      let P₀ := (ShellField.zeroShellLaw Mg.P).toMeasure
      let f := direction Mg ⟨rfl, hMg.2⟩ hRotg hGauss
        ∃ (Z : ShellField d → ℝ)
          (hZ : MemLp Z 2 P₀),
          hZ.toLp Z ∈ qicm_gaussianSpace qicm_shellCoord P₀ ∧
          (∫ j, Z j ^ 2 ∂P₀) = 1 ∧
          (∀ x i m, f x i m = ∫ j, j x i m * Z j ∂P₀) ∧
          tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) ∧
          (∀ x, shellWeight 0 f x ≤ C) ∧
          (∀ (L : ℤ) (_hL : r₀ + 3 ≤ L) (ξ : Vec d),
            ∃ w : H10Function (cube (0 : Vec d) L),
              IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
                w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
              cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
                C * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
              ∀ (J : ℤ) (_hJ : 2 ≤ J),
                let V := cube (0 : Vec d) (-J)
                let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
                  (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
                vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
                  (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
                  affineExcessScaled (-J) V u.toFun ≤
                  C * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
                    vecNorm ξ) ∧
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
          ∀ (m : ℤ) (hdepth : Ls + 2 + Ds ≤ m - n),
            let S := qigrowA_count n m Ls Ds
            let I := qigrowA_prefix n m Ls Ds S
            let U := cube (0 : Vec d) m
            (∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
              ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤ M.P.toMeasure G ∧
              ∀ ω ∈ G,
                (∀ (l ell : ℤ) (i j : Fin d),
                  TendstoUniformlyOn
                    (fun q x ↦ Cutoff.finiteLowerCutoff l q ω x i j)
                    (fun x ↦ cutoffSum l ω x i j) atTop (cube (0 : Vec d) ell)) ∧
                (∀ r : ℤ, n ≤ r → r ≤ m →
                  homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
                (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) ∧
                (∃ u : H1Function U,
                  IsDivFormWeakSolutionOn
                    (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 ∧
                  ∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
                    fun x ↦ u.toFun x - vecDot (basisVec 0) x) ∧
                ∀ u : H1Function U,
                  IsDivFormWeakSolutionOn
                    (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 →
                  (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
                    fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
                  1 / 4 * Real.exp (c * K * Real.sqrt γ * (S : ℝ)) ≤
                    vecNorm (volumeAverageVec (cube 0 n) u.grad)) ∧
            (∀ p : ℝ, 2 ≤ p → ∀ e' : Vec d, vecNorm e' = 1 →
              let N : ℝ := (m : ℝ) - n
              ENNReal.ofReal ((4 * Real.sqrt (d : ℝ)) ^ (-p) *
                (3 : ℝ) ^ (-((d : ℝ) * (N - 2))) *
                Real.exp ((c * p * K * Real.sqrt γ - K ^ 2 / 2) * (S : ℝ) - B * (N + 1))) ≤
                structureFn M e' p m n (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, hEvent⟩ := qigrowB_shifted_induction d hd _hcstar
  refine ⟨B, hB, fun cG hcG rstar ↦ ?_⟩
  obtain ⟨rDir, C, hC, hDir⟩ := qidir_direction d cG hcG
  obtain ⟨c, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc, hr, hDs, hKmin, hEvent⟩ :=
    hEvent cG hcG C hC (max rstar rDir)
  have hrstar : (rstar : ℤ) ≤ r₀ := (Int.ofNat_le.mpr (le_max_left ..)).trans hr
  have hrDir : (rDir : ℤ) ≤ r₀ := (Int.ofNat_le.mpr (le_max_right ..)).trans hr
  let direction (Mg : ABKModel d) (hMg : IsShellModel Mg Mg.gamma cG)
      (hRotg : IsRotationInvariant Mg) (hGauss : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure) :=
    (hDir Mg Mg.gamma hMg hRotg hGauss r₀ hrDir).choose
  refine ⟨c, r₀, L, Ds, Kmin, hr₀, by omega, hDs, hc, hrstar, hKmin, C, hC, direction, ?_⟩
  intro κ hκ K hK Cmol hCmol
  obtain ⟨γK, hγK, hγK₁, hEvent⟩ := hEvent K hK Cmol hCmol κ hκ
  refine ⟨γK, hγK, hγK₁, ?_⟩
  intro γ hγ hsmall M Mg hM hRot hMg hRotg hGauss R hR hlaw P₀ f
  let : IsProbabilityMeasure R := hR
  obtain ⟨Z, hZ, hZG, hZ₂, hcov, hsupp, hf, hw⟩ :=
    (hDir Mg Mg.gamma ⟨rfl, hMg.2⟩ hRotg hGauss r₀ hrDir).choose_spec
  refine ⟨Z, hZ, hZG, hZ₂, hcov, hsupp, hf, hw, ?_⟩
  intro n hmol m hdepth S I U
  obtain ⟨G, hGm, hGinv, hprob, hG⟩ :=
    hEvent γ hγ hsmall M hM hRot f hsupp hf (fun ξ ↦ by
      obtain ⟨w, hwEq, hwOsc, hwFit⟩ := hw L hL ξ
      exact ⟨w, hwEq, hwOsc, hwFit J hJ⟩) n m hdepth hmol
  constructor
  · refine ⟨G, hGm, hprob, fun ω hω ↦ ?_⟩
    obtain ⟨hconv, herr, hsize, ⟨u, hu, hbdy, _⟩, hgrowth⟩ := hG ω hω
    exact ⟨hconv, herr, hsize, ⟨u, hu, hbdy⟩, hgrowth⟩
  intro p hp e' he' N
  let X := K * Real.sqrt γ
  have hm : n + 2 ≤ m := by omega
  have hind := qigrowC_active_indices (show 0 ≤ L by omega) hDs hdepth
  have hcard : (I.card : ℝ) = (S : ℝ) := by exact_mod_cast hind.1
  let a := (1 / 4 : ℝ) * Real.exp (c * X * (S : ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let A := {ω : ℤ → ShellField d |
    a ≤ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube 0 n) ω) (basisVec 0))}
  have hsub (ω : ℤ → ShellField d) (hω : ω ∈ G) :
      qicm_addShells ω (qicm_shellShift Mg.gamma f K I) ∈ A := by
    obtain ⟨_, _, _, ⟨u, hu, hbdy, havg⟩, hgrowth⟩ := hG ω hω
    change a ≤ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube 0 n)
      (qicm_addShells ω (qicm_shellShift Mg.gamma f K I))) (basisVec 0))
    rw [hMg.1, havg]
    simpa only [a, X, mul_assoc c K (Real.sqrt γ)] using hgrowth u hu hbdy
  have hμ := qigrowD_measure_shellShift_ge hGauss hlaw hZ hZG hcov K I hGm hGinv hsub
  rw [hZ₂, mul_one, hcard] at hμ
  have hcell := qigrowC_structureFn_ge_centralCell hd _hcstar hM hRot hm hp e' he' ha
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [show c * p * K * Real.sqrt γ = c * p * X by dsimp only [X]; ring,
    ← qigrowD_depth_weight hdpos p N S c X K B]
  exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl hprob).trans hμ)).trans hcell

end QuenchedIntermittency.Separation
