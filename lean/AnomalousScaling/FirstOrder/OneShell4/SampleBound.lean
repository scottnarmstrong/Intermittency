module

public import AnomalousScaling.FirstOrder.OneShell4.Pathwise
public import AnomalousScaling.FirstOrder.OneShell4.UpperFactor
public import AnomalousScaling.FirstOrder.OneShell4.Slope
import all AnomalousScaling.FirstOrder.OneShellA.Solutions
import all AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.FirstOrder.OneShell4.Drift
import AnomalousScaling.FirstOrder.OneShell4.Fresh
import AnomalousScaling.FirstOrder.OneShell4.RemainderAlgebra
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Column bound for an intermediate shell

Insert the upper-shell maximum and the common fresh datum into the
deterministic estimate and read out the corresponding column of the slope.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Absorb the normalized shell-size constant into the remainder in (e.fo.rem). -/
private theorem band_absorb {γ h S Z ξ T A : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 1 ≤ h)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hξ : 0 ≤ ξ) (hT : 0 ≤ T) (hA : 1 ≤ A) :
    let a := √γ * Z
    let B := A * a
    let b := 1 + ξ
    let W := γ ^ (-(1 / 128) : ℝ)
    let Y := 1 + W * S
    let X := (1 + Z) ^ 3 * b ^ 3 * (1 + (√γ)⁻¹ * T)
    h * B * b * Y * S + W * B * b * S + h * B * (b * S + T) +
      W * h * B ^ 2 * b + h ^ 2 * B ^ 2 * b * Y ≤
      (6 * A ^ 2) * (γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X * Y ^ 2 * (S + √γ)) := by
  intro a B b W Y X
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hW : 0 ≤ W := Real.rpow_nonneg hγ.le _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hA2 : A ≤ A ^ 2 := le_self_pow₀ hA (by decide)
  have f₁ := mul_le_mul_of_nonneg_right hA2 (show 0 ≤ h * a * b * Y * S by positivity)
  have f₂ := mul_le_mul_of_nonneg_right hA2 (show 0 ≤ W * a * b * S by positivity)
  have f₃ := mul_le_mul_of_nonneg_right hA2 (show 0 ≤ h * a * (b * S + T) by positivity)
  have H := oneShell_band_remainder_algebra hγ hγ1 hh hS hZ hξ hT
  calc
    _ ≤ A ^ 2 * (h * a * b * Y * S + W * a * b * S + h * a * (b * S + T) +
        W * h * a ^ 2 * b + h ^ 2 * a ^ 2 * b * Y) := by
      dsimp only [B]
      nlinarith only [f₁, f₂, f₃]
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (by ring)

private theorem band_price {γ h S Z ξ T A Cp b₀ T₀ q X : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 1 ≤ h)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hξ : 0 ≤ ξ) (hT : 0 ≤ T) (hA : 1 ≤ A)
    (hCp : 0 ≤ Cp) (hb : b₀ ≤ 1 + ξ) (hT' : T₀ ≤ T) (hq : 0 ≤ q)
    (hX : (1 + Z) ^ 3 * (1 + ξ) ^ 3 * (1 + (√γ)⁻¹ * T) ≤ X) :
    let B := A * (√γ * Z)
    let W := γ ^ (-(1 / 128) : ℝ)
    let Y := 1 + W * S
    let C := Cp * (1 + 6 * A ^ 2)
    Cp * (q + h * B * b₀ * Y * S + W * B * b₀ * S + h * B * (b₀ * S + T₀) +
        W * h * B ^ 2 * b₀ + h ^ 2 * B ^ 2 * b₀ * Y) ≤
      C * q + C * γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X * Y ^ 2 * (S + √γ) := by
  intro B W Y C
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : 0 ≤ W := Real.rpow_nonneg hγ.le _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  let b := 1 + ξ
  let X₀ := (1 + Z) ^ 3 * b ^ 3 * (1 + (√γ)⁻¹ * T)
  have hX₀ : 0 ≤ X₀ := by dsimp only [X₀, b]; positivity
  have hXpos := hX₀.trans hX
  have HR := band_absorb hγ hγ1 hh hS hZ hξ hT hA
  calc
    _ ≤ Cp * (q + h * B * b * Y * S + W * B * b * S + h * B * (b * S + T) +
        W * h * B ^ 2 * b + h ^ 2 * B ^ 2 * b * Y) := by gcongr
    _ ≤ Cp * (q + (6 * A ^ 2) * (γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X₀ * Y ^ 2 * (S + √γ))) :=
      by
        apply mul_le_mul_of_nonneg_left _ hCp
        linarith only [HR]
    _ ≤ _ := by
      let F := γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X * Y ^ 2 * (S + √γ)
      have hF : 0 ≤ F := by dsimp only [F]; positivity
      have hF' : γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X₀ * Y ^ 2 * (S + √γ) ≤ F := by
        dsimp only [F]
        gcongr
      calc
        _ ≤ Cp * (q + 6 * A ^ 2 * F) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hF' (by positivity))) hCp
        _ ≤ _ := by
          have h : Cp * (q + 6 * A ^ 2 * F) ≤ C * q + C * F := by
            dsimp only [C]
            nlinarith only [mul_nonneg hCp hF, mul_nonneg hq (show 0 ≤ Cp * (6 * A ^ 2) by positivity)]
          exact h.trans_eq (by dsimp only [F]; ring)

private theorem band_inputs (d Nstar : ℕ) [NeZero d] {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) :
    ∃ A γ₀ : ℝ, 1 ≤ A ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d),
      IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ M.gamma →
      ∀ (L' L m k : ℤ), L' ≤ L → L ≤ m → L' < k → k ≤ L →
      m - L' ≤ (Nstar : ℤ) * h →
      ∀ (z : Vec d), cube z L ⊆ cube (0 : Vec d) m →
      ∀ (p : (ℤ → ShellField d) × ShellField d × ShellField d), Cutoff.LowerTailGood p.1 →
      let σ := sigmaBar M L'
      let Z := (oneShellMaximum M.gamma L' m (oneShellBandCopies k) p).toReal
      let B := A * (√M.gamma * Z)
      (∀ a ∈ ({p.1 k, p.2.1, p.2.2} : Set (ShellField d)),
        σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (0 : Vec d) m)) a).toReal ≤ B) ∧
      (∀ q ∈ cube z L, vecNorm (bandForcing p.1 m L q) ≤ σ * B * (3 : ℝ) ^ (-L)) ∧
      ∀ q ∈ cube z L, ∀ r ∈ cube z L, vecNorm (bandForcing p.1 m L q - bandForcing p.1 m L r) ≤
        σ * B * (3 : ℝ) ^ (-(2 * L)) * vecNorm (q - r) := by
  obtain ⟨Cd, γd, hCd, hγd, HD⟩ := exists_oneShell_band_drift_le d hc hκ hκ1 Nstar
  obtain ⟨Cs, γs, hCs, hγs, HS⟩ := exists_shellSize_zero_le_oneShellMaximum d hc hκ hκ1 Nstar
  let A := 1 + Cd + Cs
  refine ⟨A, min γd γs, by dsimp only [A]; linarith only [hCd, hCs], lt_min hγd hγs, ?_⟩
  intro M hM hγ h hh L' L m k hL hLm hk' hk hgap z hz p htail σ Z B
  have hσ : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  have hZf : oneShellMaximum M.gamma L' m (oneShellBandCopies k) p ≠ ⊤ := by
    exact iSup_ne_top fun a : Fin 3 × Finset.Ioc L' m ↦ by
      have hbdd := ((isBox_cube (0 : Vec d) (m + 2)).isBounded.subset
        (foNbhd_subset_cube_add_two (0 : Vec d) (Finset.mem_Ioc.1 a.2.2).2))
      have hf := chain_shellSize_ne_top a.2 (oneShellBandCopies k (a.1, a.2) p) hbdd
      simp only [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hf
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hbnd a : σ⁻¹ *
      (Root.shellSize 0 k (foNbhd k (cube (0 : Vec d) m)) (oneShellBandCopies k (a, k) p)).toReal ≤ B := by
    have H := HS M hM.2.1 (hγ.trans (min_le_right _ _)) h hh L' m hgap
      (oneShellBandCopies k) a k (Finset.mem_Ioc.2 ⟨hk', hk.trans hLm⟩) p
    have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZf) H
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hσ.le),
      ENNReal.toReal_ofReal (by positivity)] at hn
    refine hn.trans ?_
    change Cs * √M.gamma * Z ≤ B
    dsimp only [B, A]
    nlinarith only [mul_nonneg (show 0 ≤ 1 + Cd by positivity) (mul_nonneg (Real.sqrt_nonneg M.gamma) hZ)]
  have hdrift := HD M hM (hγ.trans (min_le_left _ _)) h hh L' L m hL hLm hgap z hz
    (oneShellBandCopies k) 0 p htail
  have hdrift' : Cd * σ * √M.gamma * Z ≤ σ * B := by
    dsimp only [B, A]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 1 + Cs) (mul_nonneg hσ.le (mul_nonneg (Real.sqrt_nonneg M.gamma) hZ))]
  refine ⟨?_, fun q hq ↦ (hdrift.1 q hq).trans
    (mul_le_mul_of_nonneg_right hdrift' (zpow_nonneg zero_le_three _)),
    fun q hq r hr ↦ (hdrift.2 q hq r hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdrift' (zpow_nonneg zero_le_three _)) (vecNorm_nonneg _))⟩
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact hbnd 0
  · have H := hbnd 1
    change σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (0 : Vec d) m))
      (Function.update p.1 k p.2.1 k)).toReal ≤ B at H
    rwa [Function.update_self] at H
  · have H := hbnd 2
    change σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (0 : Vec d) m))
      (Function.update p.1 k p.2.2 k)).toReal ≤ B at H
    rwa [Function.update_self] at H

private theorem band_read_column {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) {k : ℤ} (hk : k ≤ L)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (J : ShellField d) (ξ : Vec d) :
    let x := latticePt n (0 : Fin d → ℤ)
    let z := latticePt n i.1.1
    let y := latticePt n i.1.2
    let ω' := Function.update ω k J
    let ζ := matVecMul (1 + osaT M i m ω) ξ
    ∀ (u u' : H1Function (cube x m)) (v v' : H1Function (cube z L)),
    IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) u 0 →
    IsDivFormWeakSolutionOn (coeffField M.nu m ω') (cube x m) u' 0 →
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) v 0 →
    IsDivFormWeakSolutionOn (coeffField M.nu L ω') (cube z L) v' 0 →
    (∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)]
      fun p ↦ u.toFun p - vecDot ξ p) →
    (∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)]
      fun p ↦ u'.toFun p - vecDot ξ p) →
    (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
      fun p ↦ v.toFun p - vecDot ζ p) →
    (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
      fun p ↦ v'.toFun p - vecDot ζ p) →
    let w := fun p ↦ (u.toFun p - u'.toFun p) - (v.toFun p - v'.toFun p)
    ∀ hw : MemLp w 2 (volume.restrict (cube y L')),
    matVecMul (coarseSlope M hs i ω - resampledSlope M hs i k ω J) ξ =
      affineSlope (cube y L') (cube_isDomain y L') (hw.toLp w) := by
  intro x z y ω' ζ u u' v v' hu hu' hv hv' hbu hbu' hbv hbv' w hw
  have hT := oneShell_band_osaT_eq M hs i hω
  have hT' : blockFresh M hs i ω' = osaT M i m ω :=
    (oneShell_blockFresh_update_of_le M hs i hk hω J).trans hT.symm
  have hT₀ : blockFresh M hs i ω = osaT M i m ω := hT.symm
  have hu0 : twoU M n m ω ξ =ᵐ[volume.restrict (cube x m)] u.toFun :=
    osa_toL2_solution (compare_cube_domain x m).1 (cube_isDomain x m) _ ξ hu hbu
  have hu1 : twoU M n m ω' ξ =ᵐ[volume.restrict (cube x m)] u'.toFun :=
    osa_toL2_solution (compare_cube_domain x m).1 (cube_isDomain x m) _ ξ hu' hbu'
  have hv0 : twoV M hs i ω ξ =ᵐ[volume.restrict (cube z L)] v.toFun := by
    unfold twoV solutionFun
    rw [hT₀]
    exact osa_toL2_solution (compare_cube_domain z L).1 (cube_isDomain z L) _ ζ hv hbv
  have hv1 : twoV M hs i ω' ξ =ᵐ[volume.restrict (cube z L)] v'.toFun := by
    unfold twoV solutionFun
    rw [hT']
    exact osa_toL2_solution (compare_cube_domain z L).1 (cube_isDomain z L) _ ζ hv' hbv'
  refine oneShell_resampled_coarseSlope_apply M hs i k ω J ξ hw ?_
  have hWV := osa_sub₁ hs i
  have hWU := hWV.trans (osa_sub₂ hs i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWU hu0,
    ae_restrict_of_ae_restrict_of_subset hWU hu1,
    ae_restrict_of_ae_restrict_of_subset hWV hv0, ae_restrict_of_ae_restrict_of_subset hWV hv1]
    with p h0 h1 h2 h3
  change w p = twoW M hs i ω ξ p - twoW M hs i ω' ξ p
  simp only [twoW, h0, h1, h2, h3, w]
  ring

/-- The pathwise Step 4 bound for one column on the two-copy sample. -/
theorem oneShell_band_sample_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : 0 < cstar) (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ (M : ABKModel d), IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
      ∀ h : ℕ, 1 ≤ h → (h : ℤ) = blockLength κ M.gamma →
      ∀ n L' L m : ℤ, m - L' = (j + 1) * h → L' ≤ L - 6 → L + 2 ≤ m →
      ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
        (k : ℤ), L' < k → k ≤ L →
      ∀ (p : (ℤ → ShellField d) × ShellField d × ShellField d), Cutoff.LowerTailGood p.1 →
      let xV : Fin 2 → Vec d := ![latticePt n 0, latticePt n i.1.1]
      let mV : Fin 2 → ℤ := ![m, L]
      let η : Fin 3 × Fin 2 → CoeffField d := fun a ↦
        coeffField M.nu (mV a.2) (fun l ↦ oneShellBandCopies k (a.1, l) p)
      let x := xV 0
      let z := xV 1
      let y := latticePt n i.1.2
      let σ := sigmaBar M L'
      IsFoGood s σ L' (εbar / (2 * j * h)) (fun a : Fin 3 × Fin 2 ↦ xV a.2)
        (fun a : Fin 3 × Fin 2 ↦ mV a.2) η →
      ∀ (e : Fin d) (u : Fin 3 → H1Function (cube x m)) (v : Fin 3 → H1Function (cube z L)),
      let ξ := basisVec e
      let ζ := matVecMul (1 + osaT M i m p.1) ξ
      (∀ a, IsDivFormWeakSolutionOn (η (a, 0)) (cube x m) (u a) 0 ∧
        ∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)]
          fun p ↦ (u a).toFun p - vecDot ξ p) →
      (∀ a, IsDivFormWeakSolutionOn (η (a, 1)) (cube z L) (v a) 0 ∧
        ∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
          fun p ↦ (v a).toFun p - vecDot ζ p) →
      let qP z₀ t := foNegForcing σ z₀ t (partitionForcing (p.1 k) k x m (u 1).toFun) +
        foNegForcing σ z₀ t (partitionForcing p.2.1 k x m (u 2).toFun)
      let qV := foNegForcing σ z L (partitionForcing (p.1 k) k z L (v 1).toFun) +
        foNegForcing σ z L (partitionForcing p.2.1 k z L (v 2).toFun)
      let S := foSigma s σ L' m (fun a : Fin 3 × Fin 2 ↦ xV a.2) (fun a : Fin 3 × Fin 2 ↦ mV a.2) η
      vecNorm (matVecMul (coarseSlope M hs' i p.1 - resampledSlope M hs' i k p.1 p.2.1) ξ) ≤
        C * (qP x m + (∑ t ∈ Finset.Ioc (L - 6) (m - 2), qP y t) + qV) +
        C * M.gamma ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 * oneShellBandFactor M i k p *
          (1 + M.gamma ^ (-(1 / 128) : ℝ) * S) ^ 2 * (S + √M.gamma) := by
  obtain ⟨Cp, ε, hCp, hε, hε1, HP⟩ := oneShell_band_pathwise d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨A, γi, hA, hγi, HI⟩ := band_inputs d Nstar hc hκ hκ1
  let C := Cp * (1 + 6 * A ^ 2)
  refine ⟨C, ε, min γi (1 / 256), by dsimp only [C]; positivity,
    hε, hε1, lt_min hγi (by norm_num), min_le_right _ _, ?_⟩
  intro M hM hγ h hh1 hh n L' L m hm hL6 hLm hs' i k hk' hk p htail
    xV mV η x z y σ hgood e u v ξ ζ hu hv qP qV S
  have hγ₀ := M.shellPrefix.gamma_pos
  have hγ256 := hγ.trans (min_le_right _ _)
  have hσ : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hsub : cube z L ⊆ cube x m := osa_sub₂ hs' i
  have hx : x = 0 := by ext a; simp [x, xV, latticePt]
  have hgap : m - L' ≤ (Nstar : ℤ) * h := hm.trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg h))
  let Z := (oneShellMaximum M.gamma L' m (oneShellBandCopies k) p).toReal
  let B := A * (√M.gamma * Z)
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hJ, hf, hlip⟩ := HI M hM (hγ.trans (min_le_left _ _)) h hh L' L m k hs'.2.1
    hs'.2.2 hk' hk hgap z (hx ▸ hsub) p htail
  let U := cube y L'
  have hWU := osa_sub₁ hs' i
  have huL a : MemLp (u a).toFun 2 (volume.restrict U) :=
    (u a).memL2.mono_measure (Measure.restrict_mono (hWU.trans hsub) le_rfl)
  have hvL a : MemLp (v a).toFun 2 (volume.restrict U) :=
    (v a).memL2.mono_measure (Measure.restrict_mono hWU le_rfl)
  let w := fun q ↦ ((u 0).toFun q - (u 1).toFun q) - ((v 0).toFun q - (v 1).toFun q)
  have hw : MemLp w 2 (volume.restrict U) := ((huL 0).sub (huL 1)).sub ((hvL 0).sub (hvL 1))
  have H := HP M.gamma hγ₀ hγ256 h hh1 hh σ M.nu hσ M.nu_pos n L' L m hm hL6 hLm hs' i k hk' hk
    p.1 htail p.2.1 p.2.2 hgood B hB
    (fun J hJ' ↦ by
      change σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x m)) J).toReal ≤ B
      rw [hx]
      exact hJ J hJ')
    hf hlip ξ ζ u v hu hv hw
  rw [band_read_column M hs' i hk htail p.2.1 ξ (u 0) (u 1) (v 0) (v 1)
    (hu 0).1 (hu 1).1 (hv 0).1 (hv 1).1 (hu 0).2 (hu 1).2 (hv 0).2 (hv 1).2 hw]
  refine H.trans ?_
  let T := osaT M i m p.1
  let b := 1 + vecNorm ζ
  have hξ : vecNorm ξ ≤ 1 := Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.vecNorm_basisVec_le_one e
  have hb : vecNorm ξ + vecNorm ζ ≤ b := add_le_add hξ le_rfl
  have hTb : vecNorm (ζ - ξ) ≤ matrixOperatorNorm T := by
    have h : ζ - ξ = matVecMul T ξ := by
      change (1 + T).mulVec ξ - ξ = T.mulVec ξ
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
    rw [h]
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hξ (matrixOperatorNorm_nonneg _)).trans_eq (mul_one _))
  have hS : 0 ≤ S := foSigma_nonneg hs ..
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  let X := (1 + Z) ^ 3 * b ^ 3 * (1 + (√M.gamma)⁻¹ * matrixOperatorNorm T)
  have hX : X ≤ oneShellBandFactor M i k p := by
    refine Finset.single_le_sum (f := fun e ↦ (1 + Z) ^ 3 *
      (1 + vecNorm (matVecMul (1 + T) (basisVec e))) ^ 3 *
      (1 + (√M.gamma)⁻¹ * matrixOperatorNorm T)) ?_ (Finset.mem_univ e)
    intro e _
    exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg
      (add_nonneg zero_le_one (vecNorm_nonneg _)) _))
      (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg M.gamma))
        (matrixOperatorNorm_nonneg T)))
  let q := qP x m + (∑ t ∈ Finset.Ioc (L - 6) (m - 2), qP y t) + qV
  have hq : 0 ≤ q := by
    have hn z₀ t : 0 ≤ qP z₀ t := add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..)
    exact add_nonneg (add_nonneg (hn ..) (Finset.sum_nonneg fun t _ ↦ hn y t))
      (add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..))
  exact band_price hγ₀ (hγ256.trans (by norm_num)) hhR hS hZ (vecNorm_nonneg ζ)
    (matrixOperatorNorm_nonneg T) hA hCp.le hb hTb hq hX

end AnomalousScaling.FirstOrder
