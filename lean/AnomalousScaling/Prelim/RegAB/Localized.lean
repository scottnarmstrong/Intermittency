module

public import AnomalousScaling.Prelim.RegAB.PathEstimate
public import AnomalousScaling.Prelim.RegAB.Representative
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge

/-!
# Localized regularity

The oscillation and representative estimates in AZ Lemma
`l.pre.regularity` (b), sections/05-preliminaries.tex:315–323.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

/-- The localized regularity lemma, with the cubes in any orthogonal frame. -/
theorem exists_regularity_localized (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ (ε₀ ϑ t₀ h₀ CX C : ℝ),
      ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ ϑ ∈ Set.Ioc 0 1 ∧ t₀ ∈ Set.Ioc 0 1 ∧
      8 ≤ h₀ ∧ 1 ≤ CX ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℝ), h₀ ≤ h → ∀ T : Finset ℤ,
        (∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) →
      ∀ {l₁ m : ℤ}, l₁ ≤ m →
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (z : Vec d) (Z : Set (Vec d)),
      {x : Vec d | ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ l₁} ⊆ Z →
      ∀ (ω : ℤ → ShellField d),
      let W := rotCube R z (l₁ + 1)
      let H₀ := Metric.ball z (14 / 27 * (3 : ℝ) ^ l₁)
      let H := matVecMul R '' H₀
      let σbar : ℤ → ℝ := fun k ↦ Annealed.sigmaBar M k
      let X := badScaleCount M.nu σbar T R ω l₁ m Z ϑ (regularityThreshold T l₁ h ε₀)
      ∀ (K : Vec d → Mat d), IsSkewW2Infty W K →
      (K = 0 ∨ skewSize (σbar m) m W K ≤ ENNReal.ofReal t₀) →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W),
        IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y + K y) W u g →
      ∀ (Cδ : ℝ), 1 ≤ Cδ →
      let N := normalizedSize σbar Cδ (l₁ + 1) W u.toFun g
      let Mloc := (if X = ∞ then ∞ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) * N
      (∀ x ∈ H₀, ∀ l ≤ l₁, ENNReal.ofReal (cubeOscillation (rotCube R x l) l u.toFun) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) * Mloc) ∧
      (Mloc ≠ ∞ → ∃ v : Vec d → ℝ, ContinuousOn v H ∧ v =ᵐ[volume.restrict H] u.toFun ∧
        (∀ x ∈ H, ∀ y ∈ H, |v x - v y| ≤
          C * Mloc.toReal * (3 : ℝ) ^ ((l₁ : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) ∧
        ∀ x ∈ H, |v x - volumeAverage (rotCube R z l₁) u.toFun| ≤ C * Mloc.toReal * (3 : ℝ) ^ l₁) := by
  classical
  obtain ⟨γ₀, hγ₀, ε₀, ϑ, t₀, h₀, CX, Cp, hε, hϑ, ht, hh₀, hCX, hCp, hpath⟩ :=
    exists_regularity_pathOscillation d hd hcstar
  obtain ⟨Ch, hCh, hrep⟩ := exists_regularity_representative_of_oscillation d
  let P := (3 : ℝ) ^ ((d : ℝ) + 2)
  let Co := P * Cp
  let C := Ch * Co
  have hP : 1 ≤ P := Real.one_le_rpow (by norm_num) (by positivity)
  have hCo : 1 ≤ Co := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ Co := mul_le_mul hP hCp zero_le_one (by positivity)
  have hC : 1 ≤ C := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ C := mul_le_mul hCh hCo zero_le_one (by positivity)
  refine ⟨γ₀, hγ₀, ε₀, ϑ, t₀, h₀, CX, C, hε, hϑ, ht, hh₀, hCX, hC, ?_⟩
  intro γ M hM hγ h hh T hgap l₁ m hlm R hR z Z hZ ω W H₀ H σbar X K hK hsize g hg u hu Cδ hCδ N Mloc
  have hsize' : skewSize (σbar m) m W K ≤ ENNReal.ofReal t₀ := by
    rcases hsize with rfl | hs
    · have hD : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
        le_antisymm matrixDerivativeNorm_zero_le (ShellField.matrixDerivativeNorm_nonneg _)
      have hDD : ShellField.matrixSecondDerivativeNorm (0 : ShellField.MatrixSecondDerivative d) = 0 :=
        le_antisymm matrixSecondDerivativeNorm_zero_le (ShellField.matrixSecondDerivativeNorm_nonneg _)
      have hz : essSup (fun _ : Vec d ↦ (0 : ℝ≥0∞)) (volume.restrict W) = 0 := essSup_const_bot
      simp [skewSize, frozen_matrixDerivativeNorm_eq, frozen_matrixSecondDerivativeNorm_eq, hD, hDD, hz]
    · exact hs
  have hW (x : Vec d) (hx : x ∈ H₀) (l : ℤ) (hl : l ≤ l₁) :
      rotCube R x l ⊆ W := Set.image_mono <| by
    intro y hy
    change ‖x - z‖ < 14 / 27 * (3 : ℝ) ^ l₁ at hx
    have := norm_sub_le_norm_sub_add_norm_sub y x z
    have h₁ := mem_cube_iff_norm_sub_lt.1 hy
    have h₂ : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ l₁ := zpow_le_zpow_right₀ (by norm_num) hl
    have h₃ : 0 < (3 : ℝ) ^ l₁ := zpow_pos three_pos _
    apply mem_cube_iff_norm_sub_lt.2
    rw [zpow_add_one₀ three_pos.ne']
    linarith only [hx, this, h₁, h₂, h₃]
  have hO0 : 0 ≤ cubeOscillation W (l₁ + 1) u.toFun :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hON : ENNReal.ofReal (cubeOscillation W (l₁ + 1) u.toFun) ≤ N :=
    le_add_of_nonneg_right bot_le
  have hMn (hMloc : Mloc ≠ ∞) : N ≠ ∞ := by
    intro hN
    apply hMloc
    change (if X = ∞ then ∞ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) * N = ∞
    rw [hN]
    split_ifs
    · exact ENNReal.top_mul_top
    · exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hO (hMloc : Mloc ≠ ∞) (x : Vec d) (hx : x ∈ H₀) (l : ℤ) (hl : l ≤ l₁) :
      cubeOscillation (rotCube R x l) l u.toFun ≤ Co * Mloc.toReal * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16) := by
    have hN := hMn hMloc
    by_cases hN0 : N = 0
    · have hOt := ENNReal.toReal_mono hN hON
      rw [hN0, ENNReal.toReal_zero, ENNReal.toReal_ofReal hO0] at hOt
      have hh := cubeOscillation_le_of_subset hR hR (hW x hx l hl) u.memL2
      rw [le_antisymm hOt hO0, mul_zero] at hh
      exact hh.trans (by positivity)
    have hX : X ≠ ∞ := by
      intro hx'
      apply hMloc
      change (if X = ∞ then ∞ else _) * N = ∞
      rw [ite_eq_left hx', ENNReal.top_mul hN0]
    have hM_eq : Mloc.toReal = Real.exp (CX * (X.toReal + 1)) * N.toReal := by
      change ((if X = ∞ then ∞ else _) * N).toReal = _
      rw [ite_eq_right hX, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    by_cases hlo : l ≤ l₁ - 2
    · obtain ⟨p, hp, hsub⟩ := exists_regularity_lattice_cube T (x := x) (z := z) hx hlo
      let x' : Vec d := (3 : ℝ) ^ (l - 1) • fun i ↦ (p i : ℝ)
      have hpath' := hpath γ M hM hγ h hh T hgap (l₀ := l) (n := l + 1)
        (by omega) (by omega) hlm R hR z p Z ω (hZ hp) hp hX K hK hsize' g hg u hu Cδ hCδ hN
      rw [← hM_eq] at hpath'
      have hU : rotCube R (pathCentre T (l + 1) x') (l + 1) ⊆ W :=
        Set.image_mono (pathCube_subset_cube_succ T hp (by omega))
      have hhLp := u.memL2.mono_measure (Measure.restrict_mono hU le_rfl)
      have hc := cubeOscillation_le_of_subset hR hR (Set.image_mono hsub) hhLp
      refine hc.trans ((mul_le_mul_of_nonneg_left hpath' (by positivity)).trans ?_)
      have hle : (3 : ℝ) ^ ((((l + 1 : ℤ) : ℝ) - l) * (d + 2) / 2) ≤ P := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) d]
      calc
        _ ≤ P * (Cp * Mloc.toReal * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = _ := by dsimp only [Co]; ring
    · have hc := cubeOscillation_le_of_subset hR hR (hW x hx l hl) u.memL2
      have hle : (3 : ℝ) ^ ((((l₁ + 1 : ℤ) : ℝ) - l) * (d + 2) / 2) ≤ P := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        have hwidth : (l₁ : ℝ) + 1 - l ≤ 2 := by
          exact_mod_cast (show l₁ + 1 - l ≤ 2 by omega)
        nlinarith only [mul_le_mul_of_nonneg_right hwidth
          (show (0 : ℝ) ≤ d + 2 by positivity)]
      have hO' := ENNReal.toReal_mono hN hON
      rw [ENNReal.toReal_ofReal hO0] at hO'
      have hM' : N.toReal ≤ Mloc.toReal := by
        rw [hM_eq]
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg
          (Real.one_le_exp_iff.2 (by positivity))
      have hpow : 1 ≤ (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16) :=
        Real.one_le_rpow (by norm_num) (div_nonneg (sub_nonneg.2 (by exact_mod_cast hl)) (by norm_num))
      exact hc.trans ((mul_le_mul hle (hO'.trans hM') hO0 (zero_le_one.trans hP)).trans
        ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hP) hCp)
          ENNReal.toReal_nonneg).trans (le_mul_of_one_le_right (by positivity) hpow)))
  refine ⟨?_, ?_⟩
  · intro x hx l hl
    by_cases hf : Mloc = ∞
    · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    · have hh := hO hf x hx l hl
      rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hCC : Co ≤ C := le_mul_of_one_le_left (zero_le_one.trans hCo) hCh
      refine hh.trans ?_
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC ENNReal.toReal_nonneg)
        (Real.rpow_nonneg three_pos.le _)
  · intro hf
    let w : Vec d → ℝ := fun q ↦ u.toFun (matVecMul R q)
    have hpre : cube z (l₁ + 1) = (fun q ↦ matVecMul R (q + 0)) ⁻¹' W := by
      simpa only [add_zero] using (reg_preimage_rotCube hR z (l₁ + 1)).symm
    have hw : MemScalarL2 (cube z (l₁ + 1)) w := by
      simpa only [Function.comp_def, add_zero] using
        u.memL2.comp_measurePreserving (measurePreserving_cubeMotion hR 0 hpre)
    have hOscAxis (x : Vec d) (hx : x ∈ H₀) (l : ℤ) (hl : l ≤ l₁) :
        cubeOscillation (cube x l) l w ≤ Co * Mloc.toReal * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16) := by
      rw [← (reg_rotCube_oscillation_sizeDelta hR x l σbar u.toFun g).1]
      exact hO hf x hx l hl
    obtain ⟨v₀, hcont, hae, hv, hsup⟩ := hrep z l₁ w hw
      (M := Co * Mloc.toReal) (by positivity) hOscAxis
    let S := matTranspose R
    let v : Vec d → ℝ := fun y ↦ v₀ (matVecMul S y)
    have hmaps : Set.MapsTo (matVecMul S) H H₀ := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [S, matVecMul_transpose_matVecMul hR] using hx
    have hpreH : H = (fun y ↦ matVecMul S (y + 0)) ⁻¹' H₀ := by
      ext y
      simp only [Set.mem_preimage, add_zero]
      exact ⟨fun hy ↦ hmaps hy, fun hy ↦ ⟨matVecMul S y, hy,
        matVecMul_matVecMul_transpose hR y⟩⟩
    have hAE : v =ᵐ[volume.restrict H] u.toFun := by
      have hm := measurePreserving_cubeMotion (orthogonal_transpose_mem hR) 0 hpreH
      filter_upwards [hm.quasiMeasurePreserving.ae hae] with y hy
      simpa only [add_zero, v, w, S, matVecMul_matVecMul_transpose hR] using hy
    refine ⟨v, hcont.comp (Matrix.mulVecLin S).toContinuousLinearMap.continuous.continuousOn hmaps,
      hAE, ?_, ?_⟩
    · intro x hx y hy
      have hn : vecNorm (matVecMul S x - matVecMul S y) = vecNorm (x - y) := by
        rw [show matVecMul S x - matVecMul S y = matVecMul S (x - y) from
          (Matrix.mulVec_sub S x y).symm]
        exact vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR) _
      exact (hv _ (hmaps hx) _ (hmaps hy)).trans_eq (by
        rw [hn]
        dsimp only [C]
        ring)
    · intro x hx
      have hav := volumeAverage_comp_rigid hR 0 (rotCube R z l₁) u.toFun
      simp only [add_zero] at hav
      have hav' : volumeAverage (cube z l₁) w = volumeAverage (rotCube R z l₁) u.toFun := by
        rw [← reg_preimage_rotCube hR z l₁]
        exact hav
      rw [← hav']
      change |v₀ (matVecMul S x) - volumeAverage (cube z l₁) w| ≤ _
      exact (hsup _ (hmaps hx)).trans_eq (by dsimp only [C]; ring)

end AnomalousScaling.Prelim
