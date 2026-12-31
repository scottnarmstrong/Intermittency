module

public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Localized
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.OscillationNestedTransport
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The passage to the Whitney cubes

Step 3 of the proof of AZ Lemma `l.loc.collar` (`sections/12-local-stability.tex:444-452`):
every weak solution `F` of the equation of `a_L` on the collar cube `U_{L^♯} = z' + □_{L^♯}`
satisfies `M(81Q; F) ≤ C e^{C_X 𝒳} (M(U_{L^♯}; F) + Δ) 3^{(L'-l_Q)/16}` on the Whitney cubes,
where `𝒳` is the count of the root `(V, L)` and `Δ` bounds the forcing on the cubes `B_ι`. The
cubes with `l_Q ≥ L' - 3` are treated by volume comparison and the others by the localized
regularity lemma `l.pre.regularity`(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.LocalStability.Whitney
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem collar_isSkew_zero (U : Set (Vec d)) : IsSkewW2Infty U (0 : Vec d → Mat d) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ differentiableAt_const (0 : Mat d), 0, ?_⟩
  · simp [matTranspose]
  · have h : fderiv ℝ (0 : Vec d → Mat d) = fun _ ↦ 0 := fderiv_zero
    rw [h]
    exact (LipschitzWith.const _).lipschitzOnWith

theorem exists_collar_whitney_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CXr : ℝ}
    (hCXr : 1 ≤ CXr) (hreg : Prelim.IsRegularityTriple d cstar ε₀ δcnt CXr) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ h₀ K : ℝ, 1 ≤ K ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, h₀ ≤ h → ∀ T : Finset ℤ, IsMarkedScales h T →
      ∀ CX : ℝ, CXr ≤ CX → ∀ (z' : Vec d) (L' L : ℤ), L' ≤ L →
      ∀ V : Window d, (V.rot : Mat d) = 1 → V.centre = z' → V.scale = L' →
      ∀ (ω : ℤ → ShellField d) (g : Vec d → Vec d), MemVectorL2 (cube z' (farScale d L')) g →
      ∀ F : H1Function (cube z' (farScale d L')),
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z' (farScale d L')) F g →
      ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ Δ : ℝ≥0∞,
        (∀ x : Vec d, cube x (L' + 1) ⊆ cube z' (farScale d L') →
          sizeDelta (sigmaBar M) (L' + 1) (cube x (L' + 1)) g ≤ Δ) →
      ∀ Q ∈ whitneyCubes (cube z' L') L',
        ENNReal.ofReal (cubeOscillation (cube (cubeCenter Q) (Q.scale + 4)) (Q.scale + 4) F) ≤
          ENNReal.ofReal (K * Real.exp CX) *
            rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L ω *
            (ENNReal.ofReal (cubeOscillation (cube z' (farScale d L')) (farScale d L') F) +
              ENNReal.ofReal Cδ * Δ) *
            ENNReal.ofReal ((3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16)) := by
  obtain ⟨γ₀, hγ₀, t₀, h₀, C, ht₀, hh₀, hC, H⟩ := hreg
  set A : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (farOffset d : ℝ)) with hA
  have hoff : (0 : ℝ) ≤ (farOffset d : ℝ) := by
    have h : (0 : ℤ) ≤ farOffset d := by
      have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (one_le_two.trans hd))
      have : (0 : ℤ) ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ :=
        Int.ceil_nonneg (Real.logb_nonneg (by norm_num) hs)
      unfold farOffset
      omega
    exact_mod_cast h
  have hexp : (0 : ℝ) ≤ 1 + (d : ℝ) / 2 := by positivity
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) (mul_nonneg hexp hoff)
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  refine ⟨γ₀, hγ₀, h₀, C * A, one_le_mul_of_one_le_of_one_le hC hA1, ?_⟩
  intro γ M hM hγ h hh T hT CX hCX z' L' L hL V hrot hcentre hscale ω g hg F heq Cδ hCδ Δ hΔ Q hQ
  obtain ⟨MU, hMU⟩ : ∃ r, r = cubeOscillation (cube z' (farScale d L')) (farScale d L') F :=
    ⟨_, rfl⟩
  rw [← hMU]
  set Xc := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L ω with hXc
  have hFL : MemLp F.toFun 2 (volume.restrict (cube z' (farScale d L'))) := F.memL2
  have hMU0 : 0 ≤ MU := hMU ▸ mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  have hCX0 : 0 ≤ CX := (zero_le_one.trans hCXr).trans hCX
  have hXc1 : 1 ≤ Xc := by
    rw [hXc, rootCountExp, Algebra.countExponential]
    split
    · exact le_top
    · exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hCX0 ENNReal.toReal_nonneg))
  have hecx : 1 ≤ Real.exp CX := Real.one_le_exp hCX0
  have hs := whitney_scale_le hQ
  have h3 : 1 ≤ (3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (by exact_mod_cast (show 0 ≤ L' - Q.scale by omega))
      (by norm_num))
  -- volume comparison with the collar cube, for a gap at most `a₁`
  have hvol : ∀ (x : Vec d) (l : ℤ), cube x l ⊆ cube z' (farScale d L') →
      farScale d L' - l ≤ farOffset d →
      cubeOscillation (cube x l) l F ≤ A * MU := fun x l hsub hgap ↦ by
    have h0 := hMU0
    rw [hMU] at h0 ⊢
    refine (collar_cubeOscillation_le hsub hFL).trans
      (mul_le_mul_of_nonneg_right ?_ h0)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hexp)
    exact_mod_cast hgap
  rcases le_or_gt (L' - 3) Q.scale with hbig | hsmall
  · have h1 := hvol _ _ (collar_whitney_subset_far hd hQ) (by unfold farScale; omega)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hA0]
    have hAK : ENNReal.ofReal A ≤ ENNReal.ofReal (C * A * Real.exp CX) :=
      ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left hA0 hC).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) hA0) hecx))
    have hsum : ENNReal.ofReal MU ≤ ENNReal.ofReal MU + ENNReal.ofReal Cδ * Δ := le_self_add
    refine (mul_le_mul' (hAK.trans (le_mul_of_one_le_right' hXc1)) hsum).trans ?_
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 h3)
  · obtain ⟨zi, hzi, hB, hZ⟩ := collar_exists_centre hd hQ
    have hW : rotCube (V.rot : Mat d) zi (L' + 1) = cube zi (L' + 1) := by
      rw [hrot, compare_rotCube_one]
    have hopen : IsOpen (rotCube (V.rot : Mat d) zi (L' + 1)) := by
      rw [hW]
      exact (compare_cube_domain zi (L' + 1)).1.isOpen
    have hsub : rotCube (V.rot : Mat d) zi (L' + 1) ⊆ cube z' (farScale d L') := hW.le.trans hB
    have hgap : ∀ s ∈ T, ∀ t ∈ T, s < t → (h : ℝ) ≤ (t : ℝ) - s := fun s hsT t htT hst ↦ by
      have h1 := hT s hsT t htT hst.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hst)] at h1
      exact_mod_cast h1
    have heqB : IsDivFormWeakSolutionOn
        (fun y ↦ coeffField M.nu L ω y + (0 : Vec d → Mat d) y)
        (rotCube (V.rot : Mat d) zi (L' + 1)) (F.restrict hopen hsub) g := by
      have e : (fun y ↦ coeffField M.nu L ω y + (0 : Vec d → Mat d) y) =
          (coeffField M.nu L ω : Vec d → Mat d) := funext fun y ↦ add_zero _
      rw [e]
      exact Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        hopen hsub heq
    have hgB : MemVectorL2 (rotCube (V.rot : Mat d) zi (L' + 1)) g :=
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.memVectorL2_mono hsub hg
    have hreg := (H γ M hM hγ (h : ℝ) hh T hgap (l₁ := L') (m := L) hL (V.rot : Mat d)
      V.rot.2 zi (matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (rhoC d))
      (hZ V hrot hcentre hscale) ω 0 (collar_isSkew_zero _) (Or.inl rfl) g hgB
      (F.restrict hopen hsub) heqB Cδ hCδ).1 (cubeCenter Q) hzi (Q.scale + 4) (by omega)
    have hthr : Prelim.regularityThreshold T L' (h : ℝ) ε₀ = countThreshold ε₀ h T L' := by
      funext j
      unfold Prelim.regularityThreshold countThreshold
      congr 2
      refine Finset.sum_congr (Finset.filter_congr fun t _ ↦ by norm_cast) fun t _ ↦ ?_
      congr 1
      push_cast
      ring
    have hX : badScaleCount M.nu (fun k ↦ (Annealed.sigmaBar M k : ℝ)) T (V.rot : Mat d) ω L' L
        (matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (rhoC d)) δcnt
        (Prelim.regularityThreshold T L' (h : ℝ) ε₀) =
        windowCount M.nu (sigmaBar M) δcnt ε₀ h T V L ω := by
      rw [hthr, windowCount, hscale]
      rfl
    rw [hX] at hreg
    have hcube : rotCube (V.rot : Mat d) (cubeCenter Q) (Q.scale + 4) =
        cube (cubeCenter Q) (Q.scale + 4) := by
      rw [hrot, compare_rotCube_one]
    have hFfun : (F.restrict hopen hsub).toFun = F.toFun := rfl
    rw [hcube, hFfun, hW] at hreg
    refine hreg.trans ?_
    -- the count factor
    set X := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V L ω with hXdef
    have hfac : (if X = ∞ then ∞ else ENNReal.ofReal (Real.exp (CXr * (X.toReal + 1)))) ≤
        ENNReal.ofReal (Real.exp CX) * Xc := by
      rw [hXc, rootCountExp, Algebra.countExponential, ← hXdef]
      split
      · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
      · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        refine (mul_le_mul_of_nonneg_right hCX (add_nonneg ENNReal.toReal_nonneg
          zero_le_one)).trans_eq ?_
        ring
    have hN : normalizedSize (fun k ↦ (Annealed.sigmaBar M k : ℝ)) Cδ (L' + 1)
        (cube zi (L' + 1)) F.toFun g ≤
        ENNReal.ofReal A * (ENNReal.ofReal MU + ENNReal.ofReal Cδ * Δ) := by
      rw [normalizedSize, mul_add]
      refine add_le_add ?_ ?_
      · rw [← ENNReal.ofReal_mul hA0]
        exact ENNReal.ofReal_le_ofReal (hvol _ _ hB (by unfold farScale; omega))
      · refine le_trans (mul_le_mul' le_rfl (hΔ zi hB)) ?_
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hA1)
    have he : (((L' : ℤ) : ℝ) - ((Q.scale + 4 : ℤ) : ℝ)) / 16 ≤
        ((L' - Q.scale : ℤ) : ℝ) / 16 := by
      push_cast
      linarith only
    have hpow : ENNReal.ofReal (C * (3 : ℝ) ^ ((((L' : ℤ) : ℝ) - ((Q.scale + 4 : ℤ) : ℝ)) / 16)) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16)) := by
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hC)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (zero_le_one.trans hC))
    refine (mul_le_mul' hpow (mul_le_mul' hfac hN)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC) hA0),
      ENNReal.ofReal_mul (zero_le_one.trans hC)]
    ring

end AnomalousScaling.LocalStability
