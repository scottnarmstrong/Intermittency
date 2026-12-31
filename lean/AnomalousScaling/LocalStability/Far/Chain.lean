module

public import AnomalousScaling.LocalStability.Exact.Adjoint
public import AnomalousScaling.LocalStability.Modified34.Sum
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.LocalStability.Chain.Chain
import AnomalousScaling.LocalStability.Far.Adjoints
import AnomalousScaling.LocalStability.Far.ChainForcing
import AnomalousScaling.LocalStability.Far.Decay
import AnomalousScaling.LocalStability.Far.Energy
import AnomalousScaling.LocalStability.Far.Equations
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Root.Defs.Sigma
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau

/-!
# Decay on the good event

The far-adjoint difference follows the chain down to the Whitney neighbourhood.
The deterministic good-event bound is AZ `e.loc.farbound`
(`sections/12-local-stability.tex:364–388`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_cubeOscillation_nonneg (V : Set (Vec d)) (k : ℤ) (f : Vec d → ℝ) :
    0 ≤ cubeOscillation V k f := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)

private theorem far_cubeOscillation_congr {V : Set (Vec d)} (l : ℤ)
    {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict V] g) :
    cubeOscillation V l f = cubeOscillation V l g := by
  have ha : volumeAverage V f = volumeAverage V g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On
  rw [ha]
  have hij : (∫ x in V, (f x - volumeAverage V g) ^ 2) =
      ∫ x in V, (g x - volumeAverage V g) ^ 2 :=
    integral_congr_ae (h.mono fun x hx ↦ congrArg (fun w : ℝ ↦ (w - volumeAverage V g) ^ 2) hx)
  exact congrArg (fun r : ℝ ↦ (3 : ℝ) ^ (-l) * Real.sqrt ((volume V).toReal⁻¹ * r)) hij

private theorem far_good_member {I : Finset ℤ} {e ep : ℤ → ℝ}
    (h₁ : ∀ i, 0 ≤ e i) (h₂ : ∀ i, 0 ≤ ep i)
    {c : ℝ} (hc : ∑ i ∈ I, (e i + ep i) ≤ c) {l : ℤ} (hl : l ∈ I) :
    e l ≤ c ∧ ep l ≤ c := by
  have h := (Finset.single_le_sum (f := fun i ↦ e i + ep i)
    (fun i _ ↦ add_nonneg (h₁ i) (h₂ i)) hl).trans hc
  exact ⟨(le_add_of_nonneg_right (h₂ l)).trans h, (le_add_of_nonneg_left (h₁ l)).trans h⟩

private theorem far_good_error_sum {I : Finset ℤ} {e ep : ℤ → ℝ}
    (h₂ : ∀ i, 0 ≤ ep i) {c : ℝ} (hc : ∑ i ∈ I, (e i + ep i) ≤ c) :
    ∑ i ∈ I, e i ≤ c :=
  (Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (h₂ i)).trans hc

/-- On the small-error event, the far-adjoint energy obeys the bound
`e.loc.farbound`. The two adjoints are the zero-trace solutions of the
modified equations with right-hand side `readoutDensity`. -/
theorem exists_loc_far_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ ca C γ₀ : ℝ, 0 < ca ∧ 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {L' L m : ℤ} {z z' x₀ : Vec d},
      farOffset d + 3 ≤ L - L' → L ≤ m →
      z' ∈ cube z (L - 2) → cube z L ⊆ cube x₀ m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      (∑ l ∈ Finset.Icc (farScale d L') (L - 1),
          (locModifiedError M z' L' L L l ω + locModifiedError M z' L' L m l ω)) ≤ ca →
      ∀ ζ : Vec d, Book.Ch02.vecNorm ζ = 1 →
      ∀ (φ : ZeroTraceSobolev (cube z L)) (φp : ZeroTraceSobolev (cube x₀ m)),
      let W' := cube z' L'
      let a := patchCoeff M.nu (sigmaBar M) W' L' L ω
      let ap := patchCoeffFine M.nu (sigmaBar M) W' L' L m ω
      (IsWeakSolution (cube z L) (fun x ↦ matTranspose (a x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict (cube z L)).toLp _) φ) →
      (IsWeakSolution (cube x₀ m) (fun x ↦ matTranspose (ap x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict (cube x₀ m)).toLp _) φp) →
      let Dψ := fun x ↦
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x
      let F := shellSum γ (fun k ↦ (Root.shellSize γ k (cube z L) (ω k)).toReal) L m
      let t : ℝ := (L : ℝ) - L'
      farEnergySq (sigmaBar M) W' L' Dψ ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (t / 8) * ((3 : ℝ) ^ (-(d : ℝ) * t / 2) +
          Real.sqrt γ * (1 + t) * (3 : ℝ) ^ (-(1 - γ) * t) * F)) := by
  obtain ⟨ca, Cc, nc, hca, hca₁, hCc, hchain⟩ := exists_loc_chain d hd
  obtain ⟨Co, hCo, hosc⟩ := exists_loc_far_adjoints_oscillation_le d
  obtain ⟨Cf, γf, hCf, hγf, hforcing⟩ := exists_loc_far_chain_forcing_le d hc
  obtain ⟨Ce, γe, hCe, hγe, henergy⟩ := exists_loc_farEnergySq_le_energy d hc
  obtain ⟨_, γs, _, hγs, hroot⟩ := Root.sigmaBar_root_bounds d hc
  let K := (1 + Real.sqrt Ce) * (Cc * 2 ^ nc) * (Cc + 1) * (1 + Cf) * Co
  let C := K * (2 * (3 : ℝ) ^ ((d : ℝ) * ((farOffset d : ℝ) + 1) / 2))
  refine ⟨ca, C, min (min γf γe) (min γs (1 / 8)), hca, by
    dsimp [C, K]; positivity, lt_min (lt_min hγf hγe) (lt_min hγs (by norm_num)), ?_⟩
  intro γ M hM hγ L' L m z z' x₀ hspan hLm hz hWU ω hω hgood ζ hζ φ φp
    W' a ap hφ hφp Dψ F t
  have hγf' := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγe' := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγs' := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγsmall := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ₀ : 0 ≤ γ := hM.1 ▸ M.shellPrefix.gamma_pos.le
  let σ := sigmaBar M
  have hσ (k : ℤ) : 0 < σ k := (Annealed.sigmaBar M k).2
  have hsig (j k : ℤ) (hjk : j ≤ k) := hroot M hM.2.1 (hM.1 ▸ hγs') j k hjk
  have hmono (j k : ℤ) (hjk : j ≤ k) : σ j ≤ 2 * σ k := (hsig j k hjk).2.1
  have hratio (k : ℤ) : σ k / σ (k + 1) ∈ Set.Icc (1 / 3 : ℝ) 3 := by
    have hh := (hsig k (k + 1) (by omega)).2.2.1
    have he : (3 : ℝ) ^ (M.gamma * (↑(k + 1) - (k : ℝ))) ≤ 3 / 2 := by
      rw [hM.1, Int.cast_add, Int.cast_one, show (k : ℝ) + 1 - k = 1 by ring, mul_one]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (hγsmall.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))).trans ?_
      refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg zero_le_three _) (by norm_num)
        four_ne_zero).1 ?_
      rw [← Real.rpow_mul_natCast zero_le_three]
      norm_num
    have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hσ k).le)
    have h₂ := hmono k (k + 1) (by omega)
    change 2 * σ (k + 1) ≤ _ * σ k at hh
    refine ⟨(le_div_iff₀ (hσ (k + 1))).2 ?_, (div_le_iff₀ (hσ (k + 1))).2 ?_⟩
    · nlinarith only [hh, h₁]
    · linarith only [h₂, hσ (k + 1)]
  have hoff : 0 ≤ farOffset d := by
    have hh : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := Int.ceil_nonneg
      (Real.logb_nonneg (by norm_num) (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := d))))
    unfold farOffset
    omega
  let q := farScale d L'
  let j := L - 1
  let S := Finset.Icc q j
  have hqL : L' ≤ q := by dsimp [q, farScale]; omega
  have hqj : q < j := by dsimp [q, j, farScale]; omega
  have hL : L' ≤ L := by dsimp [j] at hqj; omega
  let W := cube z L
  let U := cube x₀ m
  let V := fun k ↦ cube z' k
  have hopen (k : ℤ) : IsOpen (V k) := (isOpenBoundedConvexDomain_cube z' k).isOpen
  have hVW : V j ⊆ W := loc_far_top_subset_child hz
  have hVU : V j ⊆ U := hVW.trans hWU
  have hW' : W' ⊆ W := (compare_cube_mono z' (hqL.trans hqj.le)).trans hVW
  have ha₀ : ∃ c > 0, ∀ k, c ≤ σ k :=
    ⟨M.nu, M.nu_pos, fun k ↦ (Provider.Base.annealedPlateau M k).1⟩
  have ha₁ : ∃ B, ∀ l ≤ L' + 1, σ l ≤ B := ⟨2 * σ (L' + 1), fun k hk ↦ hmono k _ hk⟩
  have hWa := isOpenBoundedConvexDomain_cube z L
  have hUa := isOpenBoundedConvexDomain_cube x₀ m
  have ha : IsUniformlyElliptic W a :=
    isUniformlyElliptic_patchCoeff M.nu_pos ha₀ ha₁ (cube_isDomain z L).2.1
  let b := fun x ↦ matTranspose (a x)
  have hb : IsUniformlyElliptic (V j) b :=
    isUniformlyElliptic_matTranspose (compare_isUniformlyElliptic_mono ha hVW)
  obtain ⟨u, hu, hgu⟩ := pairings_exists_h1_restrict hWa (hopen j) hVW φ
  obtain ⟨up, hup, hgup⟩ := pairings_exists_h1_restrict hUa (hopen j) hVU φp
  let us (k : ℤ) (hk : k ≤ j) := u.restrict (hopen k) (compare_cube_mono z' hk)
  let ups (k : ℤ) (hk : k ≤ j) := up.restrict (hopen k) (compare_cube_mono z' hk)
  let P : Vec d → ℝ := ZeroTraceSobolev.toL2 φp
  have hP : Measurable P := (Lp.stronglyMeasurable _).measurable
  let H := fun k ↦ matTranspose (volumeAverageMat (V k) (shellBand ω k L))
  have hH (k : ℤ) : matTranspose (H k) = -H k := by
    have hh := modified_centre_skew ω k L (V k)
    dsimp [H]
    rw [show matTranspose (matTranspose (volumeAverageMat (V k) (shellBand ω k L))) = _ from
      Matrix.transpose_transpose _, hh, neg_neg]
  let e := fun k ↦ locModifiedError M z' L' L L k ω
  let ep := fun k ↦ locModifiedError M z' L' L m k ω
  have he₀ (k : ℤ) : 0 ≤ e k := homogErrorS_nonneg (by norm_num) ..
  have hep₀ (k : ℤ) : 0 ≤ ep k := homogErrorS_nonneg (by norm_num) ..
  have hsmall (k : ℤ) (hk : k ∈ S) : e k ≤ 1 ∧ ep k ≤ 1 := by
    obtain ⟨h, hp⟩ := far_good_member he₀ hep₀ hgood hk
    exact ⟨h.trans hca₁, hp.trans hca₁⟩
  let g := fun k x ↦ (volumeAverage (V k) P - P x) • bandForcing ω m L x
  let D := fun k ↦ (σ k)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * k) * (fracSeminorm (1 / 8) (V k) (g k)).toReal)
  let N := fun k ↦ Real.sqrt (σ k * (volume (V k)).toReal)
  let N' := Real.sqrt (σ L' * (volume W').toReal)
  let Z := (3 : ℝ) ^ (t / 8)
  let r := fun k : ℤ ↦ (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - k))
  let J := Real.sqrt γ * F
  have hF : 0 ≤ F := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN (k : ℤ) : 0 < N k := by
    apply Real.sqrt_pos.2
    exact mul_pos (hσ _) (by dsimp [V]; rw [(compare_cube_domain z' k).2.2.2]; positivity)
  have hN' : 0 < N' := by
    apply Real.sqrt_pos.2
    exact mul_pos (hσ _) (by dsimp [W']; rw [(compare_cube_domain z' L').2.2.2]; positivity)
  have hRP (k : ℤ) (hk : k ≤ j) : (ups k hk).toFun =ᵐ[volume.restrict (V k)] P :=
    ae_restrict_of_ae_restrict_of_subset (compare_cube_mono z' hk) hup
  have hGU (k : ℤ) (hk : k ≤ j) :
      (us k hk).grad =ᵐ[volume.restrict (V k)] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) :=
    ae_restrict_of_ae_restrict_of_subset (compare_cube_mono z' hk) hgu
  have hGUp (k : ℤ) (hk : k ≤ j) :
      (ups k hk).grad =ᵐ[volume.restrict (V k)] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) :=
    ae_restrict_of_ae_restrict_of_subset (compare_cube_mono z' hk) hgup
  have hadj (k : ℤ) (hkl : q ≤ k) (hkj : k ≤ j) :
      ENNReal.ofReal (cubeOscillation (V k) k (us k hkj).toFun +
        cubeOscillation (V k) k (ups k hkj).toFun) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * k)) *
            fracSeminorm (1 / 8) (V k) (fun x ↦ Pi.single (0 : Fin d) ((ups k hkj).toFun x)) ≤
        ENNReal.ofReal (Co * Z * (N k)⁻¹ * N'⁻¹) := by
    obtain ⟨hε, hεp⟩ := hsmall k (Finset.mem_Icc.2 ⟨hkl, hkj⟩)
    have hkL := hqL.trans hkl
    have hh := hosc M hkL hL hW' hWU ((compare_cube_mono z' hkj).trans hVW)
      ha₀ ha₁ (hmono L' k hkL) ω hω hε hεp ζ hζ φ φp hφ hφp
      (us k hkj) (ups k hkj) (hGU k hkj) (hGUp k hkj)
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk : (k : ℝ) ≤ L := by exact_mod_cast (hkj.trans (by dsimp [j]; omega : j ≤ L))
    have ht : (3 : ℝ) ^ (((k : ℝ) - L') / 8) ≤ Z :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [Z, t]; linarith only [hk])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hCo.le) (inv_nonneg.2 (hN k).le)) (inv_nonneg.2 hN'.le)
  have hPbound (k : ℤ) (hk : k ∈ S) :
      MemVectorL2 (V k) (g k) ∧ fracSeminorm (1 / 8) (V k) (g k) ≠ ∞ ∧
        D k ≤ Cf * Co * Z * J * r k * (N k)⁻¹ * N'⁻¹ := by
    obtain ⟨hkl, hkj⟩ := Finset.mem_Icc.1 hk
    have hh := hadj k hkl hkj
    have hPm : cubeOscillation (V k) k (ups k hkj).toFun = cubeOscillation (V k) k P :=
      far_cubeOscillation_congr k (hRP k hkj)
    have hPa : fracSeminorm (1 / 8) (V k) (fun x ↦ Pi.single (0 : Fin d) ((ups k hkj).toFun x)) =
        fracSeminorm (1 / 8) (V k) (fun x ↦ Pi.single (0 : Fin d) (P x)) :=
      FirstOrder.foShell_fracSeminorm_congr _ ((hRP k hkj).mono fun x hx ↦ congrArg _ hx)
    rw [hPm, hPa, ENNReal.ofReal_add (far_cubeOscillation_nonneg ..)
      (far_cubeOscillation_nonneg ..), add_assoc] at hh
    have hh' : ENNReal.ofReal (cubeOscillation (V k) k P) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * k)) *
          fracSeminorm (1 / 8) (V k) (fun x ↦ Pi.single (0 : Fin d) (P x)) ≤
        ENNReal.ofReal (Co * Z * (N k)⁻¹ * N'⁻¹) :=
      (le_add_of_nonneg_left (show 0 ≤ ENNReal.ofReal (cubeOscillation (V k) k (us k hkj).toFun)
        from zero_le)).trans hh
    have hVw := (compare_cube_mono z' hkj).trans hVW
    have hmem : MemLp P 2 (volume.restrict (V k)) :=
      (Lp.memLp (ZeroTraceSobolev.toL2 φp)).mono_measure (Measure.restrict_mono (hVw.trans hWU) le_rfl)
    obtain ⟨hm, hf, hb'⟩ := hforcing γ M hM hγf' z' k L m (by dsimp [j] at hkj; omega)
      hLm ω hω W (cube_isDomain z L).2.1 hWa.convex hVw P (Co * Z * (N k)⁻¹ * N'⁻¹)
        (by positivity) hP hmem hh'
    refine ⟨hm, hf, hb'.trans_eq ?_⟩
    dsimp [J, r]
    ring
  have hφeq := (readoutAdjoint_iff_isWeakSolution hWa hW' _ ζ φ).2 hφ
  have hφpeq := (readoutAdjoint_iff_isWeakSolution hUa (hW'.trans hWU) _ ζ φp).2 hφp
  have hsol (k : ℤ) (hkl : q ≤ k) (hkj : k ≤ j) :
      IsDivFormWeakSolutionOn b (V k)
        ((up - u).restrict (hopen k) (compare_cube_mono z' hkj)) (g k) := by
    have hh := loc_far_difference_eq M.nu_pos ha₀ ha₁ hWU ω ζ φ φp hφeq hφpeq
      (isOpenBoundedConvexDomain_cube z' k) ((compare_cube_mono z' hkj).trans hVW)
      (us k hkj) (ups k hkj) (hGU k hkj) (hGUp k hkj) (volumeAverage (V k) P)
    intro v
    refine (hh v).trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact (hRP k hkj).mono fun x hx ↦ by
      change vecDot ((volumeAverage (V k) P - (ups k hkj).toFun x) • bandForcing ω m L x) _ = _
      rw [hx]
  have heq (k : ℤ) : e k = homogErrorS (1 / 32) 1 z' k (fun x ↦ b x - H k) (σ k) := by
    have ht : (fun x ↦ b x - H k) =
        fun x ↦ matTranspose (a x - volumeAverageMat (V k) (shellBand ω k L)) := by
      funext x
      exact (Matrix.transpose_sub _ _).symm
    rw [ht]
    have hb' : IsUniformlyElliptic (rotCube 1 z' k)
        (fun x ↦ a x - volumeAverageMat (V k) (shellBand ω k L)) := by
      rw [compare_rotCube_one]
      exact modified_isUniformlyElliptic M hmono W' (V k) L' k L ω (cube_isDomain z' k).2.1
    rw [far_homogErrorS_transpose (one_mem _) hb' (by norm_num) (hσ k)]
    simp only [e, locModifiedError, patchCoeffFine_self, a]
    rfl
  obtain ⟨hlocal, hglobal⟩ := hchain z' q j hqj b hb (up - u) σ H g
    (fun k _ ↦ hσ k) (fun k _ ↦ hratio k) (fun k _ ↦ hH k)
    (fun k hk ↦ (hPbound k hk).1) (fun k hk ↦ (hPbound k hk).2.1) hsol e D heq (fun _ ↦ rfl)
  have hglobal' := hglobal (far_good_error_sum hep₀ hgood)
  -- Read the energy estimate at the bottom of the chain.
  have hqS : q ∈ S := Finset.mem_Icc.2 ⟨le_rfl, hqj.le⟩
  have hD₀ (k : ℤ) : 0 ≤ D k := mul_nonneg (inv_nonneg.2 (hσ k).le)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hZ₀ : 0 ≤ Z := Real.rpow_nonneg zero_le_three _
  have hr₀ (k : ℤ) : 0 ≤ r k := Real.rpow_nonneg zero_le_three _
  have hDsum : D q ≤ ∑ k ∈ S, D k := Finset.single_le_sum (fun k _ ↦ hD₀ k) hqS
  have hqerr : (1 + e q) ^ nc ≤ 2 ^ nc :=
    pow_le_pow_left₀ (by linarith only [he₀ q]) (by linarith only [(hsmall q hqS).1]) _
  have hEt := (hlocal q hqS).2
  have hlocM : cubeOscillation (V j) j (up - u).toFun ≤ Co * Z * (N j)⁻¹ * N'⁻¹ := by
    have hl := hadj j hqj.le le_rfl
    have h₀ : ENNReal.ofReal (cubeOscillation (V j) j (us j le_rfl).toFun +
        cubeOscillation (V j) j (ups j le_rfl).toFun) ≤ ENNReal.ofReal (Co * Z * (N j)⁻¹ * N'⁻¹) :=
      (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ _ from zero_le)).trans hl
    have hR : 0 ≤ Co * Z * (N j)⁻¹ * N'⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hCo.le hZ₀) (inv_nonneg.2 (hN j).le))
        (inv_nonneg.2 hN'.le)
    have h₂ := (ENNReal.ofReal_le_ofReal_iff hR).1 h₀
    change cubeOscillation (V j) j u.toFun + cubeOscillation (V j) j up.toFun ≤ _ at h₂
    have h₁ := FirstOrder.osa_cubeOscillation_sub_le z' j up.memL2 u.memL2
    rw [add_comm] at h₂
    rw [H1Function.sub_toFun]
    exact h₁.trans h₂
  have hpatch := (loc_far_patch_subset_bottom z' L').1
  have hDΨ : MemVectorL2 (V (q - 2)) Dψ := by
    have hsub : V (q - 2) ⊆ V j := compare_cube_mono z' (by omega)
    exact ((Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp))).mono_measure
      (Measure.restrict_mono (hsub.trans hVU) le_rfl)).sub
        ((Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))).mono_measure
          (Measure.restrict_mono (hsub.trans hVW) le_rfl))
  have haV : IsUniformlyElliptic (V (q - 2)) a := compare_isUniformlyElliptic_mono ha
    ((compare_cube_mono z' (by omega : q - 2 ≤ j)).trans hVW)
  have hInt : IntegrableOn (fun x ↦ vecDot (Dψ x) (matVecMul (a x) (Dψ x))) (V (q - 2)) :=
    (integrable_vecDot_matVecMul haV.1 hDΨ hDΨ).congr (ae_of_all _ fun _ ↦ vecDot_comm _ _)
  have hfar := henergy γ M hM hγe' z' L' L ω hω (V (q - 2)) hpatch Dψ hInt
  let Q := fun x ↦ vecDot (Dψ x) (matVecMul (a x) (Dψ x))
  have hqEnergy : (volumeAverage (V (q - 2)) fun x ↦
      vecDot ((up - u).grad x) (matVecMul (b x) ((up - u).grad x))) =
      volumeAverage (V (q - 2)) Q := by
    rw [volumeAverage, volumeAverage]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hGU (q - 2) (by omega), hGUp (q - 2) (by omega)] with x hx hx'
    rw [H1Function.sub_grad]
    change vecDot (up.grad x - u.grad x) (matVecMul (matTranspose (a x)) (up.grad x - u.grad x)) = _
    change u.grad x = _ at hx
    change up.grad x = _ at hx'
    rw [hx, hx', vecDot_matVecMul_transpose, vecDot_comm]
  -- Apply the chain estimate and cancel the volume/sigma normalizations.
  have hqVol : (volume (V (q - 2))).toReal ≤ (volume (V q)).toReal :=
    ENNReal.toReal_mono (compare_cube_domain z' q).2.2.1
      (measure_mono (compare_cube_mono z' (by omega : q - 2 ≤ q)))
  have hqVolPos : 0 < (volume (V (q - 2))).toReal := by
    dsimp [V]
    rw [(compare_cube_domain z' (q - 2)).2.2.2]
    positivity
  have hqInt₀ : 0 ≤ ∫ x in V (q - 2), Q x := by
    obtain ⟨_, c, hc, hco⟩ := haV
    exact integral_nonneg_of_ae (hco.mono fun x hx ↦
      (mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx (Dψ x)))
  have hqAve : Real.sqrt (∫ x in V (q - 2), Q x) =
      Real.sqrt (volume (V (q - 2))).toReal * Real.sqrt (volumeAverage (V (q - 2)) Q) := by
    rw [← Real.sqrt_mul hqVolPos.le, volumeAverage, ← mul_assoc, mul_inv_cancel₀ hqVolPos.ne', one_mul]
  have hqE : Real.sqrt (volumeAverage (V (q - 2)) Q) ≤
      Cc * 2 ^ nc * Real.sqrt (σ q) * ((Cc + 1) *
        (cubeOscillation (V j) j (up - u).toFun + ∑ k ∈ S, D k)) := by
    rw [← hqEnergy]
    refine hEt.trans ?_
    have h0 : 0 ≤ cubeOscillation (V q) q (up - u).toFun + D q :=
      add_nonneg (mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)) (hD₀ q)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqerr hCc.le) (Real.sqrt_nonneg (σ q))) h0
    have h2 := add_le_add hglobal' hDsum
    have h3 : 0 ≤ cubeOscillation (V j) j (up - u).toFun :=
      mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith only [h3])) (by positivity))
  let BB := (N j)⁻¹ + J * ∑ k ∈ S, r k * (N k)⁻¹
  have hJsum : 0 ≤ J * ∑ k ∈ S, r k * (N k)⁻¹ :=
    mul_nonneg hJ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hr₀ k) (inv_nonneg.2 (hN k).le))
  have hBB : 0 ≤ BB := add_nonneg (inv_nonneg.2 (hN j).le) hJsum
  have htot : cubeOscillation (V j) j (up - u).toFun + ∑ k ∈ S, D k ≤
      (1 + Cf) * Co * Z * N'⁻¹ * BB := by
    have hh := Finset.sum_le_sum fun k hk ↦ (hPbound k hk).2.2
    have hterm (k : ℤ) : Cf * Co * Z * J * r k * (N k)⁻¹ * N'⁻¹ =
        (Cf * Co * Z * N'⁻¹ * J) * (r k * (N k)⁻¹) := by ring
    simp_rw [hterm, ← Finset.mul_sum] at hh
    have h₁ := mul_nonneg hCf (inv_nonneg.2 (hN j).le)
    have h₃ : 0 ≤ Co * Z * N'⁻¹ := mul_nonneg (mul_nonneg hCo.le hZ₀) (inv_nonneg.2 hN'.le)
    dsimp [BB]
    nlinarith only [hlocM, hh, mul_nonneg h₁ h₃, mul_nonneg hJsum h₃]
  have hsqrtE : (farEnergySq σ W' L' Dψ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt Ce * N' * Real.sqrt (∫ x in V (q - 2), Q x)) := by
    have hh := ENNReal.rpow_le_rpow hfar (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hh.trans_eq ?_
    change (ENNReal.ofReal (Ce * (σ L' * (volume W').toReal) *
      ∫ x in V (q - 2), Q x)) ^ (1 / 2 : ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hCe (mul_nonneg (hσ _).le ENNReal.toReal_nonneg)) hqInt₀) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (mul_nonneg hCe (mul_nonneg (hσ _).le ENNReal.toReal_nonneg)),
      Real.sqrt_mul hCe]
  have hchainR := loc_far_normalized_chain_le d hd z' σ hσ hspan hγ₀ hF (hmono q)
  refine hsqrtE.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hqAve]
  calc
    _ ≤ Real.sqrt Ce * N' * (Real.sqrt (volume (V q)).toReal *
        (Cc * 2 ^ nc * Real.sqrt (σ q) * ((Cc + 1) *
          ((1 + Cf) * Co * Z * N'⁻¹ * BB)))) := by
      have hh := hqE.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ Cc + 1))
        (by positivity : 0 ≤ Cc * 2 ^ nc * Real.sqrt (σ q)))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hqVol) hh (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hN'.le)
    _ ≤ K * Z * (N q * BB) := by
      have hh : N q = Real.sqrt (σ q) * Real.sqrt (volume (V q)).toReal :=
        Real.sqrt_mul (hσ q).le _
      rw [hh]
      have hcancel := mul_inv_cancel₀ hN'.ne'
      have hn : 0 ≤ (Cc * 2 ^ nc) * (Cc + 1) * (1 + Cf) * Co *
          Z * (Real.sqrt (σ q) * Real.sqrt (volume (V q)).toReal) * BB :=
        mul_nonneg (by positivity) hBB
      dsimp [K]
      nlinarith only [hn, mul_nonneg (Real.sqrt_nonneg Ce) hn,
        congrArg (fun r : ℝ ↦ r * (Real.sqrt Ce *
          ((Cc * 2 ^ nc) * (Cc + 1) * (1 + Cf) * Co *
          Z * (Real.sqrt (σ q) * Real.sqrt (volume (V q)).toReal) * BB))) hcancel]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hchainR (show 0 ≤ K * Z by dsimp [K]; positivity)
      convert hh using 1
      dsimp [C, Z]
      ring

end AnomalousScaling.LocalStability
