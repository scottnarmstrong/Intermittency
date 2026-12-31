module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.LocalStability.Exact.Readout
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import Algsuperdiff.Section3.Cutoff.Limit
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.LocalStability.Exact.Comparison
import AnomalousScaling.LocalStability.Pair.Pairing
import AnomalousScaling.LocalStability.Pairings.Adjoint
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Pairings.Geometry
import AnomalousScaling.LocalStability.Pairings.Localize
import AnomalousScaling.LocalStability.Pairings.Sum
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# The two pairings of the modified-slope comparison

AZ `sections/12-local-stability.tex:259-297`, Lemma `l.loc.pairings`, display `(e.loc.pairings)`.
The paper's `ψ` is `φ⁺ - φ`, its `u`, `w` are `twoU`, `twoW`, its `g` is `twoG`, and `jh = L - L'`.
Step 1 is `exists_pairings_cube_adjoint`, Step 2 `exists_pairings_adjoint_sum_le` and
`pairings_sum_le`, Step 3 the localization `exists_pairings_partition`, after `(e.loc.exact)`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem pairings_cubeOscillation_congr {V : Set (Vec d)} {l : ℤ} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict V] g) : cubeOscillation V l f = cubeOscillation V l g := by
  have havg : volumeAverage V f = volumeAverage V g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
  congr 2
  refine congrArg _ (integral_congr_ae (h.mono fun x hx ↦ ?_))
  have havg' := havg
  unfold volumeAverage at havg'
  simp only [hx, havg']

/-- The pairing lemma `l.loc.pair` for the field `χ_Q h`, read for representatives: if `|h| ≤ R`
and `[h]_{1/2} ≤ R 3^{-l_Q/2}` on `3Q`, `h = H` a.e., and `F` solves the equation on `81Q`. -/
private theorem pairings_exists_cube_pairing_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∃ M₀ : ℕ, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (W' : Set (Vec d)) (L' L m : ℤ), L' < L → L ≤ m →
      ∀ Q ∈ whitneyCubes W' L', ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ χ : Vec d → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x ∉ dilatedCube 3 Q, χ x = 0) →
      (∀ x y, |χ x - χ y| ≤ Cχ * (3 : ℝ) ^ (-Q.scale) * vecNorm (x - y)) →
      ∀ (F : H1Function (cube (cubeCenter Q) (Q.scale + 4))) (f : Vec d → ℝ)
        (g H P h : Vec d → Vec d) (R : ℝ), 0 ≤ R →
        holderHalfSeminorm (cube (cubeCenter Q) (Q.scale + 4)) g ≠ ∞ →
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube (cubeCenter Q) (Q.scale + 4)) F g →
        F.toFun =ᵐ[volume.restrict (cube (cubeCenter Q) (Q.scale + 4))] f →
        F.grad =ᵐ[volume.restrict (cube (cubeCenter Q) (Q.scale + 4))] P →
        h =ᵐ[volume.restrict (dilatedCube 3 Q)] H →
        (∀ x ∈ dilatedCube 3 Q, vecNorm (h x) ≤ R) →
        (∀ x ∈ dilatedCube 3 Q, ∀ y ∈ dilatedCube 3 Q,
          vecNorm (h x - h y) ≤
            R / Real.sqrt ((3 : ℝ) ^ Q.scale) * vecNorm (x - y) ^ (1 / 2 : ℝ)) →
        let ebar := patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
        let E := patchSmoothSize γ (fun k ↦
          (Root.shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
        |∫ x, χ x * vecDot (H x) (matVecMul
            (patchDefect M.nu (sigmaBar M) W' L' L ω x) (P x))| ≤
          C * cubeVolume Q * sigmaBar M (Q.scale + 2) * R * (1 + ebar + E) ^ M₀ *
            ((ebar + E) *
                cubeOscillation (cube (cubeCenter Q) (Q.scale + 4)) (Q.scale + 4) f +
              (sizeDelta (sigmaBar M) (Q.scale + 4)
                (cube (cubeCenter Q) (Q.scale + 4)) g).toReal) := by
  obtain ⟨Cp, γp, hCp, hγp, Mp, hpair⟩ := exists_whitney_pairing_le d hc
  set Kχ : ℝ := 1 + 3 * (1 + Cχ * Real.sqrt (9 * d)) with hKχ
  have hKχ0 : 0 ≤ Kχ := by positivity
  refine ⟨Cp * Kχ, γp, mul_nonneg hCp.le hKχ0, hγp, Mp, ?_⟩
  intro γ M hM hγ W' L' L m hL'L hLm Q hQ ω hω χ h01 hsupp hlip F f g H P h R hR hfin heq hFf
    hFP hhH hhb hhh ebar E
  have h3l : (0 : ℝ) < (3 : ℝ) ^ Q.scale := zpow_pos three_pos _
  have h381 : dilatedCube 3 Q ⊆ cube (cubeCenter Q) (Q.scale + 4) := by
    rw [← dilatedCube_zpow_eq_cube Q 4]
    exact dilatedCube_mono Q (by norm_num)
  obtain ⟨hGA, hGK⟩ := pairings_cutoff_holder hCχ hR h01 hsupp hlip hhb hhh
  set K := (1 + Cχ * Real.sqrt (9 * d)) * R / Real.sqrt ((3 : ℝ) ^ Q.scale) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := hpair γ M hM hγ W' L' L m hL'L hLm Q hQ ω hω (fun x ↦ χ x • h x) R K hR hK0
    (fun x _ ↦ hGA x) hGK (fun x hx ↦ by rw [hsupp x hx, zero_smul]) F g hfin heq
  have hint : ∫ x, vecDot (χ x • h x) (matVecMul
        (patchDefect M.nu (sigmaBar M) W' L' L ω x) (F.grad x)) =
      ∫ x, χ x * vecDot (H x) (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω x) (P x)) := by
    have hm : MeasurableSet (dilatedCube 3 Q) := Metric.isOpen_ball.measurableSet
    have hae1 := (ae_restrict_iff' hm).1 hhH
    have hae2 := (ae_restrict_iff' hm).1 (ae_restrict_of_ae_restrict_of_subset h381 hFP)
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with x hx1 hx2
    by_cases hx : x ∈ dilatedCube 3 Q
    · rw [hx1 hx, hx2 hx]
      simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp [hsupp x hx, vecDot]
  have hsqrt : (3 : ℝ) ^ (((Q.scale + 2 : ℤ) : ℝ) / 2) = 3 * Real.sqrt ((3 : ℝ) ^ Q.scale) := by
    have h3' : (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast 3 Q.scale, ← Real.rpow_mul zero_le_three]
    nth_rewrite 2 [h3']
    rw [← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have hRK : R + (3 : ℝ) ^ (((Q.scale + 2 : ℤ) : ℝ) / 2) * K = Kχ * R := by
    have hs0 : Real.sqrt ((3 : ℝ) ^ Q.scale) ≠ 0 := (Real.sqrt_pos.2 h3l).ne'
    rw [hsqrt, hK, hKχ]
    field_simp
  dsimp only at hmain
  rw [hint, pairings_cubeOscillation_congr hFf, hRK] at hmain
  refine hmain.trans_eq ?_
  simp only [ebar, E, patchFactor]
  ring

/-- The bound of one cube in the form summed in Step 2. -/
private theorem pairings_cube_arith {C K v σ σ' R Γ XX P p Z Y : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (hσ : 0 < σ) (hσ' : σ ≤ 3 * σ') (hΓ : 0 ≤ Γ) (hP : 0 ≤ P) (hZ : 0 ≤ Z)
    (hp : 0 ≤ p) (hR : R ≤ K * XX * ((Real.sqrt σ)⁻¹ * Γ)) (hXP : XX * P ≤ p)
    (hY : p * Z = Y) :
    C * v * σ * R * P * Z ≤ C * K * Real.sqrt 3 * Real.sqrt σ' * (v * Γ * Y) := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hsq : Real.sqrt σ ≤ Real.sqrt 3 * Real.sqrt σ' := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hσ'
  have hσR : σ * R ≤ K * Real.sqrt σ * Γ * XX := by
    refine (mul_le_mul_of_nonneg_left hR hσ.le).trans_eq ?_
    have hss : σ * (Real.sqrt σ)⁻¹ = Real.sqrt σ := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    linear_combination (K * XX * Γ) * hss
  have h0 : 0 ≤ C * v * (K * Real.sqrt σ * Γ) :=
    mul_nonneg (mul_nonneg hC hv) (mul_nonneg (mul_nonneg hK hs.le) hΓ)
  have hY0 : 0 ≤ Y := hY ▸ mul_nonneg hp hZ
  calc C * v * σ * R * P * Z = C * v * (σ * R) * P * Z := by ring
    _ ≤ C * v * (K * Real.sqrt σ * Γ * XX) * P * Z := by gcongr
    _ = C * v * (K * Real.sqrt σ * Γ) * (XX * P) * Z := by ring
    _ ≤ C * v * (K * Real.sqrt σ * Γ) * p * Z := by gcongr
    _ = C * K * Real.sqrt σ * (v * Γ * Y) := by rw [← hY]; ring
    _ ≤ C * K * (Real.sqrt 3 * Real.sqrt σ') * (v * Γ * Y) := by
        have := mul_nonneg (mul_nonneg hv hΓ) hY0
        gcongr
    _ = C * K * Real.sqrt 3 * Real.sqrt σ' * (v * Γ * Y) := by ring

/-- **AZ Lemma `l.loc.pairings`** (`12:269-274`), display `(e.loc.pairings)`. The integer `M₀` of
`p_Q = (1 + ē_Q + E_Q)^{M₀}` is any integer from `M₁` on (`12:259`), and `jh = L - L'`. -/
theorem exists_loc_pairings (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      farOffset d + 3 ≤ L - L' →
      ∀ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
        (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
        (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m)
        (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ ζ ξ : Vec d, vecNorm ζ = 1 →
      ∀ (φ : ZeroTraceSobolev (cube (latticePt n i.1.1) L))
        (φp : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m)),
      (∀ t : ZeroTraceSobolev (cube (latticePt n i.1.1) L),
        ∫ x in cube (latticePt n i.1.1) L, vecDot (matVecMul (matTranspose
            (patchCoeff M.nu (sigmaBar M) (cube (latticePt n i.1.2) L') L' L ω x))
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in cube (latticePt n i.1.1) L,
            readoutDensity (latticePt n i.1.2) L' ζ x * ZeroTraceSobolev.toL2 t x) →
      (∀ t : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m),
        ∫ x in cube (latticePt n (0 : Fin d → ℤ)) m, vecDot (matVecMul (matTranspose
            (patchCoeffFine M.nu (sigmaBar M) (cube (latticePt n i.1.2) L') L' L m ω x))
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in cube (latticePt n (0 : Fin d → ℤ)) m,
            readoutDensity (latticePt n i.1.2) L' ζ x * ZeroTraceSobolev.toL2 t x) →
      let W' := cube (latticePt n i.1.2) L'
      let Dψ : Vec d → Vec d := fun x ↦
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x -
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x
      let ebar := fun Q : TriadicCube d ↦
        patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun Q : TriadicCube d ↦ patchSmoothSize γ (fun k ↦
        (Root.shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      let e := fun Q ↦ patchError M₀ (ebar Q) (E Q)
      let Mδ := whitneyForcingSum (sigmaBar M) W' L' (fun Q ↦ patchFactor M₀ (ebar Q) (E Q))
        (twoG M n L m i.1.1 ω ξ)
      let F := shellSum γ (fun k ↦
        (Root.shellSize γ k (cube (latticePt n i.1.1) L) (ω k)).toReal) L m
      ENNReal.ofReal |vecDot ζ (matVecMul (coarseSlope M hs i ω -
          modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)| ≤
        ENNReal.ofReal C * (whitneySum W' L' e (twoW M hs i ω ξ) + Mδ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal C * (farEnergySq (sigmaBar M) W' L' Dψ ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) * F)) *
            (whitneySum W' L' e (twoU M n m ω ξ) + Mδ) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cr, Cf, γa, hCr, hCf, hγa, hadjc⟩ := exists_pairings_cube_adjoint d hc
  obtain ⟨C2, γ2, hC2, hγ2, hadj⟩ := exists_pairings_adjoint_sum_le d hc
  obtain ⟨γc, hγc, hcomp⟩ := exists_pairings_sigma_comparisons d hc
  obtain ⟨Cχ, hCχ, hpart⟩ := exists_pairings_partition d
  obtain ⟨Cp, γp, hCp, hγp, Mp, hpair⟩ := pairings_exists_cube_pairing_le d hc hCχ
  -- the constants
  set K : ℝ := Cp * Cr * Real.sqrt 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set A₁ : ℝ := K * Real.sqrt (2 * C2) with hA₁
  set A₂ : ℝ := K * (Real.sqrt 2 + Real.sqrt (2 * C2)) * (1 + Cf) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂ + 1, min (min γp γa) (min γ2 γc), by positivity,
    lt_min (lt_min hγp hγa) (lt_min hγ2 hγc), Mp + d + 1, ?_⟩
  intro M₀ hM₀ γ M hM hγ n L' L m hs i hfar hlo hhi h₁ h₂ ω hω ζ ξ hζ φ φp hφ hφp
    W' Dψ ebar E e Mδ F
  have hγp' : γ ≤ γp := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγa' : γ ≤ γa := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ2' : γ ≤ γ2 := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc' : γ ≤ γc := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  -- the cubes
  have hx0 : latticePt n (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext k
    simp [latticePt]
  have hWU : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m := by rwa [hx0]
  have hcentre : latticePt n i.1.2 ∈ cube (latticePt n i.1.1) (L - 2) := by
    have h : latticePt n i.1.2 - latticePt n i.1.1 = latticePt n (i.1.2 - i.1.1) := by
      funext k
      simp [latticePt, mul_sub]
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, h]
    exact i.2.2.2
  have hoff : 0 ≤ farOffset d := by
    have h : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := by
      refine Int.ceil_nonneg (Real.logb_nonneg (by norm_num) ?_)
      rw [Real.one_le_sqrt]
      exact_mod_cast NeZero.one_le
    unfold farOffset
    omega
  have hL'L : L' < L := by omega
  have h81 : ∀ Q ∈ whitneyCubes W' L',
      cube (cubeCenter Q) (Q.scale + 4) ⊆ cube (latticePt n i.1.1) L := fun Q hQ ↦
    pairings_cube_subset_child hcentre hfar hQ
  have hNW : patch W' L' ⊆ cube (latticePt n i.1.1) L :=
    subset_closure.trans (closure_patch_subset_cube hcentre hfar)
  have h9W : ∀ Q ∈ whitneyCubes W' L',
      cube (cubeCenter Q) (Q.scale + 2) ⊆ cube (latticePt n i.1.1) L := fun Q hQ ↦ by
    rw [← dilatedCube_zpow_eq_cube Q 2]
    exact (dilatedCube_mono Q (by norm_num)).trans
      ((whitney_partition_b hQ).2.2.2.2.trans hNW)
  have hpos : ∀ j, 0 < sigmaBar M j := fun j ↦ (Annealed.sigmaBar M j).2
  have hvolW : 0 < (volume W').toReal := by
    rw [show (volume W').toReal = ((3 : ℝ) ^ L') ^ d by
      simp only [W']
      rw [← compare_rotCube_one, volume_toReal_rotCube (one_mem _)]]
    positivity
  let σ' := sigmaBar M L'
  have hσ'0 : 0 < σ' := hpos _
  let V' := (volume W').toReal
  -- the adjoint solutions
  have hζ' : vecNormSq ζ = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  obtain ⟨hIφ, hIp, hen⟩ := loc_exact_energy M.nu_pos hlo hhi hs.2.1 h₁ hWU hω hζ φ φp hφ hφp
  have hDφL : MemLp (⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))) 2
      (volume.restrict (cube (latticePt n i.1.1) L)) := Lp.memLp _
  have hDφpL : MemLp (⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp))) 2
      (volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)) := Lp.memLp _
  have hDψL : MemLp Dψ 2 (volume.restrict (patch W' L')) :=
    (hDφpL.mono_measure (Measure.restrict_mono (hNW.trans hWU) le_rfl)).sub
      (hDφL.mono_measure (Measure.restrict_mono hNW le_rfl))
  have hT := hadj γ M hM hγ2' (latticePt n i.1.2) L' L m ω hω _ _ hNW hWU _ _ hDφL hDφpL hIφ
    hIp hen
  have hψeq := loc_exact_psi M.nu_pos hlo hhi hWU ω ζ φ φp hφ hφp
  have hcubeadj := hadjc γ M hM hγa' (latticePt n i.1.2) (latticePt n i.1.1)
    (latticePt n (0 : Fin d → ℤ)) L' L m hL'L hs.2.2 hWU ω hω ζ hζ' φ φp hφ hφp hψeq
  obtain ⟨hI1, hI2, hexact⟩ :=
    loc_exact M hs i hfar hlo hhi h₁ h₂ ω ζ ξ φ φp hφ hφp
  obtain ⟨χ, h01, hsupp, hχlip, hloc⟩ := hpart W' L'
  -- the quantities
  let p : TriadicCube d → ℝ := fun Q ↦ patchFactor M₀ (ebar Q) (E Q)
  let τ0 := Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) * F
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hτ00 : 0 ≤ τ0 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg zero_le_three _)) hF0
  have hE0 : ∀ Q, 0 ≤ E Q := fun Q ↦ add_nonneg (mul_nonneg hγ0.le (sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  have hebar0 : ∀ Q, 0 ≤ ebar Q := fun Q ↦
    add_nonneg (homogErrorS_nonneg (by norm_num) ..) (homogErrorS_nonneg (by norm_num) ..)
  have hbase : ∀ Q, 1 ≤ 1 + ebar Q + E Q := fun Q ↦ by linarith only [hebar0 Q, hE0 Q]
  have hp1 : ∀ Q, 1 ≤ p Q := fun Q ↦ one_le_pow₀ (hbase Q)
  have he0 : ∀ Q, 0 ≤ e Q := fun Q ↦
    mul_nonneg (zero_le_one.trans (hp1 Q)) (add_nonneg (hebar0 Q) (hE0 Q))
  -- an infinite forcing makes the right side infinite
  by_cases hfin : ∀ Q : whitneyCubes W' L',
      holderHalfSeminorm (cube (cubeCenter Q.1) (Q.1.scale + 4)) (twoG M n L m i.1.1 ω ξ) ≠ ∞
  swap
  · have hC0 : ENNReal.ofReal (A₁ + A₂ + 1) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨Q, hQ⟩ := not_forall.1 hfin
    rw [ne_eq, not_not] at hQ
    have hMδ : Mδ = ∞ := by
      refine ENNReal.tsum_eq_top_of_eq_top ⟨Q, ?_⟩
      have hd : sizeDelta (sigmaBar M) (Q.1.scale + 4)
          (cube (cubeCenter Q.1) (Q.1.scale + 4)) (twoG M n L m i.1.1 ω ξ) = ∞ := by
        rw [sizeDelta, hQ, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 (hpos _))
          (Real.rpow_pos_of_pos three_pos _))).ne'
      rw [hd, ENNReal.top_pow two_ne_zero, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.2 (mul_pos (div_pos (cubeVolume_pos _) hvolW)
        (pow_pos (zero_lt_one.trans_le (hp1 _)) 2))).ne'
    rw [hMδ, add_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hC0, top_add]
    exact le_top
  have hsize : ∀ Q : whitneyCubes W' L', sizeDelta (sigmaBar M) (Q.1.scale + 4)
      (cube (cubeCenter Q.1) (Q.1.scale + 4)) (twoG M n L m i.1.1 ω ξ) ≠ ∞ := fun Q ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin Q)
  let δ : TriadicCube d → ℝ := fun Q ↦ (sizeDelta (sigmaBar M) (Q.scale + 4)
    (cube (cubeCenter Q) (Q.scale + 4)) (twoG M n L m i.1.1 ω ξ)).toReal
  let Mosc : (Vec d → ℝ) → TriadicCube d → ℝ := fun f Q ↦
    cubeOscillation (cube (cubeCenter Q) (Q.scale + 4)) (Q.scale + 4) f
  let Y : (Vec d → ℝ) → TriadicCube d → ℝ := fun f Q ↦ e Q * Mosc f Q + p Q * δ Q
  have hMosc0 : ∀ f Q, 0 ≤ Mosc f Q := fun f Q ↦
    mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hY0 : ∀ f Q, 0 ≤ Y f Q := fun f Q ↦ add_nonneg (mul_nonneg (he0 Q) (hMosc0 f Q))
    (mul_nonneg (zero_le_one.trans (hp1 Q)) ENNReal.toReal_nonneg)
  let Γ : TriadicCube d → ℝ := pairingsAdjointSize (sigmaBar M) (latticePt n i.1.2) L'
    (⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)))
    (⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)))
  let Γψ : TriadicCube d → ℝ := fun Q ↦ Real.sqrt (sigmaBar M (Q.scale + 2)) *
    vectorNormalizedL2On (dilatedCube 5 Q) Dψ
  have hΓ0 : ∀ Q, 0 ≤ Γ Q := fun Q ↦ pairingsAdjointSize_nonneg ..
  have hΓψ0 : ∀ Q, 0 ≤ Γψ Q := fun Q ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv : ∀ Q : whitneyCubes W' L', 0 ≤ cubeVolume Q.1 := fun Q ↦ (cubeVolume_pos _).le
  -- one Whitney cube
  have hcube : ∀ Q : whitneyCubes W' L',
      ENNReal.ofReal |∫ x, χ Q x * vecDot
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x)
          (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω x)
            (solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
                (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
                  (cube_isDomain _ m).2.1) ξ 0 x -
              solutionGrad (cube (latticePt n i.1.1) L) (cube_isDomain _ L) (coeffField M.nu L ω)
                (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
                (matVecMul (1 + blockFresh M hs i ω) ξ) 0 x))| ≤
        ENNReal.ofReal (K * Real.sqrt σ') *
          ENNReal.ofReal (cubeVolume Q.1 * Γ Q.1 * Y (twoW M hs i ω ξ) Q.1) ∧
      ENNReal.ofReal |∫ x, χ Q x * vecDot (Dψ x)
          (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω x)
            (solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
              (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
                (cube_isDomain _ m).2.1) ξ 0 x))| ≤
        ENNReal.ofReal (K * Real.sqrt σ') *
          ENNReal.ofReal (cubeVolume Q.1 * (Γψ Q.1 + Cf * τ0 * Γ Q.1) *
            Y (twoU M n m ω ξ) Q.1) := by
    intro Q
    have hQ := Q.2
    obtain ⟨gφ, gψ, hRφ0, hRψ0, haeφ, haeψ, hbd, hhol⟩ := hcubeadj Q.1 hQ (h9W _ hQ)
    obtain ⟨Fu, Fw, hFu, hFw, hFug, hFwg, hueq, hweq⟩ := pairings_exists_two_level_rep M hs i
      hWU ω ξ (isOpenBoundedConvexDomain_cube (cubeCenter Q.1) (Q.1.scale + 4)) (h81 _ hQ)
    have h35 : dilatedCube 3 Q.1 ⊆ dilatedCube 5 Q.1 := dilatedCube_mono Q.1 (by norm_num)
    let X := (1 + E Q.1) ^ (((d : ℝ) + 1) / 2)
    have hXP : X * X * (1 + ebar Q.1 + E Q.1) ^ Mp ≤ p Q.1 := by
      have h1 : X * X ≤ (1 + ebar Q.1 + E Q.1) ^ (d + 1) := by
        have hXX : X * X = (1 + E Q.1) ^ (d + 1) := by
          simp only [X]
          rw [← Real.rpow_add (by linarith only [hE0 Q.1]), add_halves, ← Real.rpow_natCast]
          push_cast
          rfl
        rw [hXX]
        exact pow_le_pow_left₀ (by linarith only [hE0 Q.1]) (by linarith only [hebar0 Q.1]) _
      refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans (hbase _)) _)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (hbase _) (by omega)
    have hZ : ∀ f : Vec d → ℝ, 0 ≤ (ebar Q.1 + E Q.1) * Mosc f Q.1 + δ Q.1 := fun f ↦
      add_nonneg (mul_nonneg (add_nonneg (hebar0 _) (hE0 _)) (hMosc0 _ _)) ENNReal.toReal_nonneg
    have hYeq : ∀ f : Vec d → ℝ,
        p Q.1 * ((ebar Q.1 + E Q.1) * Mosc f Q.1 + δ Q.1) = Y f Q.1 := fun f ↦ by
      simp only [Y, e, p, patchError]
      ring
    have harith : ∀ (R Γ₀ : ℝ) (f : Vec d → ℝ), 0 ≤ Γ₀ →
        R ≤ Cr * (X * X) * ((Real.sqrt (sigmaBar M (Q.1.scale + 2)))⁻¹ * Γ₀) →
        Cp * cubeVolume Q.1 * sigmaBar M (Q.1.scale + 2) * R * (1 + ebar Q.1 + E Q.1) ^ Mp *
            ((ebar Q.1 + E Q.1) * Mosc f Q.1 + δ Q.1) ≤
          K * Real.sqrt σ' * (cubeVolume Q.1 * Γ₀ * Y f Q.1) := fun R Γ₀ f hΓ₀ hR ↦
      pairings_cube_arith hCp hCr (hv Q) (hpos _)
        (hcomp γ M hM hγc' (Q.1.scale + 2) L' (by
          have := whitney_scale_le hQ
          omega)).1
        hΓ₀ (pow_nonneg (zero_le_one.trans (hbase _)) _) (hZ f)
        (zero_le_one.trans (hp1 _)) hR hXP (hYeq f)
    have hKσ : 0 ≤ K * Real.sqrt σ' := mul_nonneg hK0 (Real.sqrt_nonneg _)
    constructor
    · rw [← ENNReal.ofReal_mul hKσ]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (harith _ _ _ (hΓ0 _) le_rfl))
      exact hpair γ M hM hγp' W' L' L m hL'L hs.2.2 Q.1 hQ ω hω (χ Q) (h01 Q) (hsupp Q)
        (hχlip Q) Fw _ (twoG M n L m i.1.1 ω ξ) _ _ gφ _ hRφ0 (hfin Q) hweq hFw hFwg
        (ae_restrict_of_ae_restrict_of_subset h35 haeφ) (fun x hx ↦ (hbd x hx).1)
        (fun x hx y hy ↦ (hhol x hx y hy).1)
    · rw [← ENNReal.ofReal_mul hKσ]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (harith _ _ _
        (add_nonneg (hΓψ0 _) (mul_nonneg (mul_nonneg hCf hτ00) (hΓ0 _))) le_rfl))
      exact hpair γ M hM hγp' W' L' L m hL'L hs.2.2 Q.1 hQ ω hω (χ Q) (h01 Q) (hsupp Q)
        (hχlip Q) Fu _ (twoG M n L m i.1.1 ω ξ) _ _ gψ _ hRψ0 (hfin Q) hueq hFu hFug
        (ae_restrict_of_ae_restrict_of_subset h35 haeψ) (fun x hx ↦ (hbd x hx).2)
        (fun x hx y hy ↦ (hhol x hx y hy).2)
  -- Steps 2 and 3
  obtain ⟨hfirst, hsecond⟩ := pairings_sum_le (v := fun Q : whitneyCubes W' L' ↦ cubeVolume Q.1)
    (Γ := fun Q ↦ Γ Q.1) (Γψ := fun Q ↦ Γψ Q.1) (Yw := fun Q ↦ Y (twoW M hs i ω ξ) Q.1)
    (Yu := fun Q ↦ Y (twoU M n m ω ξ) Q.1) hv (fun _ ↦ hΓ0 _) (fun _ ↦ hΓψ0 _)
    (fun _ ↦ hY0 _ _) (fun _ ↦ hY0 _ _) hK0 hC2.le hσ'0 hvolW (mul_nonneg hCf hτ00)
    ((hloc _ hI1).trans (ENNReal.tsum_le_tsum fun Q ↦ (hcube Q).1))
    ((hloc _ hI2).trans (ENNReal.tsum_le_tsum fun Q ↦ (hcube Q).2))
    hT (pairings_tsum_sq_le hvolW e p (twoW M hs i ω ξ) (twoG M n L m i.1.1 ω ξ) hsize)
    (pairings_tsum_sq_le hvolW e p (twoU M n m ω ξ) (twoG M n L m i.1.1 ω ξ) hsize)
  have hfar2 : farEnergySq (sigmaBar M) W' L' Dψ ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (σ' * V')) *
        (∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 * Γψ Q.1 ^ 2)) ^
          (1 / 2 : ℝ) := by
    have h := mul_nonneg hσ'0.le hvolW.le
    rw [pairings_farEnergySq_eq (fun k ↦ (hpos k).le) W' L' hDψL]
    change (ENNReal.ofReal (σ' * V') * _) ^ (1 / 2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg h (by norm_num),
      ← Real.sqrt_eq_rpow]
  rw [← hfar2] at hsecond
  have hτ : farEnergySq (sigmaBar M) W' L' Dψ ^ (1 / 2 : ℝ) + ENNReal.ofReal (Cf * τ0) ≤
      ENNReal.ofReal (1 + Cf) *
        (farEnergySq (sigmaBar M) W' L' Dψ ^ (1 / 2 : ℝ) + ENNReal.ofReal τ0) := by
    rw [mul_add, ENNReal.ofReal_mul hCf]
    refine add_le_add (le_mul_of_one_le_left' ?_) (mul_le_mul_left ?_ _)
    · exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right hCf)
    · exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  have hsecond' := hsecond.trans (mul_le_mul_left (mul_le_mul_right hτ _) _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hA₂] at hsecond'
  -- `(e.loc.exact)`
  have hsum : |vecDot ζ (matVecMul (coarseSlope M hs i ω -
        modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)| ≤
      |∫ x in patch W' L', vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x)
          (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω x)
            (solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
                (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
                  (cube_isDomain _ m).2.1) ξ 0 x -
              solutionGrad (cube (latticePt n i.1.1) L) (cube_isDomain _ L) (coeffField M.nu L ω)
                (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
                (matVecMul (1 + blockFresh M hs i ω) ξ) 0 x))| +
        |∫ x in patch W' L', vecDot (Dψ x)
          (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω x)
            (solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
              (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
                (cube_isDomain _ m).2.1) ξ 0 x))| := by
    rw [hexact]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_neg]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine add_le_add (hfirst.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    (hsecond'.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _))
  · linarith only [hA₂0]
  · linarith only [hA₁0]

end AnomalousScaling.LocalStability
