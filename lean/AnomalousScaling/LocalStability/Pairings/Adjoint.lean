module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.LocalStability.Pairings.Energy
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Algsuperdiff.Section3.Cutoff.Limit
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Pairings.Geometry
import AnomalousScaling.LocalStability.Pairings.Regularity
import AnomalousScaling.LocalStability.Whitney.Packing

/-!
# Step 1: the adjoint solutions on a Whitney cube

AZ `sections/12-local-stability.tex:275-285`, Step 1 of Lemma `l.loc.pairings`: on `3Q` the
gradients of `φ` and of `ψ = φ⁺ - φ` are bounded and Hölder continuous, with the bounds of
`12:283-284`. The sup bound for `∇φ⁺` on `5Q`, which controls the forcing of the equation of `ψ`,
comes from the interior estimate on the balls of side `3^{l-1}` centred at all points of `5Q`.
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

private theorem pairings_vectorNormalizedL2On_congr {V : Set (Vec d)} {F G : Vec d → Vec d}
    (h : F =ᵐ[volume.restrict V] G) : vectorNormalizedL2On V F = vectorNormalizedL2On V G := by
  refine (sq_eq_sq₀ (a := vectorNormalizedL2On V F) (b := vectorNormalizedL2On V G)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1 ?_
  rw [pairings_vectorNormalizedL2On_sq, pairings_vectorNormalizedL2On_sq]
  exact congrArg _ (integral_congr_ae (h.mono fun x hx ↦ by simp only [hx]))

/-- Averages over a subset of comparable volume. -/
private theorem pairings_vectorNormalizedL2On_mono {V U : Set (Vec d)} (hVU : V ⊆ U)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hV : 0 < (volume V).toReal) (hUfin : volume U ≠ ∞)
    (hU : (volume U).toReal ≤ κ ^ 2 * (volume V).toReal) :
    vectorNormalizedL2On V F ≤ κ * vectorNormalizedL2On U F := by
  have hI : ∫ x in V, vecNormSq (F x) ≤ ∫ x in U, vecNormSq (F x) :=
    setIntegral_mono_set (pairings_integrableOn_vecNormSq hF)
      (ae_of_all _ fun _ ↦ vecNormSq_nonneg _) (ae_of_all _ hVU)
  have h0 : 0 ≤ ∫ x in V, vecNormSq (F x) := integral_nonneg fun _ ↦ vecNormSq_nonneg _
  have hUpos : 0 < (volume U).toReal :=
    hV.trans_le (ENNReal.toReal_mono hUfin (measure_mono hVU))
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hκ (Real.sqrt_nonneg _))).1 ?_
  change vectorNormalizedL2On V F ^ 2 ≤ (κ * vectorNormalizedL2On U F) ^ 2
  rw [mul_pow, pairings_vectorNormalizedL2On_sq, pairings_vectorNormalizedL2On_sq,
    inv_mul_le_iff₀ hV]
  refine hI.trans ?_
  have heq : (volume V).toReal * (κ ^ 2 * ((volume U).toReal⁻¹ * ∫ x in U, vecNormSq (F x))) =
      (κ ^ 2 * (volume V).toReal) * (volume U).toReal⁻¹ * ∫ x in U, vecNormSq (F x) := by ring
  rw [heq]
  refine le_mul_of_one_le_left (h0.trans hI) ?_
  rw [← div_eq_mul_inv, one_le_div hUpos]
  exact hU

/-- The equation of a function of `H¹₀(D)` on `V ⊆ D`, for its `H¹(V)` representative. -/
private theorem pairings_scalar_solution [NeZero d] {V D : Set (Vec d)} (hV : IsOpen V)
    (hD : IsOpen D) (hVD : V ⊆ D) (hVfin : volume V ≠ ∞) {b : CoeffField d}
    {Dh : Vec d → Vec d} {f : Vec d → ℝ} (u : H1Function V)
    (hu : u.grad =ᵐ[volume.restrict V] Dh) (hf : MemScalarLInfOn V f)
    (heq : ∀ t : ZeroTraceSobolev D,
      ∫ x in D, vecDot (matVecMul (b x) (Dh x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in D, f x * ZeroTraceSobolev.toL2 t x) :
    IsScalarForcedWeakSolution b V f u := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  refine ⟨MemLp.mono_exponent hf le_top, fun v ↦ ?_⟩
  obtain ⟨T, hT1, hT2⟩ := pairings_extend_test hV hD hVD v
  rw [← hT2, ← heq T, hT1]
  exact integral_congr_ae (hu.mono fun x hx ↦ by simp only [hx])

/-- Step 1 of Lemma `l.loc.pairings` on one Whitney cube `Q`: with `σ = σ̄_{l_Q+2}`,
`X = (1 + E_Q)^{(d+1)/2}`, the energy size `Γ` of `φ`, `φ⁺` on `Q`, the energy size `Γψ` of `ψ` on
`5Q` and the size `τ` of the band forcing, `∇φ` has size `C X σ^{-1/2} Γ` and `∇ψ` has size
`C X² σ^{-1/2} (Γψ + C' τ Γ)` on `3Q`, both in sup norm and in the Hölder-`1/2` seminorm. -/
theorem exists_pairings_cube_adjoint (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C Cf γ₀ : ℝ, 0 ≤ C ∧ 0 ≤ Cf ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (z' zW xU : Vec d) (L' L m : ℤ), L' < L → L ≤ m → cube zW L ⊆ cube xU m →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ ζ : Vec d, vecNormSq ζ = 1 →
      ∀ (φ : ZeroTraceSobolev (cube zW L)) (φp : ZeroTraceSobolev (cube xU m)),
      let Dφ : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))
      let Dφp : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp))
      let Dψ : Vec d → Vec d := fun x ↦ Dφp x - Dφ x
      (∀ t : ZeroTraceSobolev (cube zW L),
        ∫ x in cube zW L, vecDot (matVecMul (matTranspose
            (patchCoeff M.nu (sigmaBar M) (cube z' L') L' L ω x)) (Dφ x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in cube zW L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) →
      (∀ t : ZeroTraceSobolev (cube xU m),
        ∫ x in cube xU m, vecDot (matVecMul (matTranspose
            (patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L m ω x)) (Dφp x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in cube xU m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) →
      (∀ t : ZeroTraceSobolev (cube zW L),
        ∫ x in cube zW L, vecDot (matVecMul (matTranspose
            (patchCoeff M.nu (sigmaBar M) (cube z' L') L' L ω x)) (Dψ x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in cube zW L, (-vecDot (bandForcing ω m L x) (Dφp x)) *
            ZeroTraceSobolev.toL2 t x) →
      ∀ Q ∈ whitneyCubes (cube z' L') L', cube (cubeCenter Q) (Q.scale + 2) ⊆ cube zW L →
      let σ := sigmaBar M (Q.scale + 2)
      let X := (1 + patchSmoothSize γ (fun k ↦
        (Root.shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m) ^
          (((d : ℝ) + 1) / 2)
      let τ := Cf * (Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) *
        shellSum γ (fun k ↦ (Root.shellSize γ k (cube zW L) (ω k)).toReal) L m)
      let Γ := pairingsAdjointSize (sigmaBar M) z' L' Dφ Dφp Q
      let Γψ := Real.sqrt σ * vectorNormalizedL2On (dilatedCube 5 Q) Dψ
      let Rφ := C * (X * X) * ((Real.sqrt σ)⁻¹ * Γ)
      let Rψ := C * (X * X) * ((Real.sqrt σ)⁻¹ * (Γψ + τ * Γ))
      ∃ gφ gψ : Vec d → Vec d, 0 ≤ Rφ ∧ 0 ≤ Rψ ∧
        gφ =ᵐ[volume.restrict (dilatedCube 5 Q)] Dφ ∧
        gψ =ᵐ[volume.restrict (dilatedCube 5 Q)] Dψ ∧
        (∀ x ∈ dilatedCube 3 Q, vecNorm (gφ x) ≤ Rφ ∧ vecNorm (gψ x) ≤ Rψ) ∧
        ∀ x ∈ dilatedCube 3 Q, ∀ y ∈ dilatedCube 3 Q,
          vecNorm (gφ x - gφ y) ≤
              Rφ / Real.sqrt ((3 : ℝ) ^ Q.scale) * vecNorm (x - y) ^ (1 / 2 : ℝ) ∧
            vecNorm (gψ x - gψ y) ≤
              Rψ / Real.sqrt ((3 : ℝ) ^ Q.scale) * vecNorm (x - y) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cr, γr, hCr, hγr, hreg⟩ := exists_pairings_adjoint_regularity d hc
  obtain ⟨Cf, γf, hCf, hγf, hforce⟩ := exists_pairings_bandForcing_le d hc
  set C := Cr * (1 + (3 : ℝ) ^ d * Cr) with hC
  have hC0 : 0 ≤ C := mul_nonneg hCr (by positivity)
  have hCrC : Cr ≤ C := le_mul_of_one_le_right hCr
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hCr))
  refine ⟨C, Cf, min γr γf, hC0, hCf, lt_min hγr hγf, ?_⟩
  intro γ M hM hγ z' zW xU L' L m hL'L hLm hWU ω hω ζ hζ' φ φp Dφ Dφp Dψ hφ hφp hψeq Q hQ h9W
    σ X τ Γ Γψ Rφ Rψ
  have hγr' : γ ≤ γr := hγ.trans (min_le_left _ _)
  have hγf' : γ ≤ γf := hγ.trans (min_le_right _ _)
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  set l := Q.scale with hl
  set c := cubeCenter Q with hcQ
  set E := patchSmoothSize γ (fun k ↦
    (Root.shellSize γ k (cube c (l + 3)) (ω k)).toReal) l m with hE
  have hDφL : MemLp Dφ 2 (volume.restrict (cube zW L)) := Lp.memLp _
  have hDφpL : MemLp Dφp 2 (volume.restrict (cube xU m)) := Lp.memLp _
  have hres : ∀ {V V'' : Set (Vec d)}, V ⊆ V'' → ∀ {f : Vec d → Vec d},
      MemLp f 2 (volume.restrict V'') → MemLp f 2 (volume.restrict V) := fun h _ hf ↦
    hf.mono_measure (Measure.restrict_mono h le_rfl)
  have hlL' : l ≤ L' - 1 := whitney_scale_le hQ
  have hσ0 : 0 < σ := (Annealed.sigmaBar M (l + 2)).2
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ0
  have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hE0 : 0 ≤ E := add_nonneg (mul_nonneg hγ0.le (sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
  have hX1 : 1 ≤ X := Real.one_le_rpow (le_add_of_nonneg_right hE0) (by positivity)
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  set τ0 := Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) *
    shellSum γ (fun k ↦ (Root.shellSize γ k (cube zW L) (ω k)).toReal) L m with hτ0
  have hτ00 : 0 ≤ τ0 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg zero_le_three _)) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)
  have hΓ0 : 0 ≤ Γ := pairingsAdjointSize_nonneg ..
  have hΓψ0 : 0 ≤ Γψ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h5 : dilatedCube 5 Q = Metric.ball c (5 * (3 : ℝ) ^ l / 2) :=
    pairings_dilatedCube_eq_ball _ _
  have h3 : dilatedCube 3 Q = Metric.ball c (3 * (3 : ℝ) ^ l / 2) :=
    pairings_dilatedCube_eq_ball _ _
  have h9b : cube c (l + 2) = Metric.ball c (9 * (3 : ℝ) ^ l / 2) := by
    have h := dilatedCube_zpow_eq_cube Q 2
    rw [← hl, ← hcQ] at h
    rw [← h, pairings_dilatedCube_eq_ball]
    norm_num [← hl, ← hcQ]
  have h59 : Metric.ball c (5 * (3 : ℝ) ^ l / 2) ⊆ cube c (l + 2) := by
    rw [h9b]
    exact Metric.ball_subset_ball (by linarith only [h3l])
  have h5W := h59.trans h9W
  -- Step 1 for the adjoint solutions
  obtain ⟨uφ, -, huφ⟩ := pairings_exists_h1_restrict (isOpenBoundedConvexDomain_cube zW L)
    Metric.isOpen_ball h5W φ
  obtain ⟨uφp, -, huφp⟩ := pairings_exists_h1_restrict (isOpenBoundedConvexDomain_cube xU m)
    Metric.isOpen_ball (h5W.trans hWU) φp
  set Z := pairingsReadoutSup z' L' Q with hZ
  have hZ0 : 0 ≤ Z := pairingsReadoutSup_nonneg ..
  have hreadm : ∀ (y : Vec d) (r : ℝ), Metric.ball y r ⊆ cube c (l + 2) →
      MemScalarLInfOn (Metric.ball y r) (readoutDensity z' L' ζ) ∧
        scalarLInfSizeOn (Metric.ball y r) (readoutDensity z' L' ζ) ≤ Z := by
    intro y r hsub
    have hae : ∀ᵐ x ∂volume.restrict (Metric.ball y r), ‖readoutDensity z' L' ζ x‖ ≤ Z :=
      ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦
        abs_readoutDensity_le_pairingsReadoutSup hζ' (hsub hx)
    have : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine ⟨MemLp.of_bound
      ((memLp_readoutDensity z' L' ζ).restrict _).aestronglyMeasurable Z hae, ?_⟩
    refine ENNReal.toReal_le_of_le_ofReal hZ0 ?_
    rw [eLpNorm_exponent_top
      ((memLp_readoutDensity z' L' ζ).restrict _).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hae
  set a := vectorNormalizedL2On (dilatedCube 5 Q) Dφ with ha
  set b := vectorNormalizedL2On (cube c (l + 2)) Dφp with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hΓQ : Γ = Real.sqrt σ * a + Real.sqrt σ * b +
      (Real.sqrt σ)⁻¹ * (3 : ℝ) ^ l * Z := rfl
  have hΓa : a + (3 : ℝ) ^ l * (σ⁻¹ * Z) ≤ (Real.sqrt σ)⁻¹ * Γ ∧
      b + (3 : ℝ) ^ l * (σ⁻¹ * Z) ≤ (Real.sqrt σ)⁻¹ * Γ := by
    have heq : (Real.sqrt σ)⁻¹ * Γ = a + b + (3 : ℝ) ^ l * (σ⁻¹ * Z) := by
      have hss : σ⁻¹ = (Real.sqrt σ)⁻¹ * (Real.sqrt σ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hσ0.le]
      rw [hΓQ, hss]
      field_simp
    rw [heq]
    exact ⟨by linarith only [hb0], by linarith only [ha0]⟩
  -- `∇φ`
  have hsolφ : IsScalarForcedWeakSolution (fun x ↦ matTranspose
        (patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L L ω x))
      (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) (readoutDensity z' L' ζ) uφ := by
    rw [patchCoeffFine_self]
    exact pairings_scalar_solution Metric.isOpen_ball
      (isOpenBoundedConvexDomain_cube zW L).isOpen h5W measure_ball_lt_top.ne uφ huφ
      (hreadm _ _ h59).1 hφ
  obtain ⟨gφ, hgφae, hgφb, hgφh⟩ := hreg γ M hM hγr' (cube z' L') L' L m hL'L Q hQ L le_rfl hLm ω hω
    c l le_rfl h59 uφ _ (hreadm _ _ h59).1 hsolφ
  set Rφ₀ := Cr * X * ((Real.sqrt σ)⁻¹ * Γ) with hRφ₀
  have hRφ₀le : Rφ₀ ≤ Rφ := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (inv_nonneg.2 hsσ.le) hΓ0)
    exact mul_le_mul hCrC (le_mul_of_one_le_left hX0 hX1) hX0 hC0
  have hRφ0 : 0 ≤ Rφ := mul_nonneg (mul_nonneg hC0 (mul_nonneg hX0 hX0))
    (mul_nonneg (inv_nonneg.2 hsσ.le) hΓ0)
  have hRφle : Cr * X * (vectorNormalizedL2On (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) uφ.grad +
        (3 : ℝ) ^ l * (σ⁻¹ * scalarLInfSizeOn (Metric.ball c (5 * (3 : ℝ) ^ l / 2))
          (readoutDensity z' L' ζ))) ≤ Rφ₀ := by
    refine mul_le_mul_of_nonneg_left (le_trans (add_le_add ?_ ?_) hΓa.1) (mul_nonneg hCr hX0)
    · rw [pairings_vectorNormalizedL2On_congr huφ, ← h5]
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hreadm _ _ h59).2
        (inv_nonneg.2 hσ0.le)) h3l.le
  -- `∇φ⁺` on `5Q`
  set Rp := (3 : ℝ) ^ d * Cr * X * ((Real.sqrt σ)⁻¹ * Γ) with hRp
  have hRp0 : 0 ≤ Rp := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCr) hX0)
    (mul_nonneg (inv_nonneg.2 hsσ.le) (hΓ0))
  have hDφpsup : ∀ᵐ x ∂volume.restrict (Metric.ball c (5 * (3 : ℝ) ^ l / 2)),
      vecNorm (Dφp x) ≤ Rp := by
    have h3l1 : (3 : ℝ) ^ (l - 1) = (3 : ℝ) ^ l / 3 := by
      rw [zpow_sub_one₀ (three_ne_zero' ℝ), div_eq_mul_inv]
    have hlocal : ∀ y ∈ Metric.ball c (5 * (3 : ℝ) ^ l / 2),
        ∀ᵐ x ∂volume.restrict (Metric.ball y (3 * (3 : ℝ) ^ (l - 1) / 2)),
          vecNorm (Dφp x) ≤ Rp := by
      intro y hy
      have hsub : Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2) ⊆ cube c (l + 2) := by
        rw [h9b]
        refine Metric.ball_subset_ball' ?_
        have h := Metric.mem_ball.1 hy
        rw [h3l1]
        linarith only [h, h3l]
      obtain ⟨u, -, hu⟩ := pairings_exists_h1_restrict (isOpenBoundedConvexDomain_cube xU m)
        Metric.isOpen_ball (hsub.trans (h9W.trans hWU)) φp
      have hsol : IsScalarForcedWeakSolution (fun x ↦ matTranspose
            (patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L m ω x))
          (Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2)) (readoutDensity z' L' ζ) u :=
        pairings_scalar_solution Metric.isOpen_ball
          (isOpenBoundedConvexDomain_cube xU m).isOpen (hsub.trans (h9W.trans hWU))
          measure_ball_lt_top.ne u hu (hreadm _ _ hsub).1 hφp
      obtain ⟨gp, hgpae, hgpb, -⟩ := hreg γ M hM hγr' (cube z' L') L' L m hL'L Q hQ m hLm le_rfl ω
        hω y (l - 1) (by omega) hsub u _ (hreadm _ _ hsub).1 hsol
      have hle : Cr * X *
            (vectorNormalizedL2On (Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2)) u.grad +
            (3 : ℝ) ^ (l - 1) * (σ⁻¹ * scalarLInfSizeOn
              (Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2)) (readoutDensity z' L' ζ))) ≤ Rp := by
        have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
        have hN : vectorNormalizedL2On (Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2)) u.grad ≤
            3 ^ d * b := by
          rw [pairings_vectorNormalizedL2On_congr hu]
          have hball : ∀ (x : Vec d) (r : ℝ), 0 < r →
              (volume (Metric.ball x r)).toReal = (2 * r) ^ d := fun x r hr ↦ by
            rw [Real.volume_pi_ball _ hr, Fintype.card_fin,
              ENNReal.toReal_ofReal (by positivity)]
          have hr5 : 0 < 5 * (3 : ℝ) ^ (l - 1) / 2 := by positivity
          refine pairings_vectorNormalizedL2On_mono (κ := (3 : ℝ) ^ d) hsub
            (hres (h9W.trans hWU) hDφpL)
            (by positivity) (by rw [hball _ _ hr5]; positivity)
            (h9b ▸ measure_ball_lt_top.ne) ?_
          rw [h9b, hball _ _ (by positivity), hball _ _ hr5, ← pow_mul, mul_comm d 2, pow_mul,
            ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ d
          rw [h3l1]
          linarith only [h3l]
        have hF' : (3 : ℝ) ^ (l - 1) * (σ⁻¹ * scalarLInfSizeOn
              (Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2)) (readoutDensity z' L' ζ)) ≤
            3 ^ d * ((3 : ℝ) ^ l * (σ⁻¹ * Z)) := by
          refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h3d)
          exact mul_le_mul (zpow_le_zpow_right₀ (by norm_num) (by omega))
            (mul_le_mul_of_nonneg_left (hreadm _ _ hsub).2 (inv_nonneg.2 hσ0.le))
            (mul_nonneg (inv_nonneg.2 hσ0.le) ENNReal.toReal_nonneg) h3l.le
        have h := mul_le_mul_of_nonneg_left hΓa.2 (show (0 : ℝ) ≤ 3 ^ d by positivity)
        rw [mul_add] at h
        refine (mul_le_mul_of_nonneg_left ((add_le_add hN hF').trans h)
          (mul_nonneg hCr hX0)).trans_eq ?_
        rw [hRp]
        ring
      have hsub3 : Metric.ball y (3 * (3 : ℝ) ^ (l - 1) / 2) ⊆
          Metric.ball y (5 * (3 : ℝ) ^ (l - 1) / 2) := by
        refine Metric.ball_subset_ball ?_
        have := zpow_pos (three_pos (α := ℝ)) (l - 1)
        linarith only [this]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub3 (hgpae.trans hu),
        ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx hxm
      have hx' : gp x = Dφp x := hx
      rw [← hx']
      exact (hgpb x hxm).trans hle
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun y hy ↦ ?_
    have hy5 : y ∈ Metric.ball c (5 * (3 : ℝ) ^ l / 2) := (Classical.not_imp.1 hy).1
    refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y
      (show 0 < 3 * (3 : ℝ) ^ (l - 1) / 2 by positivity)), ?_⟩
    have h := hlocal y hy5
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff] at h
    refine measure_mono_null (fun x hx ↦ ?_) h
    exact fun himp ↦ (Classical.not_imp.1 hx.1).2 (himp hx.2)
  -- `∇ψ`
  set fψ : Vec d → ℝ := fun x ↦ -vecDot (bandForcing ω m L x) (Dφp x) with hfψ
  set Sf := Cf * τ0 * σ * ((3 : ℝ) ^ l)⁻¹ with hSf
  have hSf0 : 0 ≤ Sf := by
    have := inv_nonneg.2 h3l.le
    positivity
  have hfψae : ∀ᵐ x ∂volume.restrict (Metric.ball c (5 * (3 : ℝ) ^ l / 2)),
      ‖fψ x‖ ≤ Sf * Rp := by
    filter_upwards [hDφpsup, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxm
    have hb' : vecNorm (bandForcing ω m L x) ≤ Sf := by
      have h : σ⁻¹ * (3 : ℝ) ^ l * vecNorm (bandForcing ω m L x) ≤ Cf * τ0 :=
        hforce γ M hM hγf' l L' L m (by omega) hL'L.le hLm ω hω (cube zW L)
        (cube_isDomain zW L).2.1 x (h5W hxm)
      have h' := mul_le_mul_of_nonneg_left h hσ0.le
      rw [mul_assoc σ⁻¹, mul_inv_cancel_left₀ hσ0.ne'] at h'
      rw [hSf, ← div_eq_mul_inv, le_div_iff₀ h3l]
      linear_combination h'
    have hcs : |vecDot (bandForcing ω m L x) (Dφp x)| ≤
        vecNorm (bandForcing ω m L x) * vecNorm (Dφp x) := by
      have h := abs_real_inner_le_norm (WithLp.toLp 2 (bandForcing ω m L x) :
        EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (Dφp x))
      rw [PiLp.inner_apply] at h
      unfold Homogenization.Book.Ch02.vecNorm vecDot
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)) h
      simp [mul_comm]
    rw [hfψ, Real.norm_eq_abs, abs_neg]
    exact hcs.trans (mul_le_mul hb' hx (vecNorm_nonneg _) hSf0)
  have hfψm : AEStronglyMeasurable fψ
      (volume.restrict (Metric.ball c (5 * (3 : ℝ) ^ l / 2))) := by
    have hD := hres (h5W.trans hWU) hDφpL
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_).neg
    exact ((continuous_apply k).comp
      (continuous_bandForcing ω m L)).aestronglyMeasurable.mul
        (memLp_pi_iff.1 hD k).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Metric.ball c (5 * (3 : ℝ) ^ l / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hfψL : MemScalarLInfOn (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) fψ :=
    MemLp.of_bound hfψm _ hfψae
  obtain ⟨uψ, -, huψ⟩ : ∃ u : H1Function (Metric.ball c (5 * (3 : ℝ) ^ l / 2)),
      u = uφp - uφ ∧ u.grad =ᵐ[volume.restrict (Metric.ball c (5 * (3 : ℝ) ^ l / 2))] Dψ := by
    refine ⟨uφp - uφ, rfl, ?_⟩
    filter_upwards [huφ, huφp] with x hx hx'
    rw [H1Function.sub_grad]
    change uφp.grad x - uφ.grad x = _
    rw [hx, hx']
  have hsolψ : IsScalarForcedWeakSolution (fun x ↦ matTranspose
        (patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L L ω x))
      (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) fψ uψ := by
    rw [patchCoeffFine_self]
    exact pairings_scalar_solution Metric.isOpen_ball
      (isOpenBoundedConvexDomain_cube zW L).isOpen h5W measure_ball_lt_top.ne uψ huψ
      hfψL hψeq
  obtain ⟨gψ, hgψae, hgψb, hgψh⟩ := hreg γ M hM hγr' (cube z' L') L' L m hL'L Q hQ L le_rfl hLm ω hω
    c l le_rfl h59 uψ _ hfψL hsolψ
  have hRψ : Rψ = Cr * (1 + 3 ^ d * Cr) * (X * X) *
      ((Real.sqrt σ)⁻¹ * (Γψ + Cf * τ0 * Γ)) := rfl
  have hΓsum0 : 0 ≤ Γψ + Cf * τ0 * Γ :=
    add_nonneg (hΓψ0) (mul_nonneg (mul_nonneg hCf hτ00) (hΓ0))
  have hRψ0 : 0 ≤ Rψ := mul_nonneg (mul_nonneg (mul_nonneg hCr (by positivity))
    (mul_nonneg hX0 hX0)) (mul_nonneg (inv_nonneg.2 hsσ.le) hΓsum0)
  have hRψle : Cr * X * (vectorNormalizedL2On (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) uψ.grad +
        (3 : ℝ) ^ l * (σ⁻¹ * scalarLInfSizeOn (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) fψ)) ≤
      Rψ := by
    have hN : vectorNormalizedL2On (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) uψ.grad =
        (Real.sqrt σ)⁻¹ * Γψ := by
      rw [pairings_vectorNormalizedL2On_congr huψ, ← h5]
      exact (inv_mul_cancel_left₀ hsσ.ne' _).symm
    have hsup : scalarLInfSizeOn (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) fψ ≤ Sf * Rp := by
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hSf0 hRp0) ?_
      rw [eLpNorm_exponent_top hfψm]
      exact eLpNormEssSup_le_of_ae_bound hfψae
    have h2 : (3 : ℝ) ^ l * (σ⁻¹ * scalarLInfSizeOn (Metric.ball c (5 * (3 : ℝ) ^ l / 2)) fψ) ≤
        Cf * τ0 * Rp := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup
        (inv_nonneg.2 hσ0.le)) h3l.le).trans_eq ?_
      rw [hSf]
      field_simp
    rw [hN]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (mul_nonneg hCr hX0)).trans ?_
    -- `X ≥ 1`
    set u := (Real.sqrt σ)⁻¹ * Γψ with hu
    set v := Cf * τ0 * ((Real.sqrt σ)⁻¹ * Γ) with hv
    have hu0 : 0 ≤ u := mul_nonneg (inv_nonneg.2 hsσ.le) (hΓψ0)
    have hv0 : 0 ≤ v := mul_nonneg (mul_nonneg hCf hτ00)
      (mul_nonneg (inv_nonneg.2 hsσ.le) (hΓ0))
    have hRv : Cf * τ0 * Rp = 3 ^ d * Cr * X * v := by
      rw [hRp, hv]
      ring
    have hRψeq : Rψ = Cr * (1 + 3 ^ d * Cr) * (X * X) * (u + v) := by
      rw [hRψ, hu, hv]
      ring
    rw [hRv, hRψeq]
    set k : ℝ := 3 ^ d * Cr with hk
    have hk0 : 0 ≤ k := mul_nonneg (by positivity) hCr
    have h4 : u + k * X * v ≤ (1 + k) * X * (u + v) := by
      have h5' : u ≤ X * u := le_mul_of_one_le_left hu0 hX1
      have h6 : 0 ≤ k * X * u := mul_nonneg (mul_nonneg hk0 hX0) hu0
      have h7 : 0 ≤ X * v := mul_nonneg hX0 hv0
      linear_combination h5' + h6 + h7
    refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg hCr hX0)).trans_eq ?_
    ring
  refine ⟨gφ, gψ, hRφ0, hRψ0, h5 ▸ hgφae.trans huφ, h5 ▸ hgψae.trans huψ, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · rw [h3] at hx
    exact ⟨(hgφb x hx).trans (hRφle.trans hRφ₀le), (hgψb x hx).trans hRψle⟩
  · rw [h3] at hx hy
    have hmono : ∀ {a b : ℝ}, a ≤ b → a / Real.sqrt ((3 : ℝ) ^ l) * vecNorm (x - y) ^ (1 / 2 : ℝ) ≤
        b / Real.sqrt ((3 : ℝ) ^ l) * vecNorm (x - y) ^ (1 / 2 : ℝ) := fun h ↦
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (vecNorm_nonneg _) _)
    exact ⟨(hgφh x hx y hy).trans (hmono (hRφle.trans hRφ₀le)),
      (hgψh x hx y hy).trans (hmono hRψle)⟩

end AnomalousScaling.LocalStability
