module

public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.FamilySummable
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Perturb.Weighted
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Near.Radius
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-!
# Near families (`l.root.near`)

AZ `sections/07-root.tex:260-276`, Lemma `l.root.near`: for a root `(V, c_V)` of scale `c`, the
error of `a_L - H` on the near families `𝒜^pl_V`, `𝒜^+_V` is cubic in the canonical error of
radius zero and in the size `B = σ̄_c^{-1} 3^{γc} r_V(k_L - k_{c_V})` (`root_near_error`), and `B`
is `𝒰_V`-measurable with moments `‖B‖_{L^m} ≤ C √(mγ)` (`root_near_size`). Here
`k_L - k_{c_V} = a_L - a_{c_V}`. The pointwise estimate holds for every `γ`, comparator `σ̄`,
cutoff `c_V` and scale `L`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem rootNear_integrable_entry (V : Window d) {K : Vec d → Mat d} (hK : Continuous K)
    (i j : Fin d) : IntegrableOn (fun y ↦ K y i j) V.bigCube volume :=
  ((hK.matrix_elem i j).continuousOn.integrableOn_compact
    (rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)).2.1.isCompact_closure).mono_set
    subset_closure

private theorem rootNear_average_sub (V : Window d) {K K' : Vec d → Mat d} (hK : Continuous K)
    (hK' : Continuous K') :
    volumeAverageMat V.bigCube (fun y ↦ K y - K' y) =
      volumeAverageMat V.bigCube K - volumeAverageMat V.bigCube K' := by
  ext i j
  change (volume V.bigCube).toReal⁻¹ * ∫ y in V.bigCube, (K y i j - K' y i j) =
    (volume V.bigCube).toReal⁻¹ * (∫ y in V.bigCube, K y i j) -
      (volume V.bigCube).toReal⁻¹ * ∫ y in V.bigCube, K' y i j
  rw [integral_sub (rootNear_integrable_entry V hK i j) (rootNear_integrable_entry V hK' i j),
    mul_sub]

/-- The average of `a_m - a_l` over a set is skew. -/
private theorem rootNear_average_skew (ν : ℝ) (m l : ℤ) (ω : ℤ → ShellField d)
    (G : Set (Vec d)) :
    matTranspose (volumeAverageMat G (fun y ↦ coeffField ν m ω y - coeffField ν l ω y)) =
      -volumeAverageMat G (fun y ↦ coeffField ν m ω y - coeffField ν l ω y) := by
  ext i j
  change (volume G).toReal⁻¹ * ∫ y in G, (coeffField ν m ω y j i - coeffField ν l ω y j i) =
    -((volume G).toReal⁻¹ * ∫ y in G, (coeffField ν m ω y i j - coeffField ν l ω y i j))
  rw [← mul_neg, ← integral_neg]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  have h1 := coeffField_add_swap ν m ω y i j
  have h2 := coeffField_add_swap ν l ω y i j
  change coeffField ν m ω y j i - coeffField ν l ω y j i =
    -(coeffField ν m ω y i j - coeffField ν l ω y i j)
  linarith only [h1, h2]

/-- `a_m - (a_{m'} - a_l)_G` is uniformly elliptic on bounded sets. -/
private theorem rootNear_elliptic {ν : ℝ} (hν : 0 < ν) (m m' l : ℤ) (ω : ℤ → ShellField d)
    (G : Set (Vec d)) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (fun z ↦ coeffField ν m ω z -
      volumeAverageMat G (fun y ↦ coeffField ν m' ω y - coeffField ν l ω y)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have h := (coeffField_isUniformlyElliptic hν m ω hU).add_constant_skew
    (H := -volumeAverageMat G (fun y ↦ coeffField ν m' ω y - coeffField ν l ω y)) (by
      have h := rootNear_average_skew ν m' l ω G
      change Matrix.transpose _ = _
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg h)
  simpa only [← sub_eq_add_neg] using h

private theorem rootNear_family_subset [NeZero d] (V : Window d) (F : Flavor) :
    ∀ k, ∀ Q ∈ V.cubeFamily F k, Q ⊆ V.nbhd (rhoC d + 3) := by
  rintro k _ ⟨x, hx, rfl⟩
  exact (V.rotCube_family_subset hx).trans (V.nbhd_mono (by unfold rhoC; linarith only))

/-- A field of radius zero is constant on `N_{ρ_c+3}(V)`, so `K - (K)_{G_V}` vanishes there. -/
private theorem rootNear_sub_average_of_radius_zero [NeZero d] (V : Window d) (γ : ℝ)
    {K : Vec d → Mat d} (hK : K ∈ V.perturbations γ 0) {z : Vec d}
    (hz : z ∈ V.nbhd (rhoC d + 3)) : K z - volumeAverageMat V.bigCube K = 0 := by
  obtain ⟨hdiff, -, hrad⟩ := hK
  set U := V.nbhd (rhoC d + 3) with hU
  have h3 : ∀ t : ℝ, ENNReal.ofReal ((3 : ℝ) ^ t) ≠ 0 := fun t ↦
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos t)).ne'
  have h3z : ENNReal.ofReal ((3 : ℝ) ^ V.scale) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (zpow_pos three_pos _)).ne'
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, Window.radius, mul_eq_zero, add_eq_zero,
    mul_eq_zero] at hrad
  have hS := ((hrad.resolve_left (h3 _)).1).resolve_left h3z
  have hD : ∀ x ∈ U, fderiv ℝ K x = 0 := by
    intro x hx
    have h0 : matrixDerivativeNorm (fderiv ℝ K x) ≤ 0 := by
      simp only [ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero] at hS
      exact hS x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : matrixOperatorNorm (fderiv ℝ K x v) ≤ 0 :=
      (matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm _ v).trans
        (mul_nonpos_of_nonpos_of_nonneg h0 (vecNorm_nonneg v))
    ext i j
    exact abs_nonpos_iff.1 ((abs_entry_le_matrixOperatorNorm _ i j).trans h1)
  have hconst : ∀ x ∈ U, K x = K z := fun x hx ↦
    (rootNear_isOpen_nbhd V _).is_const_of_fderiv_eq_zero
      (rootNear_convex_nbhd V _).isPreconnected
      (fun y hy ↦ (hdiff y hy).differentiableWithinAt) hD hx hz
  have hG : V.bigCube ⊆ U := V.bigCube_subset.trans (V.nbhd_mono (by linarith only))
  have hGd := rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)
  have hvol : (volume V.bigCube).toReal ≠ 0 := by
    change (volume (rotCube (V.rot : Mat d) V.centre (V.scale + cG d))).toReal ≠ 0
    rw [volume_toReal_rotCube V.rot.2]
    exact (pow_pos (zpow_pos three_pos _) _).ne'
  refine sub_eq_zero.2 (Matrix.ext fun i j ↦ ?_)
  have hGm : MeasurableSet V.bigCube := hGd.1.measurableSet
  have hint : ∫ y in V.bigCube, K y i j = (volume V.bigCube).toReal * K z i j := by
    rw [setIntegral_congr_fun (g := fun _ ↦ K z i j) hGm
      fun y hy ↦ congrFun (congrFun (hconst y (hG hy)) i) j, setIntegral_const, measureReal_def,
      smul_eq_mul]
  change K z i j = (volume V.bigCube).toReal⁻¹ * ∫ y in V.bigCube, K y i j
  rw [hint, inv_mul_cancel_left₀ hvol]

/-- `𝔈^{◇,s}_V(0) = ℰ^{◇,s}_V(a_{c^◇_V} - H^◇_V, σ̄_c)` (`07:227`). -/
theorem canonicalError_zero_radius [NeZero d] {ν : ℝ} (hν : 0 < ν) (γ : ℝ) {σbar : ℤ → ℝ}
    (V : Window d) (hσ : 0 < σbar V.scale) (cV : ℤ) (F : Flavor) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) (ω : ℤ → ShellField d) :
    canonicalError ν γ σbar V cV F s 0 ω =
      ENNReal.ofReal (V.error F s (canonicalField ν V cV F ω) (σbar V.scale)) := by
  have hell : IsUniformlyElliptic (V.nbhd (rhoC d + 3)) (canonicalField ν V cV F ω) :=
    rootNear_elliptic hν _ _ _ ω _ (rootNear_isBounded_nbhd V _)
  rw [(V.ofReal_error F hs hs' hell (rootNear_family_subset V F) hσ).2, canonicalError]
  refine congrArg (· ^ (1 / 2 : ℝ)) (congrArg _ (tsum_congr fun n ↦ congrArg _ ?_))
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  set l := F.top V.scale - (n : ℤ)
  have hQ : rotCube (V.rot : Mat d) x l ⊆ V.nbhd (rhoC d + 3) :=
    rootNear_family_subset V F l _ ⟨x, hx, rfl⟩
  have hJ : ∀ K ∈ V.perturbations γ 0,
      coarseJ (rotCube (V.rot : Mat d) x l)
          (fun z ↦ canonicalField ν V cV F ω z + (K z - volumeAverageMat V.bigCube K))
          (σbar V.scale) =
        coarseJ (rotCube (V.rot : Mat d) x l) (canonicalField ν V cV F ω) (σbar V.scale) := by
    intro K hK
    refine coarseJ_congr_ae ?_ _
    filter_upwards [ae_restrict_mem (rotCube_isDomain V.rot.2 x l).1.measurableSet] with z hz
    rw [rootNear_sub_average_of_radius_zero V γ hK (hQ hz), add_zero]
  have h0 : (fun _ ↦ 0 : Vec d → Mat d) ∈ V.perturbations γ 0 :=
    ⟨fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ by simp [matTranspose],
      (rootNear_radius_const V γ 0).le.trans zero_le⟩
  refine le_antisymm (iSup₂_le fun K hK ↦ (congrArg ENNReal.ofReal (hJ K hK)).le) ?_
  exact le_iSup₂_of_le _ h0 (congrArg ENNReal.ofReal (hJ _ h0)).ge

/-- **`l.root.near`, the estimate** (`07:261-263`): with
`θ = σ̄_c^{-1} |H - (k_L - k_c)_{G_V}|`, `B = σ̄_c^{-1} 3^{γc} r_V(k_L - k_{c_V})` and
`E = 𝔈^{◇,s}_V(0)`, for `◇ ∈ {pl, +}`, `s ∈ {1/32, s₀}` and `|σ/σ̄_c - 1| ≤ ϑ ≤ 1/4`,
`ℰ^{◇,s}_V(a_L - H, σ) ≤ C(1+θ)(1+B+E)²(B+E) + C(θ+ϑ)`; the series of `ℰ^{◇,s}_V` converges
and `B`, `E` are finite. -/
theorem root_near_error (d : ℕ) (hd : 2 ≤ d) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ν γ : ℝ, 0 < ν → ∀ (σbar : ℤ → ℝ) (V : Window d), 0 < σbar V.scale →
      ∀ (cV : ℤ) (F : Flavor), F ≠ .cor → ∀ s : ℝ, s = 1 / 32 ∨ s = s₀ →
      ∀ (L : ℤ) (ω : ℤ → ShellField d) (H : Mat d), matTranspose H = -H →
      ∀ σ ϑ : ℝ, 0 < σ → |σ / σbar V.scale - 1| ≤ ϑ → ϑ ≤ 1 / 4 →
      let b : CoeffField d := fun y ↦ coeffField ν L ω y - H
      let θ : ℝ := (σbar V.scale)⁻¹ * matrixOperatorNorm
        (H - volumeAverageMat V.bigCube
          (fun y ↦ coeffField ν L ω y - coeffField ν V.scale ω y))
      let B : ℝ≥0∞ := ENNReal.ofReal ((σbar V.scale)⁻¹ * (3 : ℝ) ^ (γ * (V.scale : ℝ))) *
        V.radius γ (fun y ↦ coeffField ν L ω y - coeffField ν cV ω y)
      let E : ℝ≥0∞ := canonicalError ν γ σbar V cV F s 0 ω
      Summable (fun k ↦ V.errorWeight F s k *
          sSup ((fun Q ↦ coarseJ Q b σ) '' V.cubeFamily F k)) ∧
        B ≠ ∞ ∧ E ≠ ∞ ∧
        ENNReal.ofReal (V.error F s b σ) ≤
          ENNReal.ofReal (C * (1 + θ)) * (1 + B + E) ^ 2 * (B + E) +
            ENNReal.ofReal (C * (θ + ϑ)) := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨C₁, hC₁, hsmooth⟩ :=
    familyError_add_smooth_skew_le hd ((2 * (rhoC d + 3) + 1) * Real.sqrt d)
  set C : ℝ := max (3 * C₁ / s₀) 4 with hC
  have hC4 : 4 ≤ C := le_max_right _ _
  refine ⟨C, le_trans (by norm_num) hC4, ?_⟩
  intro ν γ hν σbar V hσbar cV F hF s hs L ω H hH σ ϑ hσ hϑ hϑ' b θ B E
  have hss₀ : s₀ ≤ s := hs.elim (fun h ↦ h ▸ hs₀') fun h ↦ h.ge
  have hs0 : 0 < s := hs₀.trans_le hss₀
  have hs32 : s ≤ 1 / 32 := hs.elim (fun h ↦ h.le) fun h ↦ h ▸ hs₀'
  set U := V.nbhd (rhoC d + 3) with hU
  have hUb : Bornology.IsBounded U := rootNear_isBounded_nbhd V _
  set A := V.cubeFamily F
  set w := V.errorWeight F s
  have hA : IsWeightedFamily A w := V.isWeightedFamily F hs0 hs32
  have hsub : ∀ k, ∀ Q ∈ A k, Q ⊆ U := rootNear_family_subset V F
  set K : Vec d → Mat d := fun y ↦ coeffField ν L ω y - coeffField ν cV ω y with hKdef
  have hK : IsSkewW2Infty U K :=
    rootNear_isSkewW2Infty ν L cV ω (rootNear_convex_nbhd V _) hUb
  set a₀ : CoeffField d := canonicalField ν V cV F ω with ha₀def
  have ha₀ : IsUniformlyElliptic U a₀ := rootNear_elliptic hν _ _ _ ω _ hUb
  set A₁ : Mat d := volumeAverageMat V.bigCube
    (fun y ↦ coeffField ν L ω y - coeffField ν V.scale ω y) with hA₁
  set a₁ : CoeffField d := fun y ↦ a₀ y + (K y - volumeAverageMat V.bigCube K) with ha₁def
  have hcont : ∀ m, Continuous fun y ↦ (coeffField ν m ω y : Mat d) := fun m ↦
    continuous_coeffField ν m ω
  have havg : volumeAverageMat V.bigCube K = A₁ - volumeAverageMat V.bigCube
      (fun y ↦ coeffField ν cV ω y - coeffField ν V.scale ω y) := by
    rw [hA₁, hKdef, rootNear_average_sub V (hcont L) (hcont cV),
      rootNear_average_sub V (hcont L) (hcont V.scale),
      rootNear_average_sub V (hcont cV) (hcont V.scale), sub_sub_sub_cancel_right]
  have hcut : F.cutoff V.scale cV = cV := by
    cases F <;> first | rfl | exact absurd rfl hF
  have ha₁eq : a₁ = fun y ↦ coeffField ν L ω y - A₁ := by
    funext y
    change (coeffField ν (F.cutoff V.scale cV) ω y - volumeAverageMat V.bigCube
          (fun z ↦ coeffField ν (F.cutoff V.scale cV) ω z - coeffField ν V.scale ω z)) +
        (K y - volumeAverageMat V.bigCube K) = coeffField ν L ω y - A₁
    rw [hcut, havg]
    simp only [hKdef]
    abel
  have ha₁ : IsUniformlyElliptic U a₁ := ha₁eq ▸ rootNear_elliptic hν _ _ _ ω _ hUb
  have hb : (fun y ↦ a₁ y + (A₁ - H)) = b := by
    funext y
    simp only [ha₁eq, b]
    abel
  have hbell : IsUniformlyElliptic U b := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    have h := (coeffField_isUniformlyElliptic hν L ω hUb).add_constant_skew (H := -H) (by
      change Matrix.transpose (-H) = - -H
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg hH)
    simpa only [← sub_eq_add_neg] using h
  have hH' : matTranspose (A₁ - H) = -(A₁ - H) := by
    have h1 : Matrix.transpose A₁ = -A₁ := rootNear_average_skew ν L V.scale ω V.bigCube
    have h2 : Matrix.transpose H = -H := hH
    change Matrix.transpose (A₁ - H) = _
    rw [Matrix.transpose_sub, h1, h2]
    abel
  -- the smooth perturbation
  have hGd := rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)
  have hGvol : 0 < (volume V.bigCube).toReal := by
    change 0 < (volume (rotCube (V.rot : Mat d) V.centre (V.scale + cG d))).toReal
    rw [volume_toReal_rotCube V.rot.2]
    exact pow_pos (zpow_pos three_pos _) _
  have h1 := (hsmooth (l := V.scale) (s := s) hs0 hs32 hσbar (rootNear_isOpen_nbhd V _) hUb
    (rootNear_convex_nbhd V _)
    (fun y hy z hz ↦ rootNear_vecNorm_sub_le_of_mem_nbhd V hy hz) (G := V.bigCube)
    hGd.1.measurableSet hGvol (V.bigCube_subset.trans (V.nbhd_mono (by linarith only)))
    hA (V.isSubdivisionClosed hF)
    (fun k hk ↦ Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem
      fun x hx ↦ not_le.2 hk ((Window.le_top_of_mem_family hx).trans (V.top_le F))))
    (fun k ⟨_, x, hx, _⟩ ↦ ite_eq_left (Window.le_top_of_mem_family hx))
    hsub ha₀ hK).2
  -- the constant perturbation and the change of comparator
  have h2 := familyError_add_constant_skew ha₁ hA hsub hH' hσbar hσ hϑ hϑ'
  rw [hb] at h2
  have hθ : (σbar V.scale)⁻¹ * matrixOperatorNorm (A₁ - H) = θ := by
    have : matrixOperatorNorm (A₁ - H) = matrixOperatorNorm (H - A₁) := by
      unfold matrixOperatorNorm
      rw [← neg_sub H A₁, map_neg, norm_neg]
    rw [this]
  rw [hθ] at h2
  have hθ0 : 0 ≤ θ := mul_nonneg (inv_nonneg.2 hσbar.le) (matrixOperatorNorm_nonneg _)
  have hϑ0 : 0 ≤ ϑ := (abs_nonneg _).trans hϑ
  -- the size and the canonical error
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rootNear_radius_ne_top V γ hK)
  have hEeq : E = ENNReal.ofReal (V.error F s a₀ (σbar V.scale)) :=
    canonicalError_zero_radius hν γ V hσbar cV F hs0 hs32 ω
  refine ⟨perturb_familyError_summable hbell hA hsub hσ, hB, hEeq ▸ ENNReal.ofReal_ne_top, ?_⟩
  set e := V.error F s a₀ (σbar V.scale) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set β := B.toReal with hβ
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hsize : (skewSize (σbar V.scale) V.scale U K).toReal ≤ β :=
    ENNReal.toReal_mono hB (rootNear_skewSize_le V γ hσbar K)
  set P : ℝ := (1 + e + β) ^ 2 * (e + β) with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) (add_nonneg he0 hβ0)
  have hE₁ : familyError A w a₁ (σbar V.scale) ≤ C₁ / s₀ * P := by
    refine h1.trans ?_
    set β' := (skewSize (σbar V.scale) V.scale U K).toReal
    have hβ' : 0 ≤ β' := ENNReal.toReal_nonneg
    change C₁ * s⁻¹ * (1 + e + β') ^ 2 * (e + β') ≤ _
    have hmono : (1 + e + β') ^ 2 * (e + β') ≤ P :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hsize) 2)
        (add_le_add le_rfl hsize) (add_nonneg he0 hβ') (sq_nonneg _)
    rw [mul_assoc, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hs₀ hss₀) hC₁.le) hmono
      (mul_nonneg (sq_nonneg _) (add_nonneg he0 hβ')) (mul_nonneg hC₁.le (inv_nonneg.2 hs₀.le))
  have h5 : Real.sqrt 5 ≤ 9 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hw : Real.sqrt (∑' k, w k) ≤ 3 / 2 :=
    (Real.sqrt_le_left (by norm_num)).2
      ((V.errorWeight_summable F hs0 hs32).2.2.trans (by norm_num))
  have hreal : V.error F s b σ ≤ C * (1 + θ) * P + C * (θ + ϑ) := by
    refine h2.trans (add_le_add ?_ ?_)
    · have h3 : Real.sqrt 5 * familyError A w a₁ (σbar V.scale) ≤ 3 * (C₁ / s₀ * P) :=
        mul_le_mul (h5.trans (by norm_num)) hE₁ (Real.sqrt_nonneg _) (by norm_num)
      have h4 : 3 * (C₁ / s₀ * P) ≤ C * P := by
        rw [← mul_assoc, mul_div_assoc']
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      refine le_of_eq_of_le (by ring :
        _ = (1 + θ) * (Real.sqrt 5 * familyError A w a₁ (σbar V.scale))) ?_
      exact (mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith only [hθ0])).trans_eq (by ring)
    · have h3 : Real.sqrt 5 * θ + 2 * ϑ ≤ 9 / 4 * θ + 2 * ϑ :=
        add_le_add (mul_le_mul_of_nonneg_right h5 hθ0) le_rfl
      refine (mul_le_mul hw h3 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hθ0)
        (mul_nonneg zero_le_two hϑ0)) (by norm_num)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hC4 (add_nonneg hθ0 hϑ0))
      linarith only [hθ0, hϑ0]
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC4
  have hBβ : B = ENNReal.ofReal β := (ENNReal.ofReal_toReal hB).symm
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  have h1θ : 0 ≤ C * (1 + θ) := mul_nonneg hC0 (by linarith only [hθ0])
  rw [hBβ, hEeq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hβ0,
    ← ENNReal.ofReal_add (add_nonneg zero_le_one hβ0) he0, ← ENNReal.ofReal_add hβ0 he0,
    ← ENNReal.ofReal_pow (add_nonneg (add_nonneg zero_le_one hβ0) he0),
    ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul (mul_nonneg h1θ (sq_nonneg _)),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h1θ (sq_nonneg _)) (add_nonneg hβ0 he0))
      (mul_nonneg hC0 (add_nonneg hθ0 hϑ0))]
  exact congrArg _ (by rw [hP]; ring)

/-- **`l.root.near`, the size** (`07:261-264`): `B = σ̄_c^{-1} 3^{γc} r_V(k_L - k_{c_V})` is
`𝒰_V`-measurable, `B ≤ 2 c_*^{-1/2} √γ r_V(k_L - k_{c_V})` and `‖B‖_{L^m} ≤ C √(mγ)` for
`m ≥ 1`, when `c_V, L ≥ c`. -/
theorem root_near_size (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
      ∀ (V : Window d) (cV L : ℤ), V.scale ≤ cV → V.scale ≤ L →
      let r : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
        V.radius M.gamma (fun y ↦ coeffField M.nu L ω y - coeffField M.nu cV ω y)
      let B : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
        ENNReal.ofReal ((Annealed.sigmaBar M V.scale : ℝ)⁻¹ *
          (3 : ℝ) ^ (M.gamma * (V.scale : ℝ))) * r ω
      Measurable[outsideSigma M V] B ∧
        (∀ ω, B ω ≤
          ENNReal.ofReal (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt M.gamma) * r ω) ∧
        ∀ m : ℝ, 1 ≤ m → eLpNorm B (ENNReal.ofReal m) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (m * M.gamma)) := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨_, γ₀, -, hγ₀, hsigma⟩ := sigmaBar_root_bounds d hc
  obtain ⟨Cr, hCr, hmom⟩ := rootNear_eLpNorm_radius_le d
  set A : ℝ := 2 * (Real.sqrt cstar)⁻¹ with hA
  have hA0 : 0 ≤ A := mul_nonneg zero_le_two (inv_nonneg.2 (Real.sqrt_nonneg _))
  refine ⟨max (A * Cr) 1, γ₀, le_max_right _ _, hγ₀, fun M hM hγ V cV L hcV hL ↦ ?_⟩
  intro r B
  have hrm : Measurable[outsideSigma M V] r :=
    rootNear_measurable_radius M V M.gamma M.nu hL hcV
  have hBm : Measurable[outsideSigma M V] B := hrm.const_mul _
  have hle : ∀ ω, B ω ≤ ENNReal.ofReal (A * Real.sqrt M.gamma) * r ω := fun ω ↦
    mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hsigma M hM hγ V.scale V.scale le_rfl).1) _
  refine ⟨hBm, hle, fun m hm ↦ ?_⟩
  obtain ⟨hrae, hr⟩ := hmom M V M.nu L cV hL hcV m hm
  have hBae : AEStronglyMeasurable B M.P.toMeasure :=
    (hrae.aemeasurable.const_mul _).aestronglyMeasurable
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := r) _ hBae
    (Filter.Eventually.of_forall hle)).trans ?_
  refine (mul_le_mul_right hr _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hA0 (Real.sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.sqrt_mul (zero_le_one.trans hm)]
  refine le_of_eq_of_le (by ring : _ = A * Cr * (Real.sqrt m * Real.sqrt M.gamma)) ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end AnomalousScaling.Root
