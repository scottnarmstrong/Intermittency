module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.RegAB.Skew
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Weighted.TransferB.Fields

/-! # Cutoffs on a cube and the errors at the cutoff `0` (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, the conditions (S1), (S2) and (T2). The tests
of a cell are made on a copy of the environment which has the same cutoff fields, up to a top scale, on
a region of space. The errors at the cutoff `0` are small if those at the matching cutoffs and the
sizes of two bands of shells, below and above the top scale, are small. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- The cutoff fields of two environments agree on `U` up to the scale `L`. -/
@[expose] def CutoffsAgree (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) (ω ω' : ℤ → ShellField d) : Prop :=
  ∀ j ≤ L, Set.EqOn (coeffField M.nu j ω) (coeffField M.nu j ω') U

/-- Agreement on a set gives agreement on its subsets. -/
theorem CutoffsAgree.mono {M : ABKModel d} {L : ℤ} {U V : Set (Vec d)} {ω ω' : ℤ → ShellField d}
    (h : CutoffsAgree M L U ω ω') (hV : V ⊆ U) : CutoffsAgree M L V ω ω' :=
  fun j hj ↦ (h j hj).mono hV

/-- The bands of shells below the top scale agree where the cutoff fields do. -/
theorem CutoffsAgree.shellBand {M : ABKModel d} {L : ℤ} {U : Set (Vec d)} {ω ω' : ℤ → ShellField d}
    (h : CutoffsAgree M L U ω ω') {i j : ℤ} (hi : i ≤ L) (hj : j ≤ L) :
    Set.EqOn (shellBand ω i j) (shellBand ω' i j) U := fun x hx ↦ by
  have h₁ := coeffField_eq_add_shellBand M.nu ω i j x
  have h₂ := coeffField_eq_add_shellBand M.nu ω' i j x
  rw [h i hi hx, h j hj hx, h₂] at h₁
  exact (add_left_cancel h₁).symm

/-- The size of a skew field on an open set depends on its values there only. -/
theorem skewSize_congr_on {σ : ℝ} {l : ℤ} {U : Set (Vec d)} (hU : IsOpen U) {K K' : Vec d → Mat d}
    (h : Set.EqOn K K' U) : skewSize σ l U K = skewSize σ l U K' := by
  have h₁ (x : Vec d) (hx : x ∈ U) : fderiv ℝ K x = fderiv ℝ K' x :=
    (h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  have h₂ (x : Vec d) (hx : x ∈ U) : fderiv ℝ (fderiv ℝ K) x = fderiv ℝ (fderiv ℝ K') x :=
    (Set.EqOn.eventuallyEq_of_mem (s := U) (fun y hy ↦ h₁ y hy) (hU.mem_nhds hx)).fderiv_eq
  have e₁ : essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K x)))
        (volume.restrict U) =
      essSup (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (fderiv ℝ K' x)))
        (volume.restrict U) :=
    essSup_congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦ by simp only [h₁ x hx])
  have e₂ : essSup (fun x ↦ ENNReal.ofReal
          (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)))
        (volume.restrict U) =
      essSup (fun x ↦ ENNReal.ofReal
          (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K') x)))
        (volume.restrict U) :=
    essSup_congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦
      congrArg (fun D ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm D)) (h₂ x hx))
  rw [skewSize, skewSize, e₁, e₂]

/-- The homogenization error of a cube depends on the values of the field there only. -/
theorem homogErrorS_congr_on [NeZero d] {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) {x : Vec d} {l : ℤ}
    {a b : CoeffField d} (ha : IsUniformlyElliptic (cube x l) a) (hb : IsUniformlyElliptic (cube x l) b)
    (h : Set.EqOn a b (cube x l)) : homogErrorS s 1 x l a σ = homogErrorS s 1 x l b σ := by
  rw [← compare_rotCube_one] at ha hb h
  have h₁ := hasSum_homogErrorS_sq (one_mem _) ha hs hσ
  have h₂ := hasSum_homogErrorS_sq (one_mem _) hb hs hσ
  have hJ (n : ℕ) : (fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 x l (l - n) =
      (fun Q ↦ coarseJ Q b σ) '' triadicSubcubes 1 x l (l - n) := by
    refine Set.image_congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact coarseJ_congr_ae (ae_restrict_of_forall_mem (rotCube_isDomain (one_mem _) _ _).1.measurableSet
      fun y hy ↦ h (perturb_subcube_subset 1 x (by omega) hz hy)) σ
  simp only [hJ] at h₁
  exact (sq_eq_sq₀ (homogErrorS_nonneg hs ..) (homogErrorS_nonneg hs ..)).1 (h₁.unique h₂)

/-- The band `k_j - k_i` is a skew field with Lipschitz derivatives on a cube. -/
theorem isSkewW2Infty_shellBand (ω : ℤ → ShellField d) (i j : ℤ) (x : Vec d) (l : ℤ) :
    IsSkewW2Infty (cube x l) (shellBand ω i j) := by
  have hx := compare_cube_domain x l
  have h := Root.rootNear_isSkewW2Infty 0 j i ω hx.1.convex hx.1.isBoundedDomain.isBounded
  rwa [show (fun x ↦ coeffField 0 j ω x - coeffField 0 i ω x) = shellBand ω i j from
    funext fun y ↦ by rw [coeffField_eq_add_shellBand 0 ω i j y, add_sub_cancel_left]] at h

/-- The size `3^{γ L} q` of a field at the scale `L` on a set gives the size `3^{γ l} q` at a smaller scale `l` on
its subsets. -/
theorem skewSize_descend {γ q : ℝ} (hγ : γ ≤ 1) (hq : 0 ≤ q) {l L : ℤ} (hl : l ≤ L) {U W : Set (Vec d)}
    (hU : U ⊆ W) {K : Vec d → Mat d} (h : skewSize 1 L W K ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * q)) :
    skewSize 1 l U K ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * l) * q) := by
  refine (regSkewSize_le_of_subset one_pos one_pos hU hl).trans ((mul_le_mul_right h _).trans ?_)
  rw [div_one, one_mul, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq)
  rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hl' : (l : ℝ) ≤ L := by exact_mod_cast hl
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hl')]

private theorem integrableOn_shellBand (ω : ℤ → ShellField d) (i j : ℤ) (x : Vec d) (l : ℤ) (a b : Fin d) :
    IntegrableOn (fun y ↦ shellBand ω i j y a b) (cube x l) :=
  ((contDiff_shellBand ω i j a b).continuous.continuousOn.integrableOn_compact
    (cube_isDomain x l).2.1.isCompact_closure).mono_set subset_closure

/-- With the constant of (5.2) of the Anomalous Scaling paper, the size of a band at its own scale. -/
private theorem ofReal_size_le {σ q A s t : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) (h : σ⁻¹ * t ≤ A * s)
    {S : ℝ≥0∞} (hS : S ≤ ENNReal.ofReal (t * q)) : ENNReal.ofReal σ⁻¹ * S ≤ ENNReal.ofReal (A * (s * q)) := by
  refine (mul_le_mul_right hS _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right h hq
  linarith only [this]

/-- A skew size with the constant `σ` in terms of the one with the constant `1`. -/
theorem skewSize_eq_inv_mul {σ : ℝ} (l : ℤ) (U : Set (Vec d)) (K : Vec d → Mat d) :
    skewSize σ l U K = ENNReal.ofReal σ⁻¹ * skewSize 1 l U K := by
  rw [skewSize, skewSize, inv_one, ENNReal.ofReal_one, one_mul]

/-- **The size of a band in the units of the diffusivity.** For the shell law, a band of size at most
`3^{γ l} γ^{-3/8}` at the scale `l` has size at most `C γ^{1/8}` relative to `σ̄_l`. -/
theorem exists_band_size_le (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (l : ℤ) (U : Set (Vec d)) (K : Vec d → Mat d),
        skewSize 1 l U K ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * l) * γ ^ (-(3 / 8) : ℝ)) →
        skewSize (sigmaBar M l) l U K ≤ ENNReal.ofReal (C * γ ^ (1 / 8 : ℝ)) := by
  obtain ⟨_, _, H⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, H⟩ := H cstar hcstar
  refine ⟨3 / 2 * cstar ^ (-(1 / 2 : ℝ)), γ₀, by positivity, hγ₀.1, hγ₀.2, fun γ M hM hγ l U K hK ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  rw [skewSize_eq_inv_mul]
  refine (ofReal_size_le (Annealed.sigmaBar M l).2 (by positivity)
    ((H γ M hM).2 hγ l l le_rfl).2.2 hK).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0]
  norm_num

/-- **The error at the cutoff `0`.** It is small if the error at the matching cutoff is small and the two
bands of shells, up to `L` on the cube and from `L` on a larger set, have the sizes `3^{γ r} γ^{-3/8}` and
`3^{γ L} γ^{-3/8}`. -/
theorem exists_cubeError_zero_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε : ℝ} (hcstar : 0 < cstar)
    (hε : 0 < ε) :
    ∃ ε' γ₀ : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (ω : ℤ → ShellField d) (x : Vec d) {r L : ℤ}, r ≤ L → L ≤ 0 →
      homogErrorS (1 / 32) 1 x r (coeffField M.nu r ω) (sigmaBar M r) ≤ ε' →
      skewSize 1 r (cube x r) (shellBand ω r L) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * r) * γ ^ (-(3 / 8) : ℝ)) →
      skewSize 1 L (cube x r) (shellBand ω L 0) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * γ ^ (-(3 / 8) : ℝ)) →
      cubeError M 0 x r (1 / 32) ω ≤ ε := by
  obtain ⟨C, hC, Hadd⟩ := exists_regularity_centeredError_add_skew d hd
  obtain ⟨A, γ₁, hA, hγ₁, hγ₁4, Hsize⟩ := exists_band_size_le d hcstar
  obtain ⟨_, _, H⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₂, hγ₂, H⟩ := H cstar hcstar
  have hC0 : 0 < C := by linarith
  let ρ := min ε 1
  have hρ : 0 < ρ := lt_min hε one_pos
  let t := min C⁻¹ (ρ / (12 * C))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨ρ / 12, min γ₁ (min γ₂ ((t / A) ^ (8 : ℕ))), by positivity, ?_,
    lt_min hγ₁ (lt_min hγ₂.1 (by positivity)), ?_⟩
  · linarith only [hρ, min_le_left ε 1]
  intro γ M hM hγ ω x r L hrL hL he hband hupper
  simp only [le_min_iff] at hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.1.trans (hγ₁4.trans (by norm_num))
  have hsmall : A * γ ^ (1 / 8 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow hγ0.le hγ.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    refine (mul_le_mul_of_nonneg_left (by simpa only [one_div] using h) hA.le).trans_eq (mul_div_cancel₀ _ hA.ne')
  have htC : t ≤ C⁻¹ := min_le_left _ _
  have hCt : C * t ≤ ρ / 12 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le).trans_eq ?_
    field_simp
  have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hσ (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hsub : rotCube (1 : Mat d) x r ⊆ cube x r := (compare_rotCube_one x r).le
  have hell (j : ℤ) : IsUniformlyElliptic (rotCube (1 : Mat d) x r) (coeffField M.nu j ω) :=
    compare_rotCube_one x r ▸ coeffField_isUniformlyElliptic M.nu_pos j ω (cube_isDomain x r).2.1
  have hE0 (a : CoeffField d) : 0 ≤ homogErrorS (1 / 32) 1 x r a (sigmaBar M r) :=
    homogErrorS_nonneg (by norm_num) ..
  -- the band up to `L`
  have h₁ := Hadd (one_mem _) hsub le_rfl (hell r) (isSkewW2Infty_shellBand ω r L x r) (hσ r) (hσ r) hγ1
    (by simp only [sub_self, mul_zero, Real.rpow_zero, mul_one]; linarith only [hσ r]) ht.le htC
    ((Hsize γ M hM hγ.1 r _ _ hband).trans (ENNReal.ofReal_le_ofReal hsmall))
    (he.trans (by linarith only [hρ1]))
  have hfield (i j : ℤ) (y : Vec d) : coeffField M.nu j ω y = coeffField M.nu i ω y + shellBand ω i j y :=
    coeffField_eq_add_shellBand M.nu ω i j y
  let H₁ := volumeAverageMat (rotCube (1 : Mat d) x r) (shellBand ω r L)
  let H₂ := volumeAverageMat (rotCube (1 : Mat d) x r) (shellBand ω L 0)
  have hmid : (fun y ↦ coeffField M.nu r ω y + (shellBand ω r L y - H₁)) =
      fun y ↦ coeffField M.nu L ω y - H₁ := funext fun y ↦ by rw [hfield r L, add_sub_assoc]
  change homogErrorS _ _ _ _ (fun y ↦ coeffField M.nu r ω y + (shellBand ω r L y - H₁)) _ ≤ _ at h₁
  rw [hmid] at h₁
  have hle₁ : homogErrorS (1 / 32) 1 x r (fun y ↦ coeffField M.nu L ω y - H₁) (sigmaBar M r) ≤ ρ / 4 := by
    have := mul_le_mul hs3 he (hE0 _) (by norm_num)
    linarith only [h₁, this, hCt]
  -- the band above `L`
  have hH₁ : matTranspose H₁ = -H₁ := matTranspose_volumeAverageMat_of_skew
    (rotCube_isDomain (one_mem _) x r).1.measurableSet fun y _ ↦ matTranspose_shellBand ω r L y
  have hneg : matTranspose (-H₁) = -(-H₁) := (Matrix.transpose_neg H₁).trans (congrArg Neg.neg hH₁)
  have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) x r)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) x r).2.1.measure_lt_top.ne
  have hell₁ : IsUniformlyElliptic (rotCube (1 : Mat d) x r) fun y ↦ coeffField M.nu L ω y - H₁ := by
    simpa only [sub_eq_add_neg] using (hell L).add_constant_skew hneg
  have h₂ := Hadd (one_mem _) hsub hrL hell₁
    (isSkewW2Infty_shellBand ω L 0 x r) (hσ r) (hσ L) hγ1
    ((H γ M hM).2 hγ.2.1 r L hrL).2.1 ht.le htC
    ((Hsize γ M hM hγ.1 L _ _ hupper).trans (ENNReal.ofReal_le_ofReal hsmall))
    (hle₁.trans (by linarith only [hρ1]))
  have hH : Root.rootCutoffShift M.nu 1 x r 0 ω = H₁ + H₂ := by
    rw [Root.rootCutoffShift, ite_eq_left (hrL.trans hL)]
    ext a b
    change volumeAverage _ _ = volumeAverage _ _ + volumeAverage _ _
    rw [compare_rotCube_one, ← volumeAverage_add (integrableOn_shellBand ω r L x r a b)
      (integrableOn_shellBand ω L 0 x r a b)]
    refine congrArg _ (funext fun y ↦ ?_)
    change (coeffField M.nu 0 ω y - coeffField M.nu r ω y) a b = shellBand ω r L y a b + shellBand ω L 0 y a b
    rw [hfield L 0, hfield r L, add_assoc, add_sub_cancel_left, Matrix.add_apply]
  have hlast : (fun y ↦ coeffField M.nu L ω y - H₁ + (shellBand ω L 0 y - H₂)) =
      fun y ↦ coeffField M.nu 0 ω y - Root.rootCutoffShift M.nu 1 x r 0 ω := funext fun y ↦ by
    rw [hH, hfield L 0]
    abel
  change homogErrorS _ _ _ _ (fun y ↦ coeffField M.nu L ω y - H₁ + (shellBand ω L 0 y - H₂)) _ ≤ _ at h₂
  rw [hlast] at h₂
  have := mul_le_mul hs3 hle₁ (hE0 _) (by norm_num)
  exact h₂.trans (by linarith only [this, hCt, hρ, min_le_left ε 1])

end ScalarMultifractal.Viscous
