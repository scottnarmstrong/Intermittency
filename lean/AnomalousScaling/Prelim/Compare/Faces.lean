module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.Compare.FaceDecay
import AnomalousScaling.Prelim.Compare.FaceEnergy
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryLaneWindows
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest

/-!
# Comparison at a face

**`l.pre.compare`(b)** (`05:397–403`): excess decay and the energy bound on `U_j = (y + □_j) ∩ D`
for an `a`-harmonic `u ∈ ℓ_ξ + H¹₀(D)`, where `D` is a cube of scale at least `n + 1` and `y ∈ D`.
The proofs are in coordinates centred at `D`; here one translates.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem face_window_translate (xD y : Vec d) (j m : ℤ) :
    truncatedWindow (y - xD) m j = (fun p ↦ p + xD) ⁻¹' (cube y j ∩ cube xD m) := by
  ext p
  change p ∈ cube (y - xD) j ∩ openCubeSet (originCube d m) ↔
    p + xD ∈ cube y j ∧ p + xD ∈ cube xD m
  have h1 : ∀ i, p i + xD i - y i = p i - (y i - xD i) := fun i ↦ by ring
  simp only [Set.mem_inter_iff, compare_mem_cube, compare_mem_originCube, Pi.add_apply,
    Pi.sub_apply, h1, add_sub_cancel_right]

/-- Averages over `U_j` are translation invariant. -/
private theorem face_average_translate (xD y : Vec d) (j m : ℤ) (f : Vec d → ℝ) :
    volumeAverage (truncatedWindow (y - xD) m j) (fun p ↦ f (p + xD)) =
      volumeAverage (cube y j ∩ cube xD m) f := by
  have hmp := measurePreserving_add_right (volume : Measure (Vec d)) xD
  have hemb : MeasurableEmbedding fun p : Vec d ↦ p + xD := measurableEmbedding_addRight xD
  unfold volumeAverage
  rw [face_window_translate, (hmp.restrict_preimage_emb hemb _).integral_comp hemb,
    hmp.measure_preimage_emb hemb]

/-- Excess and distance to affine functions are insensitive to translation and to additive
constants. -/
private theorem face_excess_translate [NeZero d] (xD y : Vec d) (j m : ℤ) (u u' : Vec d → ℝ)
    (κ : ℝ) (h : ∀ᵐ p ∂volume.restrict (truncatedWindow (y - xD) m j), u' p = u (p + xD) - κ) :
    (∀ (c : ℝ) (g : Vec d), affineDistOn (truncatedWindow (y - xD) m j) u' c g =
        affineDistOn (cube y j ∩ cube xD m) u (c + κ - vecDot g xD) g) ∧
      affineExcessRaw (truncatedWindow (y - xD) m j) u' =
        affineExcessRaw (cube y j ∩ cube xD m) u ∧
      affineExcess (truncatedWindow (y - xD) m j) u' =
        affineExcess (cube y j ∩ cube xD m) u := by
  have hdist : ∀ (c : ℝ) (g : Vec d), affineDistOn (truncatedWindow (y - xD) m j) u' c g =
      affineDistOn (cube y j ∩ cube xD m) u (c + κ - vecDot g xD) g := fun c g ↦ by
    unfold affineDistOn normalizedL2On
    rw [← face_average_translate xD y j m]
    unfold volumeAverage
    refine congrArg (fun I ↦ Real.sqrt (_ * I)) (integral_congr_ae ?_)
    filter_upwards [h] with p hp
    have e : vecDot g (p + xD) = vecDot g p + vecDot g xD := dotProduct_add g p xD
    simp only [hp, affineEval, e]
    ring
  have hraw : affineExcessRaw (truncatedWindow (y - xD) m j) u' =
      affineExcessRaw (cube y j ∩ cube xD m) u := by
    refine congrArg sInf (Set.ext fun t ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨c, g⟩, rfl⟩
      exact ⟨(c + κ - vecDot g xD, g), (hdist c g).symm⟩
    · rintro ⟨⟨c, g⟩, rfl⟩
      refine ⟨(c - κ + vecDot g xD, g), ?_⟩
      change affineDistOn (truncatedWindow (y - xD) m j) u' (c - κ + vecDot g xD) g =
        affineDistOn (cube y j ∩ cube xD m) u c g
      rw [hdist]
      congr 1
      ring
  refine ⟨hdist, hraw, ?_⟩
  have hvol : (volume (truncatedWindow (y - xD) m j)).toReal =
      (volume (cube y j ∩ cube xD m)).toReal := by
    rw [face_window_translate,
      (measurePreserving_add_right (volume : Measure (Vec d)) xD).measure_preimage_emb
        (measurableEmbedding_addRight xD)]
  unfold affineExcess
  rw [hraw, hvol]

/-- **`l.pre.compare` (b)**, faces: with `U_j = (y + □_j) ∩ D` and `ℰ = ℰ_{s/8}(y + □_n)`, if
`ℰ ≤ C⁻¹ s⁴` then both displays of `05:399–403` hold, for every `k ≥ k₀`. -/
theorem exists_compare_faces (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (C : ℝ) (k0 : ℕ), 0 < C ∧ 4 ≤ k0 ∧ ∀ (xD y : Vec d) (m n : ℤ), n + 1 ≤ m →
      y ∈ cube xD m →
      ∀ a : CoeffField d, IsUniformlyElliptic (cube y n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube y n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      ∀ (ξ : Vec d) (u : H1Function (cube xD m)),
        IsDivFormWeakSolutionOn a (cube xD m) u 0 →
        (∃ w : H10Function (cube xD m), w.toH1Function.toFun
          =ᵐ[volume.restrict (cube xD m)] fun p ↦ u.toFun p - vecDot ξ p) →
        homogErrorS (s / 8) 1 y n a σ ≤ C⁻¹ * s ^ 4 →
        (∀ k : ℕ, k0 ≤ k → ∀ (c : ℝ) (g : Vec d),
          IsAffineMinimizer (cube y n ∩ cube xD m) u.toFun c g →
          affineExcess (cube y (n - k) ∩ cube xD m) u.toFun ≤
            C * ((3 : ℝ) ^ (-((k : ℝ) / 2)) +
                (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * s ^ (-4 : ℝ) *
                  homogErrorS (s / 8) 1 y n a σ) *
                affineExcess (cube y n ∩ cube xD m) u.toFun +
              C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * s ^ (-7 : ℝ) *
                homogErrorS (s / 8) 1 y n a σ * (slopeMagnitude g + vecNorm ξ)) ∧
        (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt
            (volumeAverage (cube y (n - 3) ∩ cube xD m) fun p ↦ vecNormSq (u.grad p))) ≤
          C * (3 : ℝ) ^ (-n) * normalizedL2On (cube y n ∩ cube xD m)
              (fun p ↦ u.toFun p - volumeAverage (cube y n ∩ cube xD m) u.toFun) +
            C * s ^ (-3 : ℝ) * vecNorm ξ := by
  obtain ⟨CD, εD, hCD, hεD, HD⟩ := exists_compare_face_decay d hd
  obtain ⟨CF, εF, hCF, hεF, HF⟩ := exists_compare_face_energy d hd
  set C : ℝ := 2 * CD + CF + εD⁻¹ + εF⁻¹ with hC
  have hεD' : 0 < εD⁻¹ := inv_pos.2 hεD
  have hεF' : 0 < εF⁻¹ := inv_pos.2 hεF
  have hC0 : 0 < C := by positivity
  refine ⟨C, 6, hC0, by norm_num, fun xD y m n hnm hy a ha ν hν has σ hσ s hs hs4 ξ u hu hbc
    hE ↦ ?_⟩
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
  have htr1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  set z : Vec d := y - xD with hzdef
  have hzx : z + xD = y := sub_add_cancel y xD
  have hz : z ∈ openCubeSet (originCube d m) := by
    rw [compare_mem_originCube]
    exact fun i ↦ compare_mem_cube.1 hy i
  set a' : CoeffField d := rigidPull 1 xD a with ha'def
  have ha'val : ∀ p, a' p = a (p + xD) := fun p ↦ by
    rw [ha'def, rigidPull, htr1, hone, one_mul, mul_one]
  have hV : cube z n = (fun p ↦ matVecMul (1 : Mat d) (p + xD)) ⁻¹' cube y n := by
    ext p
    rw [Set.mem_preimage, hone, compare_mem_cube, compare_mem_cube]
    have e : ∀ i, (p + xD) i - y i = p i - z i := fun i ↦ by
      simp only [hzdef, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [e]
  have ha' : IsUniformlyElliptic (cube z n) a' := IsUniformlyElliptic.rigidPull hR hV ha
  have has' : ∀ᵐ p ∂volume.restrict (cube z n), symmPart (a' p) = ν • (1 : Mat d) := by
    filter_upwards [(measurePreserving_cubeMotion hR xD hV).quasiMeasurePreserving.ae has]
      with p hp
    rw [ha'val]
    rwa [hone] at hp
  have hErr : homogErrorS (s / 8) 1 z n a' σ = homogErrorS (s / 8) 1 y n a σ := by
    unfold homogErrorS
    rw [ha'def, homogError_rigidPull hR, one_mul, htr1, hone, hzx]
  -- the solution, pulled back and normalised to `ℓ_ξ + H¹₀`
  obtain ⟨w, hw⟩ := hbc
  have key : ∃ (u₁ : H1Function (openCubeSet (originCube d m)))
      (w₁ : H10Function (openCubeSet (originCube d m))),
      IsDivFormWeakSolutionOn a' (openCubeSet (originCube d m)) u₁ 0 ∧
      (∀ p, u₁.toFun p = vecDot ξ p + w₁.toH1Function.toFun p) ∧
      (∀ p, u₁.grad p = ξ + w₁.toH1Function.grad p) ∧
      (∀ᵐ p ∂volume.restrict (openCubeSet (originCube d m)),
        u₁.toFun p = u.toFun (p + xD) - vecDot ξ xD) ∧
      ∀ᵐ p ∂volume.restrict (openCubeSet (originCube d m)), u₁.grad p = u.grad (p + xD) := by
    revert u w
    rw [← compare_rotCube_one xD m]
    intro u hu w hw
    set u' := H1Function.rigidPull hR xD m u with hu'def
    set w' := H10Function.rigidPull hR xD m w with hw'def
    have hD : IsOpenBoundedConvexDomain (openCubeSet (originCube d m)) :=
      isOpenBoundedConvexDomain_openCubeSet _
    have : IsFiniteMeasure (volumeMeasureOn (openCubeSet (originCube d m))) :=
      isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
    set ℓ := H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain ξ with hℓ
    have hℓg : ∀ p, ℓ.grad p = ξ :=
      H1Function.affineOnIsSobolevRegularDomain_grad hD.isSobolevRegularDomain ξ
    have hℓf : ∀ p, ℓ.toFun p = vecDot ξ p := fun p ↦
      H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
    have hsol' := isDivFormWeakSolutionOn_rigidPull hR hu
    set u₁ : H1Function (openCubeSet (originCube d m)) := ℓ + w'.toH1Function with hu₁
    have hf : ∀ p, u₁.toFun p = vecDot ξ p + w'.toH1Function.toFun p := fun p ↦
      show ℓ.toFun p + w'.toH1Function.toFun p = _ by rw [hℓf]
    have hg : ∀ p, u₁.grad p = ξ + w'.toH1Function.grad p := fun p ↦
      show ℓ.grad p + w'.toH1Function.grad p = _ by rw [hℓg]
    have hmp := measurePreserving_cubeMotion hR xD
      (U := rotCube 1 xD m) (V := openCubeSet (originCube d m)) (by
        rw [← cube_zero_eq_preimage_rotCube hR, cube, zero_vadd])
    have hval : ∀ᵐ p ∂volume.restrict (openCubeSet (originCube d m)),
        u₁.toFun p = u'.toFun p - vecDot ξ xD := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hw] with p hp
      have e : vecDot ξ (p + xD) = vecDot ξ p + vecDot ξ xD := dotProduct_add ξ p xD
      rw [hf, hw'def, H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun,
        hu'def, H1Function.rigidPull_toFun, hp, hone, e]
      ring
    have hgae : u₁.grad =ᵐ[volume.restrict (openCubeSet (originCube d m))] u'.grad := by
      have h := Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hD.isOpen
        (u := u₁) (v := u'.addConst (-vecDot ξ xD))
        (hval.mono fun p hp ↦ hp.trans (sub_eq_add_neg _ _))
      exact h.trans (.of_forall fun p ↦ H1Function.grad_addConst _ _ p)
    refine ⟨u₁, w', fun φ ↦ ?_, hf, hg, hval.mono fun p hp ↦ ?_, hgae.mono fun p hp ↦ ?_⟩
    · have h := hsol' φ
      have h0 : rigidPullVec (1 : Mat d) xD 0 = 0 := funext fun p ↦ by
        rw [rigidPullVec, htr1, hone]
        rfl
      rw [h0] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [hgae] with p hp
      rw [hp, ha'def]
    · rw [hp, hu'def, H1Function.rigidPull_toFun, hone]
    · rw [hp, hu'def, H1Function.rigidPull_grad, rigidPullVec, htr1, hone, hone]
  obtain ⟨u₁, w₁, hsol, hf, hg, hval, hgval⟩ := key
  set E := homogErrorS (s / 8) 1 y n a σ with hEdef
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  have hs1 : s ≤ 1 := hs4.trans (by norm_num)
  have hsmall : ∀ ε : ℝ, 0 < ε → ε⁻¹ ≤ C → E ≤ ε := fun ε hε hle ↦ by
    refine hE.trans ((mul_le_of_le_one_right (inv_nonneg.2 hC0.le)
      (pow_le_one₀ hs.le hs1)).trans ?_)
    exact inv_le_of_inv_le₀ hε hle
  have hED : E ≤ εD := hsmall εD hεD (by rw [hC]; linarith only [hCD, hCF, hεF'])
  have hEF : E ≤ εF := hsmall εF hεF (by rw [hC]; linarith only [hCD, hCF, hεD'])
  have hres : ∀ j : ℤ, volume.restrict (truncatedWindow z m j) ≤
      volume.restrict (openCubeSet (originCube d m)) :=
    fun _ ↦ Measure.restrict_mono Set.inter_subset_right le_rfl
  have htrans := fun j : ℤ ↦ face_excess_translate xD y j m u.toFun u₁.toFun (vecDot ξ xD)
    (ae_mono (hres j) hval)
  have hmean : ∀ᵐ p ∂volume.restrict (truncatedWindow z m n),
      u₁.toFun p - volumeAverage (truncatedWindow z m n) u₁.toFun =
        u.toFun (p + xD) - volumeAverage (cube y n ∩ cube xD m) u.toFun := by
    have hwin := volume_toReal_truncatedWindow_bounds (m := m) (k := n) z hz (by lia)
    have hpos : (volume (truncatedWindow z m n)).toReal ≠ 0 :=
      ((pow_pos (zpow_pos three_pos _) d).trans_le hwin.1).ne'
    have hfin : volume (truncatedWindow z m n) ≠ ∞ :=
      measure_ne_top_of_subset Set.inter_subset_left (compare_cube_domain z n).2.2.1
    have : IsFiniteMeasure (volume.restrict (truncatedWindow z m n)) :=
      isFiniteMeasure_restrict.2 hfin
    have hint : IntegrableOn u₁.toFun (truncatedWindow z m n) :=
      (u₁.memL2.mono_measure (hres n)).integrable one_le_two
    have hav : volumeAverage (truncatedWindow z m n) u₁.toFun =
        volumeAverage (cube y n ∩ cube xD m) u.toFun - vecDot ξ xD := by
      have h1 : ∫ p in truncatedWindow z m n, u.toFun (p + xD) =
          ∫ p in truncatedWindow z m n, (u₁.toFun p + vecDot ξ xD) :=
        integral_congr_ae (Filter.Eventually.mono (ae_mono (hres n) hval) fun p hp ↦ by
          change u.toFun (p + xD) = u₁.toFun p + vecDot ξ xD
          rw [hp, sub_add_cancel])
      rw [integral_add hint (integrable_const _), setIntegral_const, measureReal_def,
        smul_eq_mul] at h1
      rw [← face_average_translate xD y n m]
      unfold volumeAverage
      rw [← hzdef, h1, mul_add, inv_mul_cancel_left₀ hpos, add_sub_cancel_right]
    filter_upwards [ae_mono (hres n) hval] with p hp
    rw [hp, hav]
    ring
  have hosc : normalizedL2On (truncatedWindow z m n)
        (fun p ↦ u₁.toFun p - volumeAverage (truncatedWindow z m n) u₁.toFun) =
      normalizedL2On (cube y n ∩ cube xD m)
        (fun p ↦ u.toFun p - volumeAverage (cube y n ∩ cube xD m) u.toFun) := by
    unfold normalizedL2On
    rw [← face_average_translate xD y n m
      (fun p ↦ (u.toFun p - volumeAverage (cube y n ∩ cube xD m) u.toFun) ^ 2), ← hzdef]
    refine congrArg Real.sqrt ?_
    unfold volumeAverage at hmean ⊢
    exact congrArg (_ * ·) (integral_congr_ae (hmean.mono fun p hp ↦ congrArg (· ^ 2) hp))
  have hen : volumeAverage (truncatedWindow z m (n - 3)) (fun p ↦ vecNormSq (u₁.grad p)) =
      volumeAverage (cube y (n - 3) ∩ cube xD m) fun p ↦ vecNormSq (u.grad p) := by
    rw [← face_average_translate xD y (n - 3) m (fun p ↦ vecNormSq (u.grad p)), ← hzdef]
    unfold volumeAverage
    exact congrArg (_ * ·) (integral_congr_ae
      (Filter.Eventually.mono (ae_mono (hres (n - 3)) hgval) fun p hp ↦ congrArg vecNormSq hp))
  have hξ0 : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  have hpow : ∀ t : ℝ, t ≤ 0 → 1 ≤ s ^ t := fun t ht ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 ht
  have h2CD : 2 * CD ≤ C := by rw [hC]; linarith only [hCF, hεD', hεF']
  have hCFC : CF ≤ C := by rw [hC]; linarith only [hCD, hεD', hεF']
  refine ⟨fun k hk c g hmin ↦ ?_, ?_⟩
  · have hmin' : IsAffineMinimizer (truncatedWindow z m n) u₁.toFun
        (c - vecDot ξ xD + vecDot g xD) g := by
      obtain ⟨hdist, hraw, -⟩ := htrans n
      unfold IsAffineMinimizer at hmin ⊢
      rw [← hzdef] at hdist hraw
      rw [hdist, hraw, ← hmin]
      congr 1
      ring
    have h := HD z m n hnm hz a' ha' ν hν has' σ hσ s hs hs4 (hErr ▸ hED) ξ u₁ hsol w₁ hf hg
      k hk _ g hmin'
    rw [← hzdef] at htrans
    rw [(htrans (n - k)).2.2, (htrans n).2.2, hErr] at h
    set X := affineExcess (cube y n ∩ cube xD m) u.toFun with hX
    have hX0 : 0 ≤ X := affineExcess_nonneg _ _
    have hg0 : 0 ≤ slopeMagnitude g := slopeMagnitude_nonneg g
    set P : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) with hP
    have hP0 : 0 ≤ P := Real.rpow_nonneg three_pos.le _
    have hT : (3 : ℝ) ^ (-(k : ℝ)) ≤ (3 : ℝ) ^ (-((k : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (half_le_self (Nat.cast_nonneg k)))
    have hT0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-((k : ℝ) / 2)) := Real.rpow_nonneg three_pos.le _
    have h4 := hpow (-4) (by norm_num)
    have h7 := hpow (-7) (by norm_num)
    have hCDC : CD ≤ C := le_trans (by linarith only [hCD]) h2CD
    refine h.trans ?_
    have t1 : CD * (3 : ℝ) ^ (-(k : ℝ)) * X ≤ C * (3 : ℝ) ^ (-((k : ℝ) / 2)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hCDC hT (Real.rpow_nonneg three_pos.le _) hC0.le)
        hX0
    have t2 : CD * P * E * X ≤ C * (P * s ^ (-4 : ℝ) * E) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX0
      rw [mul_assoc CD]
      refine mul_le_mul hCDC (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP0 h4) hE0)
        (mul_nonneg hP0 hE0) hC0.le
    have t3 : CD * P * E * (slopeMagnitude g + vecNorm ξ) ≤
        C * P * s ^ (-7 : ℝ) * E * (slopeMagnitude g + vecNorm ξ) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) (add_nonneg hg0 hξ0)
      exact (mul_le_mul_of_nonneg_right hCDC hP0).trans
        (le_mul_of_one_le_right (mul_nonneg hC0.le hP0) h7)
    linear_combination t1 + t2 + t3
  · have h := HF z m n hnm hz a' ha' ν hν has' σ hσ s hs hs4 (hErr ▸ hEF) ξ u₁ hsol w₁ hf hg
    rw [hen, hosc] at h
    refine h.trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hξ0)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCFC
        (zpow_nonneg three_pos.le _)) (normalizedL2On_nonneg _ _)
    · exact hCFC.trans (le_mul_of_one_le_right hC0.le (hpow (-3) (by norm_num)))

end AnomalousScaling
