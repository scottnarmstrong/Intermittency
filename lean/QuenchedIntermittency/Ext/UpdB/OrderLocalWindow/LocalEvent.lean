module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Size
public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.RecentredError
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.Faces
import AnomalousScaling.Weighted.TransferB.Fields
import IntermittentField.Exponents.Joining.Window.Pair
import QuenchedIntermittency.Ext.UpdB.OrderAnnulus.Decouple
import QuenchedIntermittency.Window.Lower.Main.Oscillation

/-! # The oscillations on the local event

`sections/12-order.tex:509, 511` (Step 8.4, "The local event" and "The resampled test"): the solution `u` of the
window is close to its datum near a localization point if this holds for the solution of a second sample, which agrees
with the first one off a small cube, and if the recentred errors of both samples and the error of the local window are
small. The decoupling across an annulus (Step 7) takes the place of the descent. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The affine function as an element of `H¹`. -/
private theorem exists_affine_h1 (z : Vec d) (l : ℤ) (e : Vec d) :
    ∃ ℓ : H1Function (cube z l), ∀ y, ℓ.toFun y = vecDot e y := by
  have hD := (compare_cube_domain z l).1
  have : IsFiniteMeasure (volumeMeasureOn (cube z l)) :=
    hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  exact ⟨H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain e, fun y ↦
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ y⟩

/-- A solution with affine data differs from the datum by a function of `H¹₀`, after a change on a
null set. -/
private theorem exists_affine_representative {z : Vec d} {l : ℤ} {a : CoeffField d} {e : Vec d}
    {ℓ : H1Function (cube z l)} (hℓ : ∀ y, ℓ.toFun y = vecDot e y)
    {u : H1Function (cube z l)} (hu : IsDivFormWeakSolutionOn a (cube z l) u 0)
    (hub : ∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
      fun y ↦ u.toFun y - vecDot e y) :
    ∃ ψ : H10Function (cube z l), IsDivFormWeakSolutionOn a (cube z l) (ℓ + ψ.toH1Function) 0 ∧
      (ℓ + ψ.toH1Function).toFun =ᵐ[volume.restrict (cube z l)] u.toFun := by
  obtain ⟨ψ, hψ⟩ := hub
  have hD := (compare_cube_domain z l).1
  have hfe : (ℓ + ψ.toH1Function).toFun =ᵐ[volume.restrict (cube z l)] u.toFun := by
    filter_upwards [hψ] with y hy
    change ℓ.toFun y + ψ.toH1Function.toFun y = _
    rw [hy, hℓ, add_sub_cancel]
  have hg : (ℓ + ψ.toH1Function).grad =ᵐ[volume.restrict (cube z l)] u.grad :=
    Algsuperdiff.Section4.Provider.ExcessDecay.grad_ae_eq_of_toFun_ae_eq hD.isOpen _ _ hfe
  refine ⟨ψ, fun φ ↦ ?_, hfe⟩
  rw [integral_congr_ae (g := fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x))
    (by filter_upwards [hg] with x hx; rw [hx])]
  exact hu φ

/-- Two solutions with the same affine data, whose fields agree off `x + □_i`: Step 7, applied to the fields
recentred on `x + □_{i+4}`. -/
private theorem exists_decoupled_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ (M : ABKModel d) (ω ω' : ℤ → ShellField d) (z x : Vec d)
      (L i j : ℤ), j ≤ i → cube x (i + 4) ⊆ cube z L →
      shellBand ω (i + 4) L = shellBand ω' (i + 4) L →
      (∀ y, y ∉ cube x i → coeffField M.nu L ω y = coeffField M.nu L ω' y) →
      ∀ e : Vec d, vecNorm e = 1 → ∀ δ₀ : ℝ, δ₀ ≤ δ →
      homogErrorS (1 / 128) 1 x (i + 4) (recentredField M x (i + 4) L ω) (sigmaBar M (i + 4)) ≤ δ₀ →
      homogErrorS (1 / 128) 1 x (i + 4) (recentredField M x (i + 4) L ω') (sigmaBar M (i + 4)) ≤ δ₀ →
      ∀ u u' : H1Function (cube z L),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu L ω') (cube z L) u' 0 →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
        fun y ↦ u.toFun y - vecDot e y) →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
        fun y ↦ u'.toFun y - vecDot e y) →
      cubeOscillation (cube x (i + 4)) (i + 4) (fun y ↦ u'.toFun y - vecDot e y) ≤ δ₀ →
      cubeOscillation (cube x j) j (fun y ↦ u.toFun y - vecDot e y) ≤
        C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * (δ₀ + δ₀) := by
  obtain ⟨C, δ, hC, hδ, hδ₄, H⟩ := qordAnnulusDecouple d hd
  refine ⟨C, δ, hC, hδ, hδ₄, ?_⟩
  intro M ω ω' z x L i j hji hsub hband hag e he δ₀ hδ₀ herr herr' u u' hu hu' hub hub' hosc
  have hD := (compare_cube_domain z L).1
  have hx := (compare_cube_domain x (i + 4)).1
  have hbd (ω : ℤ → ShellField d) :
      (fun y ↦ coeffField M.nu L ω y - coeffField M.nu (i + 4) ω y) = shellBand ω (i + 4) L :=
    funext fun y ↦ by rw [coeffField_eq_add_shellBand M.nu ω (i + 4) L y, add_sub_cancel_left]
  have hskw (ω : ℤ → ShellField d) : IsSkewW2Infty (cube x (i + 4)) (shellBand ω (i + 4) L) := by
    rw [← hbd ω]
    exact rootNear_isSkewW2Infty M.nu L (i + 4) ω hx.convex hx.isBoundedDomain.isBounded
  have hskew (ω : ℤ → ShellField d) : matTranspose (volumeAverageMat (cube x (i + 4))
      (shellBand ω (i + 4) L)) = -volumeAverageMat (cube x (i + 4)) (shellBand ω (i + 4) L) :=
    Weighted.matTranspose_volumeAverageMat_of_skew hx.isOpen.measurableSet
      (hskw ω).1
  have : IsFiniteMeasure (volume.restrict (cube z L)) :=
    hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hell (ω : ℤ → ShellField d) :=
    coeffField_isUniformlyElliptic M.nu_pos L ω hD.isBoundedDomain.isBounded
  have hell' (ω : ℤ → ShellField d) : IsUniformlyElliptic (cube z L) (recentredField M x (i + 4) L ω) := by
    have h := (hell ω).add_constant_skew (H := -volumeAverageMat (cube x (i + 4)) (shellBand ω (i + 4) L))
      ((Matrix.transpose_neg _).trans (congrArg Neg.neg (hskew ω)))
    refine cast (congrArg _ (funext fun y ↦ ?_)) h
    exact (sub_eq_add_neg _ _).symm
  have hsym (ω : ℤ → ShellField d) : ∀ᵐ p ∂volume.restrict (cube z L),
      symmPart (recentredField M x (i + 4) L ω p) = M.nu • (1 : Mat d) := .of_forall fun p ↦
    (foSymmPart_sub (hskew ω)).trans (osa_symmPart_coeffField M.nu L ω p)
  have hagree : ∀ᵐ p ∂volume.restrict (cube z L), p ∉ cube x i →
      recentredField M x (i + 4) L ω p = recentredField M x (i + 4) L ω' p := .of_forall fun p hp ↦ by
    rw [recentredField, recentredField, hag p hp, hband]
  obtain ⟨ℓ, hℓ⟩ := exists_affine_h1 z L e
  obtain ⟨ψ, hv, hvu⟩ := exists_affine_representative hℓ hu hub
  obtain ⟨ψ', hv', hvu'⟩ := exists_affine_representative hℓ hu' hub'
  have hcongr {f g : H1Function (cube z L)} (h : f.toFun =ᵐ[volume.restrict (cube z L)] g.toFun) (k : ℤ)
      (hk : cube x k ⊆ cube z L) : cubeOscillation (cube x k) k (fun y ↦ f.toFun y - vecDot e y) =
        cubeOscillation (cube x k) k (fun y ↦ g.toFun y - vecDot e y) :=
    twoLevel_cubeOscillation_congr k (ae_restrict_of_ae_restrict_of_subset hk
      (h.mono fun y hy ↦ congrArg (· - vecDot e y) hy))
  rw [← hcongr hvu' _ hsub] at hosc
  rw [← hcongr hvu _ ((chainA_cube_subset x (by omega)).trans hsub)]
  refine H z x L i j hji hsub M.nu (sigmaBar M (i + 4)) M.nu_pos (Annealed.sigmaBar M (i + 4)).2 _ _
    (hell' ω) (hell' ω') (hsym ω) (hsym ω') hagree _ _
    (isDivFormWeakSolutionOn_sub_const_skew hD (hell ω) (hskew ω) hv)
    (isDivFormWeakSolutionOn_sub_const_skew hD (hell ω') (hskew ω') hv') ⟨ψ - ψ', ?_⟩ e he δ₀ δ₀
    (hδ₀.trans hδ₄) hδ₀ herr herr' hosc
  have h : (ψ - ψ').toH1Function = ψ.toH1Function + (-1 : ℝ) • ψ'.toH1Function := rfl
  rw [h]
  apply H1Function.ext
  · funext y
    simp [H1Function.sub_toFun]
    ring
  · funext y
    simp [H1Function.sub_grad]
    module

/-- **The local event** (Step 8.4). If `u'` is close to its datum on `x + □_{k+j+4}`, the recentred errors of the
two samples there are small, and the error on the local window `x + □_k` is small, then the solution of the
window and the solution of the local window differ by `Cr ε` in oscillation, and the first one has oscillation
at most `2` on `x + □_{k+2}`. -/
theorem exists_local_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ jd : ℕ, 2 ≤ jd → ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : ABKModel d) (ω ω' : ℤ → ShellField d) (z x : Vec d) (L k : ℤ),
      cube x (k + jd + 4) ⊆ cube z L →
      shellBand ω (k + jd + 4) L = shellBand ω' (k + jd + 4) L →
      (∀ y, y ∉ cube x (k + jd) → coeffField M.nu L ω y = coeffField M.nu L ω' y) →
      homogErrorS (1 / 128) 1 x (k + jd + 4) (recentredField M x (k + jd + 4) L ω)
        (sigmaBar M (k + jd + 4)) ≤ δ →
      homogErrorS (1 / 128) 1 x (k + jd + 4) (recentredField M x (k + jd + 4) L ω')
        (sigmaBar M (k + jd + 4)) ≤ δ →
      homogErrorS (1 / 16) 1 x k (coeffField M.nu k ω) (sigmaBar M k) ≤ δ →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u' : H1Function (cube z L),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω') (cube z L) u' 0 →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
        fun y ↦ u'.toFun y - vecDot e y) →
      cubeOscillation (cube x (k + jd + 4)) (k + jd + 4) (fun y ↦ u'.toFun y - vecDot e y) ≤ δ →
      ∀ (u : H1Function (cube z L)) (v : H1Function (cube x k)),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu k ω) (cube x k) v 0 →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun =ᵐ[volume.restrict (cube z L)]
        fun y ↦ u.toFun y - vecDot e y) →
      (∃ w : H10Function (cube x k), w.toH1Function.toFun =ᵐ[volume.restrict (cube x k)]
        fun y ↦ v.toFun y - vecDot e y) →
      cubeOscillation (cube x k) k (fun y ↦ u.toFun y - v.toFun y) ≤ Cr * ε ∧
      cubeOscillation (cube x (k + 2)) (k + 2) u.toFun ≤ 2 := by
  obtain ⟨C, δ', hC, hδ', hδ₄, H⟩ := exists_decoupled_oscillation d hd
  obtain ⟨A, hA, haff⟩ := Window.qiwinlowB_affine_oscillation d hd
  refine ⟨(3 : ℝ) ^ ((d : ℝ) + 2) + 1, by positivity, fun ε hε hε₄ jd hjd ↦ ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((jd : ℝ) - 2)) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨min δ' (min (ε / (2 * A)) (ε / (2 * B))), by positivity, ?_⟩
  intro M ω ω' z x L k hsub hband hag herr herr' hloc e he u' hu' hub' hosc u v hu hv hub hvb
  set δ := min δ' (min (ε / (2 * A)) (ε / (2 * B)))
  have hδA : 2 * A * δ ≤ ε := (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hδB : 2 * B * δ ≤ ε := (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h₂ := H M ω ω' z x L (k + jd) (k + 2) (by omega) hsub hband hag e he δ (min_le_left _ _)
    herr herr' u u' hu hu' hub hub' hosc
  have h₂ : cubeOscillation (cube x (k + 2)) (k + 2) (fun y ↦ u.toFun y - vecDot e y) ≤ ε := by
    refine h₂.trans (le_trans (le_of_eq ?_) hδB)
    rw [show ((k + jd : ℤ) : ℝ) - ((k + 2 : ℤ) : ℝ) = (jd : ℝ) - 2 by push_cast; ring, ← hB]
    ring
  obtain ⟨hvL, hvo⟩ := haff M ω x k ((min_le_left _ _).trans hδ₄) hloc e he v hv hvb
  have hk2 : cube x (k + 2) ⊆ cube z L := (chainA_cube_subset x (by omega)).trans hsub
  have hD := (compare_cube_domain z L).1
  have : IsFiniteMeasure (volumeMeasureOn (cube z L)) :=
    hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hℓ : MemLp (fun p ↦ vecDot e p) 2 (volume.restrict (cube z L)) := by
    refine (H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain e).memL2.ae_eq ?_
    exact .of_forall fun p ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ p
  have hm₂ : MemLp (fun y ↦ u.toFun y - vecDot e y) 2 (volume.restrict (cube x (k + 2))) :=
    (u.memL2.sub hℓ).mono_measure (Measure.restrict_mono hk2 le_rfl)
  have hkk := chainA_cube_subset x (show k ≤ k + 2 by omega)
  have h₀ : cubeOscillation (cube x k) k (fun y ↦ u.toFun y - vecDot e y) ≤ (3 : ℝ) ^ ((d : ℝ) + 2) * ε := by
    have hr : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have hm := cubeOscillation_le_of_subset hr hr (x := x) (y := x) (l' := k) (l := k + 2)
      (u := fun y ↦ u.toFun y - vecDot e y)
      (by simpa only [compare_rotCube_one] using hkk) (by simpa only [compare_rotCube_one] using hm₂)
    rw [compare_rotCube_one, compare_rotCube_one,
      show (((k + 2 : ℤ) : ℝ) - k) * (d + 2) / 2 = (d : ℝ) + 2 by push_cast; ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  constructor
  · have hdiff := osa_cubeOscillation_sub_le x k
      (hm₂.mono_measure (Measure.restrict_mono hkk le_rfl)) hvL
    rw [show (fun y ↦ (u.toFun y - vecDot e y) - (v.toFun y - vecDot e y)) =
      (fun y ↦ u.toFun y - v.toFun y) from funext fun _ ↦ by ring] at hdiff
    linarith only [hdiff, h₀, hvo, hδA]
  · have h := two_window_oscillation_add_datum (isBox_cube x (k + 2)) hm₂ e he
    simp only [sub_add_cancel] at h
    exact h.trans (by linarith only [h₂, hε₄])

end QuenchedIntermittency.OrderLocalWindow
