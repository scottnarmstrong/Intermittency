module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Prelim.Compare.Faces
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStability

/-!
# One step for affine data in a truncated window

AZ (09:238–249). The field used in the comparison is shifted by the mean
skew part of the band from the comparison scale to the domain scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (vecNorm_eq_sqrt_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem windowAB_shift_data [NeZero d] (M : ABKModel d) (z x : Vec d) (m r : ℤ)
    (hr : r ≤ m) (ω : ℤ → ShellField d) (s : ℝ)
    (u : H1Function (cube z m)) (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0) :
    let H := Root.rootCutoffShift M.nu 1 x r m ω
    let a : CoeffField d := fun y ↦ coeffField M.nu m ω y - H
    IsUniformlyElliptic (cube x r) a ∧
      (∀ᵐ y ∂volume.restrict (cube x r), symmPart (a y) = M.nu • (1 : Mat d)) ∧
      IsDivFormWeakSolutionOn a (cube z m) u 0 ∧
      homogErrorS s 1 x r a (sigmaBar M r) = cubeError M s x r m ω := by
  intro H a
  have hH : matTranspose H = -H := Root.rootCutoffShift_isSkew M.nu 1 x r m ω
  have hneg : matTranspose (-H) = -(-H) := by
    rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
  have : IsFiniteMeasure (volume.restrict (cube x r)) :=
    isFiniteMeasure_restrict.2 (isBox_cube x r).isBounded.measure_lt_top.ne
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (isBox_cube x r).isBounded
  refine ⟨?_, .of_forall fun y ↦ (symmPart_sub_const_of_skew hH _).trans
    (FirstOrder.osa_symmPart_coeffField M.nu m ω y), isDivFormWeakSolutionOn_sub_const_of_skew hH hu, ?_⟩
  · simpa only [a, sub_eq_add_neg] using ha.add_constant_skew hneg
  · have hband : (fun y ↦ coeffField M.nu m ω y - coeffField M.nu r ω y) = shellBand ω r m := by
      funext y
      rw [coeffField_eq_add_shellBand M.nu ω r m y, add_sub_cancel_left]
    have hshift : H = volumeAverageMat (cube x r) (shellBand ω r m) := by
      rw [show H = Root.rootCutoffShift M.nu 1 x r m ω from rfl, Root.rootCutoffShift,
        ite_eq_left hr, compare_rotCube_one, hband]
    simp only [cubeError, ite_eq_left hr, min_eq_left hr, a, hshift]

private theorem windowAB_slope_shift {U : Set (Vec d)} {u : Vec d → ℝ} {e g : Vec d} {c : ℝ}
    (hmin : IsAffineMinimizer U (fun x ↦ u x - vecDot e x) c g) :
    IsAffineMinimizer U u c (e + g) := by
  have he (x : Vec d) : affineEval 0 e x = vecDot e x := zero_add _
  have hdist : affineDistOn U (fun x ↦ u x - vecDot e x) c g = affineDistOn U u c (e + g) := by
    unfold affineDistOn
    congr 1
    funext x
    change u x - vecDot e x - affineEval c g x = _
    have hadd := affineEval_add 0 c e g x
    rw [zero_add] at hadd
    rw [← he x, ← hadd]
    ring
  unfold IsAffineMinimizer at hmin ⊢
  rw [← hdist, hmin]
  simpa only [he] using affineExcessRaw_sub_affineEval U u 0 e

private theorem windowAB_excess_comparison [NeZero d] {U : Set (Vec d)} {i : ℤ}
    (hU : IsBox U i) (f : Vec d → ℝ) :
    affineExcessScaled i U f ≤ affineExcess U f ∧
      affineExcess U f ≤ 4 * affineExcessScaled i U f := by
  have hvol := hU.volume_toReal_pos
  have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hbounds : ((3 : ℝ) ^ i / 4) ^ d ≤ (volume U).toReal ∧
      (volume U).toReal ≤ ((3 : ℝ) ^ i) ^ d := by
    obtain ⟨lo, hi, hUeq, hlen⟩ := hU
    have hpos k := (div_nonneg h3.le (by norm_num : (0 : ℝ) ≤ 4)).trans (hlen k).1
    rw [hUeq, Real.volume_pi_Ioo_toReal fun k ↦ sub_nonneg.mp (hpos k)]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      And.intro
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ by positivity) (fun k _ ↦ (hlen k).1))
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ ↦ hpos k) (fun k _ ↦ (hlen k).2))
  have hre : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hposroot : 0 < (volume U).toReal ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hvol _
  have hl := Real.rpow_le_rpow (by positivity) hbounds.1 hre
  have hu := Real.rpow_le_rpow hvol.le hbounds.2 hre
  rw [Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne d)] at hl
  rw [Real.pow_rpow_inv_natCast h3.le (NeZero.ne d)] at hu
  have hinv := inv_anti₀ hposroot hu
  have hinv' := inv_anti₀ (div_pos h3 (by norm_num : (0 : ℝ) < 4)) hl
  rw [inv_div, div_eq_mul_inv] at hinv'
  unfold affineExcess affineExcessScaled
  rw [Real.rpow_neg hvol.le, zpow_neg]
  exact ⟨mul_le_mul_of_nonneg_right hinv (affineExcessRaw_nonneg _ _),
    (mul_le_mul_of_nonneg_right hinv' (affineExcessRaw_nonneg _ _)).trans_eq (by ring)⟩

private theorem windowAB_pick_step (C θ : ℝ) (hC : 0 < C)
    (hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ) (k₀ : ℕ) :
    ∃ b : ℕ, k₀ ≤ b ∧
      4 * C * (3 : ℝ) ^ (-((b : ℝ) / 2)) ≤ θ ^ b / 2 := by
  let r := (3 : ℝ) ^ (-(1 / 2) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos three_pos _
  have hθ0 := hr.trans hθ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (8 * C)⁻¹ by positivity)
    ((div_lt_one hθ0).2 hθ : r / θ < 1)
  let b := max n k₀
  have h := (pow_le_pow_of_le_one (by positivity : 0 ≤ r / θ)
    ((div_lt_one hθ0).2 hθ).le (le_max_left n k₀)).trans hn.le
  rw [div_pow, div_le_iff₀ (pow_pos hθ0 b), 
    show (8 * C)⁻¹ * θ ^ b = θ ^ b / (8 * C) by rw [div_eq_mul_inv, mul_comm],
    le_div_iff₀ (by positivity : 0 < 8 * C)] at h
  have hb : (3 : ℝ) ^ (-((b : ℝ) / 2)) = r ^ b := by
    rw [← Real.rpow_natCast r b, show r = (3 : ℝ) ^ (-(1 / 2) : ℝ) from rfl,
      ← Real.rpow_mul three_pos.le]
    congr 1
    ring
  refine ⟨b, le_max_right _ _, ?_⟩
  rw [hb]
  nlinarith only [h]

/-- AZ `e.two.step`. The finite domain and the comparison cube may meet along a face. -/
theorem exists_two_window_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s θ : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4)
    (hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ) (_hθ1 : θ < 1) :
    ∃ (b : ℕ) (t C : ℝ), 4 ≤ b ∧ t ∈ Set.Ioc 0 1 ∧ 0 < C ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (m c' l : ℤ),
      x ∈ cube z m → c' + b ≤ l → l ≤ m - 1 →
      ∀ (e : Vec d), vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      let U := fun k ↦ cube x k ∩ cube z m
      let E := cubeError M (s / 8) x l m ω
      E ≤ t → ∀ (c₀ : ℝ) (g : Vec d), IsAffineMinimizer (U l) f c₀ g →
        affineExcessScaled (l - b) (U (l - b)) f ≤
          θ ^ b * affineExcessScaled l (U l) f + C * E * (1 + vecNorm g) := by
  obtain ⟨A, k₀, hA, hk₀, HA⟩ := exists_compare_faces d hd
  obtain ⟨b, hb, hdec⟩ := windowAB_pick_step A θ hA hθ k₀
  let P := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * b)
  let B := 4 * A * P * s ^ (-4 : ℝ)
  let C := 2 * A * P * s ^ (-7 : ℝ)
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos three_pos _).trans hθ
  have hP : 0 < P := Real.rpow_pos_of_pos three_pos _
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let t := min 1 (min (A⁻¹ * s ^ 4) (θ ^ b / (2 * B)))
  refine ⟨b, t, C, hk₀.trans hb, ⟨by dsimp only [t]; positivity, min_le_left _ _⟩, hC, ?_⟩
  intro M ω z x m c' l hx _ hl e he u hu hbc f U E hE c₀ g hg
  obtain ⟨ha, haSymm, hu', hErr⟩ := windowAB_shift_data M z x m l (by omega) ω (s / 8) u hu
  have hsmall : E ≤ A⁻¹ * s ^ 4 := hE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have h := (HA z x m l (by omega) hx _ ha M.nu M.nu_pos haSymm _ hσ s hs hs4 e u hu' hbc
    (hErr.symm ▸ hsmall)).1 b hb c₀ (e + g) (windowAB_slope_shift hg)
  rw [hErr, ← affineExcess_sub_affineEval (U l) u.toFun 0 e,
    ← affineExcess_sub_affineEval (U (l - b)) u.toFun 0 e, he] at h
  simp only [affineEval, zero_add] at h
  have hE0 : 0 ≤ E := by
    change 0 ≤ cubeError M (s / 8) x l m ω
    rw [← hErr]
    exact homogErrorS_nonneg (by positivity) ..
  have hU (k : ℤ) (hk : k ≤ m) : IsBox (U k) k := by
    simpa only [min_eq_left hk] using isBox_cube_inter hx k
  have hL := (windowAB_excess_comparison (hU (l - b) (by omega)) f).1
  have hR := (windowAB_excess_comparison (hU l (by omega)) f).2
  have hBsmall : B * E ≤ θ ^ b / 2 := by
    have h : E ≤ θ ^ b / (2 * B) :=
      hE.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (mul_pos zero_lt_two hB)).1 h
    linarith only [h']
  have hcoeff : 4 * (A * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + P * s ^ (-4 : ℝ) * E)) ≤ θ ^ b := by
    dsimp only [B] at hBsmall
    linear_combination hdec + hBsmall
  have hslope : slopeMagnitude (e + g) + 1 ≤ 2 * (1 + vecNorm g) := by
    have h := slopeMagnitude_add_le e g
    simp only [slopeMagnitude, ← vecNorm_eq_sqrt_vecNormSq] at h ⊢
    rw [he] at h
    linarith only [h, vecNorm_nonneg g]
  have hf : 0 ≤ affineExcessScaled l (U l) f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hA' : 0 ≤ A * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + P * s ^ (-4 : ℝ) * E) := by positivity
  have hE' : 0 ≤ A * P * s ^ (-7 : ℝ) * E := by positivity
  apply hL.trans
  apply h.trans
  calc
    _ ≤ A * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + P * s ^ (-4 : ℝ) * E) *
          (4 * affineExcessScaled l (U l) f) +
          (A * P * s ^ (-7 : ℝ) * E) * (2 * (1 + vecNorm g)) :=
      add_le_add (mul_le_mul_of_nonneg_left hR hA') (mul_le_mul_of_nonneg_left hslope hE')
    _ = (4 * (A * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + P * s ^ (-4 : ℝ) * E))) *
          affineExcessScaled l (U l) f + C * E * (1 + vecNorm g) := by dsimp only [C]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcoeff hf) le_rfl

/-- Adding a unit affine datum increases the scale-normalized oscillation by at most one. -/
theorem two_window_oscillation_add_datum {U : Set (Vec d)} {i : ℤ} (hU : IsBox U i)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (e : Vec d) (he : vecNorm e = 1) :
    cubeOscillation U i (fun x ↦ f x + vecDot e x) ≤ 1 + cubeOscillation U i f := by
  let ℓ := fun x ↦ vecDot e x
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hℓ : MemLp ℓ 2 (volume.restrict U) := by
    refine (H1Function.affineOnIsSobolevRegularDomain hU.isDomain.isSobolevRegularDomain e).memL2.ae_eq ?_
    exact .of_forall fun x ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ x
  have hdist : affineDistOn U ℓ 0 e = 0 := by
    simp [affineDistOn, affineEval, ℓ, normalizedL2On, volumeAverage]
  have hmin : IsAffineMinimizer U ℓ 0 e := by
    change affineDistOn U ℓ 0 e = affineExcessRaw U ℓ
    rw [hdist]
    exact (le_antisymm ((affineExcessRaw_le_affineDistOn U ℓ 0 e).trans_eq hdist)
      (affineExcessRaw_nonneg _ _)).symm
  have hℓsq := (two_pyth hU hℓ hmin).2
  have hℓE : affineExcessScaled i U ℓ = 0 := by
    rw [affineExcessScaled, ← hmin, hdist, mul_zero]
  have hs : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
  rw [hℓE, hs] at hℓsq
  have hℓosc : cubeOscillation U i ℓ ≤ 1 := by nlinarith only [hℓsq]
  have havg := volumeAverage_add_eq (hf.integrable one_le_two) (hℓ.integrable one_le_two)
  have hc : (fun x ↦ f x + ℓ x - volumeAverage U (fun x ↦ f x + ℓ x)) =
      fun x ↦ (f x - volumeAverage U f) + (ℓ x - volumeAverage U ℓ) := by
    funext x
    rw [havg]
    ring
  have hnorm := normalizedL2On_add_le (hf.sub (memLp_const (volumeAverage U f)))
    (hℓ.sub (memLp_const (volumeAverage U ℓ)))
  calc
    _ ≤ cubeOscillation U i f + cubeOscillation U i ℓ := by
      unfold cubeOscillation
      rw [hc, ← mul_add]
      exact mul_le_mul_of_nonneg_left hnorm (zpow_nonneg three_pos.le _)
    _ ≤ _ := by linarith only [hℓosc]

/-- AZ `e.two.caccioppoli`, in the small-disorder range of the diffusivity ratio. -/
theorem exists_two_window_caccioppoli (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s cstar : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hcstar : 0 < cstar) :
    ∃ γ₀ t C : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 4) ∧ t ∈ Set.Ioc 0 1 ∧ 0 < C ∧
      ∀ (γ : ℝ), γ ≤ γ₀ → ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (z x : Vec d) (m c' l : ℤ),
      x ∈ cube z m → c' < l → l ≤ m - 4 →
      ∀ (e : Vec d), vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      let U := fun k ↦ cube x k ∩ cube z m
      cubeError M (s / 8) x (l + 3) m ω ≤ t →
        (Real.sqrt (sigmaBar M l))⁻¹ *
          (Real.sqrt M.nu * Real.sqrt (volumeAverage (U l) fun y ↦ vecNormSq (u.grad y))) ≤
          C * (1 + cubeOscillation (U (l + 3)) (l + 3) f) := by
  obtain ⟨A, _, hA, _, HA⟩ := exists_compare_faces d hd
  obtain ⟨_, _, Hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, Hσ⟩ := Hd cstar hcstar
  let t := min 1 (A⁻¹ * s ^ 4)
  let C := 3 * A * (1 + s ^ (-3 : ℝ))
  have hs3 : 0 ≤ s ^ (-3 : ℝ) := Real.rpow_nonneg hs.le _
  refine ⟨γ₀, t, C, hγ₀, ⟨by dsimp only [t]; positivity, min_le_left _ _⟩,
    by dsimp only [C]; positivity, ?_⟩
  intro γ hγ M hM ω z x m c' l hx _ hl e he u hu hbc f U hE
  let r := l + 3
  obtain ⟨ha, haSymm, hu', hErr⟩ := windowAB_shift_data M z x m r (by dsimp [r]; omega) ω (s / 8) u hu
  have hsmall : cubeError M (s / 8) x r m ω ≤ A⁻¹ * s ^ 4 := hE.trans (min_le_right _ _)
  have hσl : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hσr : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have h := (HA z x m r (by dsimp [r]; omega) hx _ ha M.nu M.nu_pos haSymm _ hσr s hs hs4 e u hu'
    hbc (hErr.symm ▸ hsmall)).2
  have hru : r - 3 = l := by dsimp [r]; omega
  rw [hru, he, mul_one] at h
  have hbox : IsBox (U r) r := by
    simpa only [min_eq_left (show r ≤ m by dsimp [r]; omega)] using isBox_cube_inter hx r
  have hℓ : MemLp (fun y ↦ vecDot e y) 2 (volume.restrict (cube z m)) := by
    have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
      (isBox_cube z m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    exact (H1Function.affineOnIsSobolevRegularDomain
      (isBox_cube z m).isDomain.isSobolevRegularDomain e).memL2.ae_eq (.of_forall fun y ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ y)
  have hf : MemLp f 2 (volume.restrict (U r)) :=
    (u.memL2.sub hℓ).mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hosc : cubeOscillation (U r) r u.toFun ≤ 1 + cubeOscillation (U r) r f := by
    have hfun : (fun y ↦ f y + vecDot e y) = u.toFun := by funext y; exact sub_add_cancel _ _
    simpa only [hfun] using two_window_oscillation_add_datum hbox hf e he
  have hratio := ((Hσ γ M hM).2 hγ l r (by dsimp [r]; omega)).2.1
  have hexp : γ * ((r : ℝ) - l) ≤ 1 := by
    have hr' : (r : ℝ) - l = 3 := by dsimp [r]; push_cast; ring
    rw [hr']
    linarith only [hγ, hγ₀.2]
  have hpow : (3 : ℝ) ^ (γ * ((r : ℝ) - l)) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_one 3)
  have h6 : sigmaBar M r ≤ 6 * sigmaBar M l := by
    refine hratio.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) hσl.le
  have hsqr : Real.sqrt (sigmaBar M r) ≤ 3 * Real.sqrt (sigmaBar M l) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hσl.le]
    linarith only [h6, hσl]
  have hinv : (Real.sqrt (sigmaBar M l))⁻¹ ≤ 3 * (Real.sqrt (sigmaBar M r))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hσr)]
    calc
      _ ≤ (Real.sqrt (sigmaBar M l))⁻¹ * (3 * Real.sqrt (sigmaBar M l)) :=
        mul_le_mul_of_nonneg_left hsqr (by positivity)
      _ = 3 := by field_simp
  let X := Real.sqrt M.nu * Real.sqrt (volumeAverage (U l) fun y ↦ vecNormSq (u.grad y))
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hf0 : 0 ≤ cubeOscillation (U r) r f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  rw [mul_assoc A] at h
  change (Real.sqrt (sigmaBar M r))⁻¹ * X ≤
    A * cubeOscillation (U r) r u.toFun + A * s ^ (-3 : ℝ) at h
  calc
    _ ≤ (3 * (Real.sqrt (sigmaBar M r))⁻¹) * X := mul_le_mul_of_nonneg_right hinv hX
    _ = 3 * ((Real.sqrt (sigmaBar M r))⁻¹ * X) := mul_assoc ..
    _ ≤ 3 * (A * cubeOscillation (U r) r u.toFun + A * s ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ C * (1 + cubeOscillation (U r) r f) := by
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_left hosc hA.le,
        mul_nonneg (mul_nonneg hA.le hs3) hf0]

end AnomalousScaling.TwoLevel
