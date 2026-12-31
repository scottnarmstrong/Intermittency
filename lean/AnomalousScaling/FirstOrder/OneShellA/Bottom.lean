module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.FirstOrder.PropC.Chain
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The slope below the shells

Step 1 of the proof of Proposition `p.oneshell`(a) (`sections/13-first-order.tex:434-441`),
deterministically: for one field `η` on `V = x + □_m` and a child `W = z + □_L`, the slope of
`u - v` on `z' + □_{L'}` is bounded by the errors `ε^♭` of `V`, of `W`, and of the cubes
`z' + □_t` with `L - 6 < t ≤ m - 2`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- **Step 1 of `p.oneshell`(a)**: `|∇ℓ(u - v, z' + □_{L'})|` is at most
`C E (ε^♭(V) + ε^♭(W) + ∑_{L-6<t≤m-2} ε^♭(z' + □_t))`, where `E` bounds the energies. -/
theorem osa_bottom (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧
      ∀ L' L m : ℤ, L' + 6 ≤ L → L + 2 ≤ m → ∀ x z z' : Vec d,
      ‖z - x‖ ≤ (3 : ℝ) ^ (m - 2) / 2 → ‖z' - z‖ ≤ (3 : ℝ) ^ (L - 2) / 2 →
      ∀ η : CoeffField d, IsUniformlyElliptic (cube x m) η → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ y ∂volume.restrict (cube x m), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (ξ : Vec d) (u : H1Function (cube x m)) (v : H1Function (cube z L)),
      IsDivFormWeakSolutionOn η (cube x m) u 0 →
      (∃ w : H10Function (cube x m), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x m)] fun y ↦ u.toFun y - vecDot ξ y) →
      IsDivFormWeakSolutionOn η (cube z L) v 0 →
      (∃ w : H10Function (cube z L), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube z L)] fun y ↦ v.toFun y - vecDot ξ y) →
      ∀ E : ℝ, foEnergy σ ν (cube x m) u.grad ≤ E → foEnergy σ ν (cube z L) v.grad ≤ E →
      (∀ t ∈ Finset.Ioc (L - 6) (m - 2), foEnergy σ ν (cube z' t) u.grad ≤ E) →
      ∑ t ∈ Finset.Icc L' (L - 6), foError (s / 8) σ z' t η ≤ εbar →
      ∀ hF : MemLp (fun y ↦ u.toFun y - v.toFun y) 2 (volume.restrict (cube z' L')),
        vecNorm (affineSlope (cube z' L') (AnomalousScaling.TwoLevel.isBox_cube z' L').affineDomain
            (hF.toLp _)) ≤
          C * E * (foError (1 / 16) σ x m η + foError (1 / 16) σ z L η +
            ∑ t ∈ Finset.Ioc (L - 6) (m - 2), foError (1 / 16) σ z' t η) := by
  obtain ⟨Cf, εbar, hCf, hεbar, -, Hf⟩ := fo_propagation_forced_chain d hd hs hs8
  obtain ⟨Cc, hCc, Hc⟩ := fo_propagation_chain d hd hs hs8
  obtain ⟨Cd, hCd, Hd⟩ := osa_oscillation_affine d hd
  set A : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (2 : ℕ)) with hA
  set B : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (6 : ℕ)) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos three_pos _
  have hB0 : 0 < B := Real.rpow_pos_of_pos three_pos _
  refine ⟨Cf * (Cc * (A * Cd + 1) + B * Cd), εbar, by positivity, hεbar, ?_⟩
  intro L' L m hL hLm x z z' hz hz' η hη ν hν hsymm σ hσ ξ u v hu hubc hv hvbc E hEu hEv hEt
    hsum hF
  -- the cubes
  have h3 : ∀ a b : ℤ, a ≤ b → (3 : ℝ) ^ a ≤ 3 ^ b := fun a b h ↦
    zpow_le_zpow_right₀ (by norm_num) h
  have h9 : ∀ a : ℤ, (3 : ℝ) ^ a = 9 * 3 ^ (a - 2) := fun a ↦ by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    omega
  have hpos : ∀ a : ℤ, (0 : ℝ) < 3 ^ a := fun a ↦ zpow_pos three_pos _
  have hzx : ‖z' - x‖ ≤ ‖z' - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hW : cube z L ⊆ cube x m := foCube_subset_cube (by
    linarith only [hz, h3 L (m - 2) (by omega), h9 m, hpos (m - 2)])
  have htop : cube z' (m - 2) ⊆ cube x m := foCube_subset_cube (by
    linarith only [hzx, hz, hz', h3 (L - 2) (m - 2) (by omega), h9 m, hpos (m - 2)])
  have hsix : cube z' (L - 6) ⊆ cube z L := foCube_subset_cube (by
    linarith only [hz', h3 (L - 6) (L - 2) (by omega), h9 L, hpos (L - 2)])
  have hlow : cube z' L' ⊆ cube z' (L - 6) := compare_cube_mono z' (by omega)
  have hsix' : cube z' (L - 6) ⊆ cube z' (m - 2) := compare_cube_mono z' (by omega)
  have hηW := compare_isUniformlyElliptic_mono hη hW
  have hsymmW := ae_restrict_of_ae_restrict_of_subset hW hsymm
  obtain ⟨hmemV, hoscV⟩ := Hd x m η hη ν hν hsymm σ hσ ξ u hu hubc
  obtain ⟨hmemW, hoscW⟩ := Hd z L η hηW ν hν hsymmW σ hσ ξ v hv hvbc
  have hE0 : 0 ≤ E := (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))).trans hEu
  set eV := foError (1 / 16) σ x m η with heV
  set eW := foError (1 / 16) σ z L η with heW
  set S := ∑ t ∈ Finset.Ioc (L - 6) (m - 2), foError (1 / 16) σ z' t η with hS
  have heV0 : 0 ≤ eV := foError_nonneg (by norm_num) ..
  have heW0 : 0 ≤ eW := foError_nonneg (by norm_num) ..
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ foError_nonneg (by norm_num) ..
  -- the difference `u - v` below the scale `L - 6`
  have ho6 : IsOpen (cube z' (L - 6)) := (compare_cube_domain _ _).1.isOpen
  set u6 := u.restrict ho6 (hsix.trans hW) with hu6
  set v6 := v.restrict ho6 hsix with hv6
  have hsub6 : IsDivFormWeakSolutionOn η (cube z' (L - 6)) (u6 - v6) 0 := fun φ ↦ by
    have hη6 := compare_isUniformlyElliptic_mono hη (hsix.trans hW)
    have hint : ∀ w : H1Function (cube z' (L - 6)), Integrable (fun y ↦
        vecDot (matVecMul (η y) (w.grad y)) (φ.toH1Function.grad y))
        (volume.restrict (cube z' (L - 6))) := fun w ↦
      integrable_finsetSum _ fun i _ ↦
        (MemLp.eval (compare_memVectorL2_flux hη6 w.grad_memVectorL2) i).integrable_mul
          (MemLp.eval φ.toH1Function.grad_memVectorL2 i)
    have h1 := isDivFormWeakSolutionOn_restrict ho6 (hsix.trans hW) hu φ
    have h2 := isDivFormWeakSolutionOn_restrict ho6 hsix hv φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h1 h2 ⊢
    have h : (fun y ↦ vecDot (matVecMul (η y) ((u6 - v6).grad y)) (φ.toH1Function.grad y)) =
        fun y ↦ vecDot (matVecMul (η y) (u6.grad y)) (φ.toH1Function.grad y) -
          vecDot (matVecMul (η y) (v6.grad y)) (φ.toH1Function.grad y) :=
      funext fun y ↦ by
        rw [H1Function.sub_grad]
        change vecDot (matVecMul (η y) (u6.grad y - v6.grad y)) _ = _
        rw [show matVecMul (η y) (u6.grad y - v6.grad y) =
          matVecMul (η y) (u6.grad y) - matVecMul (η y) (v6.grad y) from Matrix.mulVec_sub _ _ _]
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h, integral_sub (hint u6) (hint v6), h1, h2, sub_self]
  have hamp : ∀ t : ℤ, t ≤ L - 6 →
      HasFoAmplitude σ s 0 z' t m (0 : Vec d → Vec d) := fun t ht ↦ by
    have hn : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    refine ⟨MemLp.zero, ?_, ?_, fun h ↦ absurd h (by omega)⟩
    · rw [foGood_fracSeminorm_zero]
      exact ENNReal.zero_ne_top
    · simp [hn, normalizedL2On, volumeAverage, foForcing, foGood_fracSeminorm_zero]
  have hLt : L' ≤ L - 6 := by omega
  have hchain := Hf x m m le_rfl z' L' (L - 6) hLt (hsix.trans hW) η hη ν hν hsymm σ hσ
    (u6 - v6) 0 0 hsub6 (fun t ht ↦ hamp t (Finset.mem_Icc.1 ht).2) hsum
    (fun t ht h ↦ absurd (Finset.mem_Icc.1 ht).2 (by omega))
  simp only [zero_mul, add_zero] at hchain
  have hslope : vecNorm (affineSlope (cube z' L') (AnomalousScaling.TwoLevel.isBox_cube z' L').affineDomain
      (hF.toLp _)) ≤ Cf * cubeOscillation (cube z' (L - 6)) (L - 6) (u6 - v6).toFun := by
    refine le_trans ?_ hchain
    refine le_add_of_le_of_nonneg ?_ (Finset.le_sup'_of_le _
      (Finset.mem_Icc.2 ⟨hLt, le_rfl⟩) (by rw [ite_eq_right (by omega : ¬L - 6 ≤ L - 6 - 2)]))
    refine Finset.le_sup'_of_le _ (Finset.mem_attach _
      ⟨L', Finset.mem_Icc.2 ⟨le_rfl, hLt⟩⟩) ?_
    refine le_add_of_nonneg_of_le (mul_nonneg (zpow_nonneg zero_le_three _)
      (normalizedL2On_nonneg _ _)) (le_of_eq (congrArg _ (congrArg _ (Lp.ext ?_))))
    refine (hF.coeFn_toLp).trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    exact Filter.Eventually.of_forall fun y ↦ (congrFun (H1Function.sub_toFun u6 v6) y).symm
  -- the solution in `V`, from the scale `m - 2` down to `L - 6`
  have hot : IsOpen (cube z' (m - 2)) := (compare_cube_domain _ _).1.isOpen
  have hdom := (compare_cube_domain z' (m - 2)).1
  have : IsFiniteMeasure (volumeMeasureOn (cube z' (m - 2))) :=
    hdom.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓ
  have hℓfun : ℓ.toFun = fun y ↦ vecDot ξ y := funext fun y ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hdom.isSobolevRegularDomain ξ y
  set ut := u.restrict hot htop with hut
  have htopmem : MemLp (fun y ↦ u.toFun y - vecDot ξ y) 2 (volume.restrict (cube z' (m - 2))) :=
    hmemV.mono_measure (Measure.restrict_mono htop le_rfl)
  have h6mem : MemLp (fun y ↦ u.toFun y - vecDot ξ y) 2 (volume.restrict (cube z' (L - 6))) :=
    hmemV.mono_measure (Measure.restrict_mono (hsix.trans hW) le_rfl)
  have hW6mem : MemLp (fun y ↦ v.toFun y - vecDot ξ y) 2 (volume.restrict (cube z' (L - 6))) :=
    hmemW.mono_measure (Measure.restrict_mono hsix le_rfl)
  have hstep : cubeOscillation (cube z' (L - 6)) (L - 6) (fun y ↦ u.toFun y - vecDot ξ y) ≤
      Cc * (A * Cd + 1) * E * (eV + S) := by
    have hFc : MemLp (fun y ↦ ut.toFun y - ℓ.toFun y) 2 (volume.restrict (cube z' (L - 6))) := by
      rw [hℓfun]
      exact h6mem
    have h := Hc z' (L - 6) (m - 2) (by omega) η (compare_isUniformlyElliptic_mono hη htop) ν hν
      (ae_restrict_of_ae_restrict_of_subset htop hsymm) σ hσ ut ℓ 0 0
      (fun t _ ↦ ⟨MemLp.zero, by
        rw [Pi.zero_apply, foGood_fracSeminorm_zero]
        exact ENNReal.zero_ne_top, MemLp.zero⟩)
      (fun t _ ht ↦ by
        have ho : IsOpen (cube z' t) := (compare_cube_domain _ _).1.isOpen
        refine ⟨isDivFormWeakSolutionOn_restrict ho (compare_cube_mono z' ht)
          (isDivFormWeakSolutionOn_restrict hot htop hu), ?_⟩
        simp only [Pi.zero_apply, sub_zero]
        exact osa_affine_solution z' t σ ξ _ fun y ↦
          H1Function.affineOnIsSobolevRegularDomain_grad hdom.isSobolevRegularDomain ξ y)
      (1 / 16) (Or.inr ⟨rfl, fun _ _ ↦ rfl⟩) hFc
    have hf : ∀ t : ℤ, foForcing σ s z' t (0 : Vec d → Vec d) = 0 := fun t ↦ by
      simp [foForcing, foGood_fracSeminorm_zero]
    have hq : ∀ t : ℤ, foNegForcing σ z' t (0 : Vec d → Vec d) ≤ 0 := fun t ↦ by
      refine (foNegForcing_le hσ z' t MemLp.zero).trans_eq ?_
      have hn : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
      simp [hn, normalizedL2On, volumeAverage]
    simp only [Pi.zero_apply, hf, mul_zero, add_zero, hℓfun] at h
    have htosc : cubeOscillation (cube z' (m - 2)) (m - 2) (fun y ↦ ut.toFun y - vecDot ξ y) ≤
        A * (Cd * (eV * E)) := by
      refine (foGood_oscillation_le htop (n := 2) (by omega) hmemV).trans ?_
      refine mul_le_mul_of_nonneg_left (hoscV.trans ?_) hA0.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEu heV0) hCd.le
    have hterms : ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
        (foError (1 / 16) σ z' t η * foEnergy σ ν (cube z' t) ut.grad +
          foNegForcing σ z' t (0 : Vec d → Vec d)) ≤ E * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left (show
        foEnergy σ ν (cube z' t) ut.grad ≤ E from hEt t ht) (foError_nonneg (by norm_num) ..))
        (hq t)).trans_eq ?_
      rw [add_zero, mul_comm]
    have hVslope := (le_add_of_nonneg_right (vecNorm_nonneg _)).trans h
    refine hVslope.trans ((mul_le_mul_of_nonneg_left (add_le_add htosc hterms) hCc.le).trans ?_)
    have h1 : 0 ≤ Cc * E * (A * Cd * S + eV) :=
      mul_nonneg (mul_nonneg hCc.le hE0)
        (add_nonneg (mul_nonneg (mul_nonneg hA0.le hCd.le) hS0) heV0)
    linear_combination h1
  have hWosc : cubeOscillation (cube z' (L - 6)) (L - 6) (fun y ↦ v.toFun y - vecDot ξ y) ≤
      B * Cd * E * eW := by
    refine (foGood_oscillation_le hsix (n := 6) (by omega) hmemW).trans ?_
    rw [← hB]
    refine (mul_le_mul_of_nonneg_left (hoscW.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEv heW0) hCd.le)) hB0.le).trans_eq ?_
    ring
  have hdiff : cubeOscillation (cube z' (L - 6)) (L - 6) (u6 - v6).toFun ≤
      Cc * (A * Cd + 1) * E * (eV + S) + B * Cd * E * eW := by
    have he : (u6 - v6).toFun = fun y ↦
        (u.toFun y - vecDot ξ y) - (v.toFun y - vecDot ξ y) := by
      rw [H1Function.sub_toFun]
      funext y
      change u.toFun y - v.toFun y = _
      ring
    rw [he]
    exact (osa_cubeOscillation_sub_le z' (L - 6) h6mem hW6mem).trans (add_le_add hstep hWosc)
  refine hslope.trans ((mul_le_mul_of_nonneg_left hdiff hCf.le).trans ?_)
  have h1 : 0 ≤ Cf * E * (Cc * (A * Cd + 1) * eW + B * Cd * (eV + S)) :=
    mul_nonneg (mul_nonneg hCf.le hE0)
      (add_nonneg (mul_nonneg (by positivity) heW0)
        (mul_nonneg (by positivity) (add_nonneg heV0 hS0)))
  linear_combination h1

end AnomalousScaling.FirstOrder
