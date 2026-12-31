module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.TwoLevel.A2.LocalizedDrift
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Prelim.CountGeo.ShellSize
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.RegC.Representative
import AnomalousScaling.Weighted.Leaf.Fields
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Exports.ABKCellP3

/-!
# The forcing of the comparison on the root window

Section 11, Step 6h(3) (`12-order.tex:396`). On the root window `W = □_l` the solution `u` of the field with
the cutoff `m ≥ l` solves the equation of the field with the cutoff `l` with the forcing
`(u - (u)_W) ∇·(k_m - k_l)`.

* `exists_bandForcing_size_le`: the size `δ_l(W; ·)` of this forcing is at most `C √γ S Y` times the
  oscillation of `u` on `□_{l+1}`, where `S` bounds the weighted sum of the shells above `l` and `Y` the count
  exponential of the root window. The localized regularity estimate is applied with the band as the skew
  perturbation, at the cutoff `l` of the count.
* `windowShellSum_le_of_shellSup`: the weighted sum is at most `6 H` if the shells above `l` have size at most
  `H` on a cube which contains the neighbourhood of the window.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

/-- A ball around the centre of the root window lies in a neighbourhood of the window. -/
theorem mem_nbhd_baseWindow [NeZero d] {a : ℝ} {l : ℤ} {x : Vec d} (h : ‖x‖ < a * (3 : ℝ) ^ l) :
    x ∈ (baseWindow d l).nbhd a := by
  have h0 := (baseWindow d l).centre_mem_carrier
  rw [show matVecMul ((baseWindow d l).rot : Mat d) (baseWindow d l).centre = 0 from
    Matrix.mulVec_zero _] at h0
  refine ⟨0, h0, ?_⟩
  rw [sub_zero]
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)
  refine (vecNorm_le_sqrt_dim_mul_norm _).trans_lt ((mul_lt_mul_of_pos_left h hd).trans_eq ?_)
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

/-- The size of a shell on the window, from its size on a larger set. -/
private theorem windowShellSize_le_of_sup {γ H : ℝ} (hH : 0 ≤ H) {k : ℤ} {w : Window d} {V : Set (Vec d)}
    (hV : w.nbhd (rhoC d + 3) ⊆ V) {j : ShellField d}
    (h : countShellSup γ k V j ≤ ENNReal.ofReal H) : windowShellSize γ k w j ≤ 2 * H := by
  have h1 : sSup ((fun x ↦ ShellField.matrixDerivativeNorm (ShellField.deriv j x)) ''
      w.nbhd (rhoC d + 3)) ≤ (3 : ℝ) ^ (γ * k - k) * H :=
    Real.sSup_le (fun _ ⟨x, hx, h2⟩ ↦ h2 ▸ (countShellSup_bounds hH h (hV hx)).2.1) (by positivity)
  have h2 : sSup ((fun x ↦ ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x)) ''
      w.nbhd (rhoC d + 3)) ≤ (3 : ℝ) ^ (γ * k - 2 * k) * H :=
    Real.sSup_le (fun _ ⟨x, hx, h2⟩ ↦ h2 ▸ (countShellSup_bounds hH h (hV hx)).2.2) (by positivity)
  have h3 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * ((3 : ℝ) ^ (γ * k - k) * H)) = H := by
    rw [← Real.rpow_intCast, ← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    ring_nf
    rw [Real.rpow_zero, one_mul]
  have h4 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ (2 * k) * ((3 : ℝ) ^ (γ * k - 2 * k) * H)) = H := by
    rw [← Real.rpow_intCast, ← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    push_cast
    ring_nf
    rw [Real.rpow_zero, one_mul]
  unfold windowShellSize
  rw [mul_add, two_mul H]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)).trans_eq h3
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
      (by positivity)).trans_eq h4

/-- The weighted sum of the shells above the scale of the root window. -/
theorem windowShellSum_le_of_shellSup [NeZero d] {γ H : ℝ} (hγ : γ ≤ 1 / 2) (hH : 0 ≤ H) {l m : ℤ}
    {V : Set (Vec d)} (hV : (baseWindow d l).nbhd (rhoC d + 3) ⊆ V) {ω : ℤ → ShellField d}
    (hω : ∀ k, l < k → k ≤ m → countShellSup γ k V (ω k) ≤ ENNReal.ofReal H) :
    windowShellSum γ m (baseWindow d l) ω ≤ 6 * H := by
  have h1 := sum_le_of_geometric (F := Finset.Ioc l m) (k₀ := l) (A := 2 * H)
    (ρ := (3 : ℝ) ^ (-(1 / 2) : ℝ))
    (f := fun k ↦ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - l))) * windowShellSize γ k (baseWindow d l) (ω k))
    (fun k hk ↦ (Finset.mem_Ioc.1 hk).1.le) (by positivity) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) fun k hk ↦ ?_
  · refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left inv_one_sub_three_rpow_le (show 0 ≤ 2 * H by positivity)
    linarith only [this]
  · obtain ⟨h2, h3⟩ := Finset.mem_Ioc.1 hk
    have h4 : windowShellSize γ k (baseWindow d l) (ω k) ≤ 2 * H := windowShellSize_le_of_sup hH hV (hω k h2 h3)
    have h5 : (((k - l).toNat : ℕ) : ℝ) = (k : ℝ) - l := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by lia), Int.cast_sub]
    have h6 : (0 : ℝ) ≤ (k : ℝ) - l := by rw [← h5]; positivity
    have h7 := three_rpow_le_geometric (a := -((1 - γ) * ((k : ℝ) - l))) (b := 0) (n := (k - l).toNat) (by
      rw [h5]
      have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - γ by linarith only [hγ]) h6
      linarith only [this])
    rw [Real.rpow_zero, one_mul] at h7
    rw [mul_comm (2 * H)]
    exact mul_le_mul h7 h4 (windowShellSize_nonneg _ _ _ _) (by positivity)

/-- **The forcing of the shells above the root window** (`12-order.tex:396`). -/
theorem exists_bandForcing_size_le [NeZero d] {cstar ε₀ δcnt CX : ℝ} (hcstar : 0 < cstar)
    (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ H C : ℝ, 8 ≤ H ∧ 1 ≤ C ∧ ∀ S : ℝ, 0 < S → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, H ≤ (h : ℝ) → ∀ T : Finset ℤ, IsMarkedScales h T → ∀ l m : ℤ, l ≤ m →
      ∀ ω : ℤ → ShellField d, windowShellSum γ m (baseWindow d l) ω ≤ S →
      ∀ Y : ℝ, 0 ≤ Y → rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (baseWindow d l) l ω ≤
        ENNReal.ofReal Y →
      ∀ u : H1Function (cube (0 : Vec d) (l + 1)),
        IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 (l + 1)) u 0 →
      sizeDelta (sigmaBar M) l (cube 0 l)
        (fun p ↦ (u p - volumeAverage (cube 0 l) u) • bandForcing ω m l p) ≤
          ENNReal.ofReal (C * Real.sqrt γ * S * Y * cubeOscillation (cube 0 (l + 1)) (l + 1) u.toFun) := by
  obtain ⟨γ₁, hγ₁, t₀, H, Cr, ht₀, hH, hCr, hreg⟩ := hTriple
  obtain ⟨γ₂, hγ₂, Cd, hCd, hdrift⟩ := exists_twoLevel_skew_drift d hcstar
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₃, hγ₃, hdiff⟩ := hdiff cstar hcstar
  refine ⟨H, Cd * Cr * Real.exp CX, hH, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCd hCr) (Real.one_le_exp (zero_le_one.trans hCX)), fun S hS ↦ ?_⟩
  set A : ℝ := 3 / 2 * cstar ^ (-(1 / 2 : ℝ)) with hA
  have hA0 : 0 < A := by positivity
  have hq0 : 0 < t₀ / (A * S) := div_pos ht₀.1 (by positivity)
  refine ⟨min γ₁ (min γ₂ (min γ₃ ((t₀ / (A * S)) ^ 2))),
    lt_min hγ₁.1 (lt_min hγ₂.1 (lt_min hγ₃.1 (by positivity))), ?_⟩
  intro M γ hM hγ h hh T hT l m hlm ω hSω Y hY hcount
  obtain ⟨hg1, hγ⟩ := le_min_iff.1 hγ
  obtain ⟨hg2, hγ⟩ := le_min_iff.1 hγ
  obtain ⟨hg3, hg4⟩ := le_min_iff.1 hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  -- the root window is not rotated
  suffices key : ∀ W : Set (Vec d), W = cube 0 (l + 1) → ∀ u : H1Function W,
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) W u 0 →
      sizeDelta (sigmaBar M) l (cube 0 l)
        (fun p ↦ (u p - volumeAverage (cube 0 l) u) • bandForcing ω m l p) ≤
          ENNReal.ofReal (Cd * Cr * Real.exp CX * Real.sqrt γ * S * Y * cubeOscillation W (l + 1) u.toFun) from
    key _ rfl
  intro W hW
  obtain rfl : W = rotCube (1 : Mat d) 0 (l + 1) := hW.trans (compare_rotCube_one ..).symm
  intro u hu
  have hq (Q : Set (Vec d)) (hQ : Q ⊆ (baseWindow d l).nbhd (rhoC d + 3)) {σ : ℝ} (hσ : 0 < σ) :
      IsSkewW2Infty Q (shellBand ω l m) ∧ skewSize σ l Q (shellBand ω l m) ≤
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) * S) := by
    obtain ⟨h1, h2⟩ := leaf_skewSize_of_perturbation (windowShellSum_nonneg γ m (baseWindow d l) ω) hσ
      (shellBand_mem_perturbations_of_le γ (baseWindow d l) hlm ω) (le_refl l) hQ
    exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSω (by positivity)))⟩
  have hrho : (16 : ℝ) ≤ rhoC d := by
    unfold rhoC rho2
    have : (0 : ℝ) ≤ 3 ^ cG d := by positivity
    linarith only [this]
  have h3l : (0 : ℝ) < 3 ^ l := by positivity
  have hball (j : ℤ) (hj : j ≤ l + 1) : cube (0 : Vec d) j ⊆ (baseWindow d l).nbhd (rhoC d + 3) := by
    intro x hx
    have h1 := mem_cube_iff_norm_sub_lt.1 hx
    rw [sub_zero] at h1
    refine mem_nbhd_baseWindow (h1.trans_le ?_)
    have h2 : (3 : ℝ) ^ j ≤ 3 ^ (l + 1) := zpow_le_zpow_right₀ (by norm_num) hj
    rw [zpow_add_one₀ (by norm_num)] at h2
    nlinarith only [h2, h3l, hrho]
  have hσ : 0 < (sigmaBar M l : ℝ) := (Annealed.sigmaBar M l).2
  -- the localized regularity
  have hgap (s : ℤ) (hs : s ∈ T) (t : ℤ) (ht : t ∈ T) (hst : s < t) : (h : ℝ) ≤ (t : ℝ) - s := by
    have h1 := hT s hs t ht hst.ne
    rw [abs_of_neg (sub_neg.2 hst), neg_sub] at h1
    exact_mod_cast h1
  have hthr : regularityThreshold T l h ε₀ = countThreshold ε₀ h T l := by
    funext i
    unfold regularityThreshold countThreshold
    refine congrArg (fun z ↦ ε₀ * (1 + z)) (Finset.sum_congr (Finset.filter_congr fun t _ ↦ ?_)
      fun t _ ↦ ?_)
    · exact and_congr_left' (by exact_mod_cast Iff.rfl)
    · rw [Int.cast_sub, neg_div]
  have hsmall : (sigmaBar M l : ℝ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) * S ≤ t₀ := by
    have h1 := ((hdiff γ M hM).2 hg3 l l le_rfl).2.2
    have h2 : Real.sqrt γ ≤ t₀ / (A * S) := Real.sqrt_le_iff.2 ⟨hq0.le, hg4⟩
    calc _ ≤ A * Real.sqrt γ * S := mul_le_mul_of_nonneg_right h1 hS.le
      _ = Real.sqrt γ * (A * S) := by ring
      _ ≤ t₀ := (le_div_iff₀ (by positivity)).1 h2
  have hK := hq (rotCube 1 0 (l + 1)) (by rw [compare_rotCube_one]; exact hball _ le_rfl) hσ
  have hu' : IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu l ω y + shellBand ω l m y)
      (rotCube 1 0 (l + 1)) u 0 := by
    have he : (fun y ↦ coeffField M.nu l ω y + shellBand ω l m y) = coeffField M.nu m ω :=
      funext fun y ↦ (coeffField_eq_add_shellBand M.nu ω l m y).symm
    exact he.symm ▸ hu
  have hloc := (hreg γ M hM hg1 h hh T hgap (le_refl l) 1 (one_mem _) 0
    (matVecMul ((baseWindow d l).rot : Mat d) ⁻¹' (baseWindow d l).nbhd (rhoC d)) (fun x hx ↦ by
      rw [Set.mem_preimage, show matVecMul ((baseWindow d l).rot : Mat d) x = x from Matrix.one_mulVec x]
      rw [Set.mem_ofPred, sub_zero] at hx
      exact mem_nbhd_baseWindow (hx.trans_le (by nlinarith only [h3l, hrho])))
    ω _ hK.1 (.inr (hK.2.trans (ENNReal.ofReal_le_ofReal hsmall))) 0 MemLp.zero u hu' 1 le_rfl).2
  set X := windowCount M.nu (sigmaBar M) δcnt ε₀ h T (baseWindow d l) l ω with hX
  have hXeq : badScaleCount M.nu (fun k ↦ (Annealed.sigmaBar M k : ℝ)) T 1 ω l l
      (matVecMul ((baseWindow d l).rot : Mat d) ⁻¹' (baseWindow d l).nbhd (rhoC d)) δcnt
      (regularityThreshold T l h ε₀) = X := by rw [hthr]; rfl
  have hXtop : X ≠ ⊤ := by
    intro ht
    rw [rootCountExp, countExponential, ← hX, ite_eq_left ht] at hcount
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hcount)
  have hXY : Real.exp (CX * X.toReal) ≤ Y := by
    rw [rootCountExp, countExponential, ← hX, ite_eq_right hXtop] at hcount
    exact (ENNReal.ofReal_le_ofReal_iff hY).1 hcount
  have hzero : sizeDelta (fun k ↦ (Annealed.sigmaBar M k : ℝ)) (l + 1) (rotCube 1 0 (l + 1))
      (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (sizeDelta_smul (fun k ↦ (Annealed.sigmaBar M k : ℝ)) (l + 1) (rotCube 1 0 (l + 1)) 0
        (0 : Vec d → Vec d))
  set O := cubeOscillation (rotCube (1 : Mat d) 0 (l + 1)) (l + 1) u.toFun with hO
  have hO0 : 0 ≤ O := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hE0 : 0 ≤ Real.exp (CX * (X.toReal + 1)) * O := by positivity
  simp only [hXeq, normalizedSize, hzero, hXtop, ite_false, mul_zero, add_zero,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hloc
  rw [← hO, ENNReal.toReal_ofReal hE0] at hloc
  obtain ⟨v, hv, hae, hholder, hbdd⟩ := hloc ENNReal.ofReal_ne_top
  obtain ⟨hv, hae, hholder, hbdd⟩ := regularity_representative_on_topCube (one_mem _) 0 l u.toFun v _
    hv hae hholder hbdd
  -- the drift
  have hQ := hq (rotCube 1 0 l) (by rw [compare_rotCube_one]; exact hball _ (by lia)) one_pos
  rw [inv_one, one_mul] at hQ
  have hforce := hdrift M hM hg2 1 (one_mem _) 0 l v hv _ hQ.1
    (mul_nonneg (zero_le_one.trans hCr) hE0) hS.le hholder hbdd hQ.2 1 (one_mem _) 0 l le_rfl subset_rfl
  have havg : volumeAverage (rotCube 1 0 l) v = volumeAverage (rotCube 1 0 l) u := by
    simp only [volumeAverage, integral_congr_ae hae]
  have hfun : (fun p ↦ (v p - volumeAverage (rotCube 1 0 l) v) • skewFieldDiv (shellBand ω l m) p)
      =ᵐ[volume.restrict (rotCube 1 0 l)]
        fun p ↦ (u p - volumeAverage (rotCube 1 0 l) u) • bandForcing ω m l p := by
    filter_upwards [hae] with p hp
    rw [havg, hp]
    rfl
  rw [twoLevel_sizeDelta_congr_ae _ l hfun, compare_rotCube_one] at hforce
  refine hforce.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one]
  have hexp : Real.exp (CX * (X.toReal + 1)) ≤ Real.exp CX * Y := by
    rw [mul_add, mul_one, add_comm, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hXY (Real.exp_nonneg _)
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr
  calc _ ≤ Cd * Real.sqrt γ * S * (Cr * (Real.exp CX * Y * O)) := by gcongr
    _ = _ := by ring

end QuenchedIntermittency.OrderLowerFinal
