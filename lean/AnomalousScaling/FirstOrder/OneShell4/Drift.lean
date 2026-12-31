module

public import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import all AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.LocalStability.Far.Drift
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Box
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Size and variation of the upper-band drift

The pointwise estimate of AZ 13:401 follows by summing the geometrically
decaying sizes of the shells above the child scale.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open AnomalousScaling.LocalStability (shellSum exists_loc_far_drift_le)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

/-- Uniform size and Lipschitz bounds for the common upper-band drift of AZ 13:401. -/
theorem exists_oneShell_band_drift_le (d : ℕ) [NeZero d] {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (Nstar : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d), IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ M.gamma → ∀ L' L m : ℤ,
        L' ≤ L → L ≤ m → m - L' ≤ (Nstar : ℤ) * h →
      ∀ (z : Vec d), cube z L ⊆ cube (0 : Vec d) m →
      ∀ {Ω : Type*} (J : Fin 3 × ℤ → Ω → ShellField d) (i : Fin 3) (a : Ω),
        let ω := fun k ↦ J (i, k) a
        Cutoff.LowerTailGood ω →
        let Z := (oneShellMaximum M.gamma L' m J a).toReal
        let A := C * sigmaBar M L' * √M.gamma * Z
        (∀ x ∈ cube z L, vecNorm (bandForcing ω m L x) ≤ A * (3 : ℝ) ^ (-L)) ∧
        ∀ x ∈ cube z L, ∀ y ∈ cube z L,
          vecNorm (bandForcing ω m L x - bandForcing ω m L y) ≤
            A * (3 : ℝ) ^ (-(2 * L)) * vecNorm (x - y) := by
  obtain ⟨Cd, γd, hCd, hγd, Hd⟩ := exists_loc_far_drift_le d hc
  obtain ⟨Cs, γs, hCs, hγs, Hs⟩ := fo_input d hc hκ hκ1 Nstar
  let r : ℝ := (3 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let T := (1 - r)⁻¹
  have hT : 0 < T := inv_pos.2 (sub_pos.2 hr1)
  refine ⟨(Cd + 1) * (1 + Cs) * T, min γd γs, by positivity, lt_min hγd hγs, ?_⟩
  intro M hM hγ h hh L' L m hL hLm hm z hz Ω J i a₀ ω hω Z A
  let S := cube z L
  let Q := fun k ↦ foNbhd k (cube (0 : Vec d) m)
  let Zₙ := oneShellMaximum M.gamma L' m J a₀
  have hS := (isBox_cube z L).isBounded
  have hSc := (isBox_cube z L).isDomain.convex
  have hnegSize (k : ℤ) (hk : k ≤ m) (K : ShellField d) :
      Root.shellSize M.gamma k (Q k) K ≠ ⊤ := by
    have hQ := (isBox_cube (0 : Vec d) (m + 2)).isBounded.subset
      (foNbhd_subset_cube_add_two (0 : Vec d) hk)
    have h0 := chain_shellSize_ne_top k K hQ
    simp only [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h0
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0
  have hZ : Zₙ ≠ ⊤ := by
    exact iSup_ne_top fun p : Fin 3 × Finset.Ioc L' m ↦
      hnegSize p.2 (Finset.mem_Ioc.1 p.2.property).2 (J (p.1, p.2) a₀)
  have hSsub (k : ℤ) : S ⊆ Q k := fun x hx ↦ by
    refine ⟨x, hz hx, 0, ?_, add_zero x⟩
    exact fun i _ ↦ ⟨neg_lt_zero.2 (zpow_pos three_pos _), zpow_pos three_pos _⟩
  have hZbound (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      (Root.shellSize M.gamma k S (ω k)).toReal ≤ Z := by
    apply ENNReal.toReal_mono hZ
    refine le_trans ?_ (shellSize_le_oneShellMaximum M.gamma
      J i (Finset.mem_Ioc.2 ⟨hL.trans_lt (Finset.mem_Ioc.1 hk).1, (Finset.mem_Ioc.1 hk).2⟩) a₀)
    exact mul_le_mul' le_rfl (iSup₂_le fun x hx ↦ le_iSup₂
      (f := fun x _ ↦ ENNReal.ofReal (Root.shellWeight k (ω k) x)) x (hSsub k hx))
  let a (k : ℤ) := (3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - L))
  let n (k : ℤ) := (k - L).toNat
  have hn (k : ℤ) (hk : k ∈ Finset.Ioc L m) : (n k : ℤ) = k - L :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hk).1.le)
  have hsum : ∑ k ∈ Finset.Ioc L m, a k ≤ T := by
    classical
    calc
      _ ≤ ∑ k ∈ Finset.Ioc L m, r ^ n k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hcast : (n k : ℝ) = (k : ℝ) - L := by exact_mod_cast hn k hk
        have hdiff : 0 ≤ (k : ℝ) - L := sub_nonneg.2 (by exact_mod_cast (Finset.mem_Ioc.1 hk).1.le)
        dsimp only [a, r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three, hcast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hsmall := M.shellPrefix.gamma_le_quarter
        nlinarith only [mul_nonneg (show 0 ≤ 1 / 4 - M.gamma by linarith only [hsmall]) hdiff]
      _ ≤ T := by
        rw [← Finset.sum_image (g := n) (f := fun p : ℕ ↦ r ^ p)
          (fun x hx y hy hxy ↦ by
            have he := congrArg (fun p : ℕ ↦ (p : ℤ)) hxy
            rw [hn x hx, hn y hy] at he
            omega)]
        exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq
          (tsum_geometric_of_lt_one hr0 hr1)
  have hF : shellSum M.gamma (fun k ↦ (Root.shellSize M.gamma k S (ω k)).toReal) L m ≤ T * Z := by
    unfold shellSum
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hZbound k hk)
      (Real.rpow_nonneg zero_le_three _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum ENNReal.toReal_nonneg
  have hLrange : |L - L'| ≤ (Nstar : ℤ) * h := by rw [abs_of_nonneg (sub_nonneg.2 hL)]; omega
  obtain ⟨-, hcmp, hsmall, -⟩ := Hs M hM.2.1 (hγ.trans (min_le_right _ _)) h hh L' L hLrange
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hhγ : (h : ℝ) * √M.gamma ≤ 1 := by
    apply le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 hγ0)
    rw [mul_one, ← mul_assoc, mul_comm (√M.gamma) (h : ℝ), mul_assoc,
      Real.mul_self_sqrt hγ0.le, mul_comm]
    exact hsmall
  have hγhh : M.gamma * (h : ℝ) ^ 2 ≤ 1 := by
    have he := pow_le_pow_left₀ (by positivity) hhγ 2
    simpa only [one_pow, mul_pow, Real.sq_sqrt hγ0.le, mul_comm] using he
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hσ' : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hratio : sigmaBar M L ≤ (1 + Cs) * sigmaBar M L' := by
    have hcmp' : sigmaBar M L / sigmaBar M L' - 1 ≤ Cs :=
      (le_abs_self _).trans (hcmp.trans (by
        simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hγhh hCs.le))
    exact (div_le_iff₀ hσ').1 (by linarith only [hcmp'])
  obtain ⟨hfirst, hsecond⟩ := Hd M.gamma M hM (hγ.trans (min_le_left _ _))
    L L m le_rfl hLm ω hω S hS hSc
  simp only [sub_self, mul_zero, Real.rpow_zero, mul_one] at hfirst hsecond
  have ha : sigmaBar M L * (Cd * √M.gamma *
      shellSum M.gamma (fun k ↦ (Root.shellSize M.gamma k S (ω k)).toReal) L m) ≤ A := by
    have hF0 : 0 ≤ shellSum M.gamma (fun k ↦ (Root.shellSize M.gamma k S (ω k)).toReal) L m :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
    calc
      _ ≤ ((1 + Cs) * sigmaBar M L') * (Cd * √M.gamma * (T * Z)) :=
        mul_le_mul hratio (mul_le_mul_of_nonneg_left hF (by positivity))
          (mul_nonneg (by positivity) hF0) (by positivity)
      _ = Cd * ((1 + Cs) * sigmaBar M L' * √M.gamma * T * Z) := by ring
      _ ≤ (Cd + 1) * ((1 + Cs) * sigmaBar M L' * √M.gamma * T * Z) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (by positivity)
      _ = A := by dsimp only [A]; ring
  have hcanc (k : ℤ) {q B : ℝ} (H : (sigmaBar M L)⁻¹ * 3 ^ k * q ≤ B) :
      q ≤ (sigmaBar M L * B) * (3 : ℝ) ^ (-k) := by
    have H' := (inv_mul_le_iff₀ hσ).1 (by simpa only [mul_assoc] using H :
      (sigmaBar M L)⁻¹ * (3 ^ k * q) ≤ B)
    have H'' : q ≤ sigmaBar M L * B / (3 : ℝ) ^ k :=
      (le_div_iff₀ (zpow_pos three_pos _)).2 (by rw [mul_comm q]; exact H')
    simpa only [zpow_neg, div_eq_mul_inv] using H'' 
  constructor
  · intro x hx
    exact (hcanc L (hfirst x hx)).trans
      (mul_le_mul_of_nonneg_right ha (zpow_nonneg zero_le_three _))
  · intro x hx y hy
    refine (hcanc (2 * L) (hsecond x hx y hy)).trans ?_
    rw [← mul_assoc, mul_right_comm (sigmaBar M L * (Cd * √M.gamma *
      shellSum M.gamma (fun k ↦ (Root.shellSize M.gamma k S (ω k)).toReal) L m))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
      (zpow_nonneg zero_le_three _)) (Homogenization.Book.Ch02.vecNorm_nonneg _)

end AnomalousScaling.FirstOrder
