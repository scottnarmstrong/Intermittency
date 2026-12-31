module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn

import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Grid
import IntermittentField.Exponents.Joining.Main.Nu
import IntermittentField.Exponents.Joining.WindowB.Window
import IntermittentField.Exponents.Oscillation.Sum.Main
import IntermittentField.Ext.Scale.Eta
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Paths.Cells.Arith
import ScalarMultifractal.Paths.Cells.Oscillation
import ScalarMultifractal.Paths.Rate.Depth

/-!
# One step of the recursion for the cells, at a positive viscosity

`sections/12-paths.tex:58-62`. The window bound of *The intermittent field* (11.21) at the viscosity `ν`, averaged
over its windows, bounds `𝒮^ν_p(0; -N)` by `𝒮^ν_p(-N₁; -N)` times the oscillation moments of `u^ν_0` at the depth
`N₁`, up to powers of `N`. For `N₁ = ⌊θN⌋` with `θ` small, the selection estimate replaces `u^ν_0` by `u⁰_0`, and *The
intermittent field*, Lemma 11.5, bounds the oscillation moments by `𝒮⁰_p(N₁ - g)`. The powers of `N` are absorbed by
`3^{δN₁}`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Paths.Cells

/-- The weights of the points `z_*` add up to at most `9^d`: there are at most `3^{Jd}` points in `□_0`. -/
private theorem sum_exjmain_w_le {d : ℕ} {N₁ l : ℤ} (h₁ : 2 ≤ N₁) {k : ℕ} (hk : (k : ℤ) ≤ N₁)
    (hZ : ∀ m ∈ exjmain_Z d N₁ k, cube (latticePt (-(N₁ - k)) m) l ⊆ cube 0 0) :
    ∑ m ∈ exjmain_Z d N₁ k, exjmain_w d N₁ k m ≤ 9 ^ d := by
  have hfin := finite_cellIndex d (-(N₁ - k)) 0
  have hcard : (exjmain_Z d N₁ k).card ≤ 3 ^ (d * (N₁ - k).toNat) := by
    have h := TwoLevel.ncard_cellIndex_eq_pow (d := d) (by omega : -(N₁ - (k : ℤ)) ≤ 0)
    rw [zero_sub, neg_neg, Set.ncard_eq_toFinset_card _ hfin] at h
    refine h ▸ Finset.card_le_card fun m hm ↦ hfin.mem_toFinset.2 (ivcells_mem_cellIndex.2 (hZ m hm ?_))
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  refine (Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ exjmain_w_le d h₁ k m).trans ?_
  have e : (3 : ℝ) ^ (d * (N₁ - k).toNat) * (3 : ℝ) ^ (-((N₁ - k) * d : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ N₁ - (k : ℤ)), mul_comm, add_neg_cancel, zpow_zero]
  rw [nsmul_eq_mul]
  calc _ ≤ (3 : ℝ) ^ (d * (N₁ - k).toNat) * ((9 : ℝ) ^ d * (3 : ℝ) ^ (-((N₁ - k) * d : ℤ))) := by
        gcongr
        exact_mod_cast hcard
    _ = 9 ^ d := by rw [mul_left_comm, e, mul_one]

/-- **One step.** If `𝒮⁰_p(J) ≤ 3^{aJ}` for large `J` and `y > a`, then every large depth is `N = N₁ + N₂` such that, for
every viscosity `ν ≤ b 3^{-γN}` which satisfies the molecular condition at `-N`, a bound `𝒮^ν_p(-N₁; -N) ≤ B` with `B ≥ 1`
gives `𝒮^ν_p(0; -N) ≤ B 3^{yN₁}`. -/
theorem exists_structureFn_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ a : ℝ, 0 ≤ a → (∃ N₀ : ℤ, ∀ (N : ℤ) (hN : 2 ≤ N), N₀ ≤ N →
      inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal ((3 : ℝ) ^ (a * N))) →
    ∀ y : ℝ, a < y → ∀ b : ℝ, 0 < b →
    ∃ N₀ : ℤ, ∀ N : ℤ, N₀ ≤ N → ∃ (N₁ N₂ : ℤ) (_ : 2 ≤ N₁) (h₂ : 2 ≤ N₂), N = N₁ + N₂ ∧
      ∀ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ν.1 ≤ b * (3 : ℝ) ^ (-(γ * (N₁ + N₂))) → ∀ B : ℝ, 1 ≤ B →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (-N₁) (-(N₁ + N₂)) (by omega) ≤ ENNReal.ofReal B →
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N₁ + N₂)) (by omega) ≤
        ENNReal.ofReal (B * (3 : ℝ) ^ (y * N₁)) := by
  obtain ⟨jd, cd, -, -, c₁, γ₁, hc₁, hγ₁, HW⟩ := exjwin_window d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, hγ₂, hc₂, HS⟩ := exosc_sum d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, HI⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HT⟩ := ivscale_eta_exists d hd cstar hcstar.1
  obtain ⟨γ₅, hγ₅, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₆, hγ₆, -, HB⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  refine ⟨min c₁ c₂, min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ γ₆)), by positivity, by positivity,
    fun γ hγ hle p hp hpc M hM hrot e' he a ha hS₀ y hy b hb ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := (HB γ hγ hle₆).1
  have hR : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
  have hp0 : 0 < p := by linarith
  obtain ⟨Cw, hCw, HW⟩ := HW (γ := γ) (p := p)
    ⟨hγ, hle₁, hp, hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)⟩
  obtain ⟨Co, hCo, HS⟩ := HS γ hγ hle₂ p hp (hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)) (jd + 4)
    (9 ^ d) (one_le_pow₀ (by norm_num))
  obtain ⟨_, _, κ', Cs, -, -, hκ', HI⟩ := HI γ hγ hle₃
  obtain ⟨s₀, hs₀, -⟩ := HT γ hγ hle₄ M hM
  obtain ⟨-, hsel, -⟩ := HI M hM hrot s₀ fun m ↦ (hs₀ m).2.1
  obtain ⟨_, -, HL⟩ := HL γ hγ hle₅
  have hu := (HL M hM hrot).1
  obtain ⟨J₀, hS₀⟩ := hS₀
  have hs := (hs₀ 0).1
  set Cs' : ℝ := max Cs 1
  have hCs' : 0 < Cs' := lt_max_of_lt_right one_pos
  set D : ℝ := 9 ^ d * (Cs' * (b / s₀ 0) ^ (κ' / p)) ^ p
  have hD : 0 ≤ D := by positivity
  set H : ℕ := (blockLength κ γ).toNat with hH
  set q : ℝ := ((d : ℝ) + γ) * p / 2 with hq
  set θ : ℝ := min (1 / 2) (γ * κ' / p) with hθ
  have hκ0 := hκ'.1
  have hθ0 : 0 < θ := by positivity
  set R : ℕ := cd + J₀.toNat + 2 with hRd
  -- the conditions on the depth
  have e1 := eventually_const_mul_rpow_le
    (A := (d : ℝ) ^ p * (Cw * 2 ^ p * (Co + D) + Cw) * ((3 : ℝ) ^ ((H : ℝ) + 1)) ^ q)
    (a := 30 * p + 2 * q) (by positivity) (by positivity) (sub_pos.2 hy) hθ0
  have e2 := eventually_const_mul_rpow_le (A := (3 : ℝ) ^ (R : ℝ) * (3 : ℝ) ^ ((H : ℝ) + 1)) (a := 2) (by positivity)
    (by norm_num) one_pos hθ0
  have e3 := ((Rate.tendsto_const_mul_rpow_mul_three_rpow_neg b 0 hγ).comp
    (tendsto_intCast_atTop_atTop (R := ℝ))).eventually (ge_mem_nhds hs)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (eventually_ge_atTop (2 * (H : ℤ) + 4)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN₀ N hN
  have hNr : 2 * (H : ℝ) + 4 ≤ N := by exact_mod_cast h4
  have hN0 : (0 : ℝ) ≤ N := by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = ⌊θ * N⌋ := ⟨_, rfl⟩
  have hN₁θ : (N₁ : ℝ) ≤ θ * N := hN₁ ▸ Int.floor_le _
  rw [← hN₁] at h1 h2
  simp only [Function.comp_apply, Real.rpow_zero, mul_one] at h3
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (H : ℤ) + ⌈2 * Real.logb 3 ((N : ℝ) + 2)⌉ :=
    ⟨_, Int.toNat_of_nonneg (add_nonneg (Int.natCast_nonneg _) (Int.ceil_nonneg
      (mul_nonneg zero_le_two (Real.logb_nonneg (by norm_num) (by linarith)))))⟩
  have hkR : (k : ℝ) = (H : ℝ) + (⌈2 * Real.logb 3 ((N : ℝ) + 2)⌉ : ℝ) := by
    exact_mod_cast congrArg (Int.cast (R := ℝ)) hk
  have hgap : (3 : ℝ) ^ (k : ℝ) ≤ (3 : ℝ) ^ ((H : ℝ) + 1) * ((N : ℝ) + 3) ^ (2 : ℝ) := hkR ▸ three_rpow_gap_le hN0
  have hkN : (k : ℤ) + R ≤ N₁ := by
    have h5 : (3 : ℝ) ^ ((R : ℝ) + k) ≤ (3 : ℝ) ^ (1 * (N₁ : ℝ)) := by
      rw [Real.rpow_add (by norm_num)]
      exact (mul_le_mul_of_nonneg_left hgap (by positivity)).trans ((mul_assoc _ _ _).symm.trans_le h2)
    have h6 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).1 h5
    have h7 : (k : ℝ) + R ≤ N₁ := by linarith
    exact_mod_cast h7
  have h₁ : 2 ≤ N₁ := by omega
  have h₂ : (H : ℤ) + 2 ≤ N - N₁ := by
    have h5 : θ * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0
    have h6 : (H : ℝ) + 2 ≤ N - N₁ := by linarith
    exact_mod_cast h6
  obtain ⟨N₂, rfl⟩ : ∃ N₂, N = N₁ + N₂ := ⟨N - N₁, by ring⟩
  rw [add_sub_cancel_left] at h₂
  push_cast at h1 h3 hk hgap hN₁θ hN0
  refine ⟨N₁, N₂, h₁, by omega, rfl, fun ν hmol hνb B hB hSB ↦ ?_⟩
  set Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hMν
  set T : ℝ := ((N₁ + N₂ : ℝ) + 3) ^ (30 * p) * (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2) with hT
  have hN3 : 1 ≤ (N₁ + N₂ : ℝ) + 3 := by linarith
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hN3 (by positivity))
    (Real.one_le_rpow (by norm_num) (by positivity))
  have hTle : T ≤ ((3 : ℝ) ^ ((H : ℝ) + 1)) ^ q * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p + 2 * q) := by
    have h5 : (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2) = ((3 : ℝ) ^ (k : ℝ)) ^ q := by
      rw [← Real.rpow_mul (by norm_num), hq]; congr 1; ring
    have h6 := Real.rpow_le_rpow (by positivity) hgap (by positivity : 0 ≤ q)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (x := (N₁ + N₂ : ℝ) + 3) (by linarith)] at h6
    rw [hT, h5, Real.rpow_add (x := (N₁ + N₂ : ℝ) + 3) (by linarith)]
    exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)
  -- the window bound at the viscosity `ν`
  have hwin := fun (e : Fin d) (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 N₁.toNat) ↦
    HW Mν hM hrot N₁ N₂ h₁ (by omega) h₂ (by rw [← hk]; omega) hmol e' (Pi.single e 1) he (by simp [Book.Ch02.vecNorm])
      (childWindow N₁.toNat (baseWindow d 0) z) rfl (by simp only [childWindow, baseWindow]; omega)
      (exjmain_child_cube h₁ hz) (exjmain_zs k z) (by rw [← hk]; exact exjmain_zs_dist h₁ k z)
  simp only [← hk, Int.cast_natCast, mul_assoc Cw, ← hT] at hwin
  obtain ⟨hZ, hbd⟩ := exjmain_nu_bound Mν h₁ (by omega) e' (by linarith) k jd _ _ _ hwin
  refine hbd.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun e _ ↦ add_le_add (mul_le_mul' (mul_le_mul' le_rfl hSB) ?_)
    le_rfl)).trans (step_constants_le (Nat.pos_of_neZero d) (J := ((N₁ - k : ℤ) : ℝ)) hCw hCo hD hT1 hB ha
      (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by exact_mod_cast (by omega : 0 ≤ N₁)) ?_))
  · -- the oscillations at the viscosity `ν`
    have hball : Metric.ball (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun x hx ↦ by
      rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
      linarith [mem_ball_zero_iff.1 hx]
    have hsub := fun m hm ↦ (hZ m hm).trans hball
    have hξ : Book.Ch02.vecNorm (Pi.single e 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
    refine (lintegral_sum_oscillation_le M hp0 (hu.mono fun ω hω ↦ (hω 0 (Pi.single e 1)).1) ν (exjmain_Z d N₁ k)
      (exjmain_w d N₁ k) (fun m ↦ latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k))
      (by positivity) (fun m _ ↦ exjmain_w_nonneg d N₁ k m) (sum_exjmain_w_le h₁ (by omega) hsub) hsub).trans ?_
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · exact (HS M hM hrot e' (Pi.single e 1) he hξ (N₁ - k) (by omega) _ _ fun m hm ↦
        ⟨exjmain_w_nonneg d N₁ k m, exjmain_w_le d h₁ k m, hZ m hm⟩).trans (mul_le_mul' le_rfl (hS₀ _ _ (by omega)))
    · have hνs : ν.1 ≤ s₀ 0 := hνb.trans h3
      have h5 := hsel 0 (Pi.single e 1) ν hνs p (by linarith)
      rw [hξ, zpow_zero, mul_one, mul_one] at h5
      have h6 := osc_moment_le (P := M.P.toMeasure) (O := fun ω ↦ ivlim_osc 0 (Pi.single e 1) ω ν.1)
        (l := ((-(((jd + 4 : ℕ) : ℤ) - (N₁ - k)) : ℤ) : ℝ)) (by positivity : (0 : ℝ) < 9 ^ d) hp0 hκ0 hCs' hs hb ν.2
        (h5.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (div_nonneg ν.2.le hs.le) _)))) hνb
        (hN₁θ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0))
        (by exact_mod_cast (by push_cast; omega : -(((jd + 4 : ℕ) : ℤ) - (N₁ - k)) ≤ N₁))
      rwa [Real.rpow_intCast] at h6
  · refine le_trans ?_ h1
    rw [mul_assoc (_ * _)]
    exact mul_le_mul_of_nonneg_left hTle (by positivity)

end ScalarMultifractal.Paths.Cells
