module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Exponents.Joining.WindowB.Window
public import IntermittentField.Exponents.Joining.Main.Nu
public import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Exponents.Oscillation.Sum.Main
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Inviscid.Limit.Dict

/-!
# Joining, Step 2: the average over the windows and `ν ↓ 0` (08:226)

`exjmain_step2`: with the window bound (e.ex.window) for every child of the base window, the tiling average
(`exjmain_nu_bound`), the limit `ν ↓ 0` (`exconv_limit`, `exosc_sum_limit`, `exjmain_limit`; the molecular condition
holds for small `ν`, `exjmain_eventually_molecular`) and (e.ex.oscsum) (`exosc_sum`, with `j_0 = j_d + 4`, `C_0 = 9^d`
and the points `z_*`), we get
`𝒮⁰_p(N) ≤ C (N+3)^{30p} 3^{(d+γ)gp/2} 𝒮⁰_p(N₂) 𝒮⁰_p(N₁ - g) + C`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The window average and inviscid limit with an explicit oscillation input. A
polynomial loss of order `q` in the oscillation estimate adds `q` to the joining loss. -/
theorem exjmain_step2_of_window_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ P q : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ P → 0 ≤ q →
    0 < (blockLength κ γ : ℝ) → ∀ (jd cd : ℕ) (Cw Co : ℝ), 0 < Cw → 0 < Co →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {p : ℝ}, 1 ≤ p → p ≤ P →
    (∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
      let h := (blockLength κ γ).toNat
      let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
      (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
      molecularRatio M.nu γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ →
        cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
      ∀ zs : Fin d → ℤ, (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
        cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
        ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
            (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
          ∂M.P.toMeasure ≤
          ENNReal.ofReal (Cw * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
            structureFn M e' p (-N₁) (-(N₁ + N₂)) (by omega) *
          ∫⁻ ω, ENNReal.ofReal (cubeOscillation
              (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
              (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
                (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
            ∂M.P.toMeasure +
          ENNReal.ofReal Cw) →
    (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (J : ℤ) (hJ : 2 ≤ J) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) (((jd + 4 : ℕ) : ℤ) - J))
            (((jd + 4 : ℕ) : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Co * ((J : ℝ) + 3) ^ q) * inviscidStructureFn M e' p J hJ) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂)
        (h₃ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)),
        ((blockLength κ γ).toNat : ℤ) + 2 ≤ N₂ →
        ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd ≤ N₁ →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C₁ * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p + q) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (((blockLength κ γ).toNat : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
              p / 2)) * inviscidStructureFn M e' p N₂ h₂ * inviscidStructureFn M e' p
              (N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ +
            ENNReal.ofReal C₁ := by
  obtain ⟨γ2, h2, HL⟩ := exosc_sum_limit d hd cstar hcstar.1
  obtain ⟨γ3, h3, HC⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ4, h4, HF⟩ := scale_face d hd cstar hcstar
  refine ⟨min γ2 (min γ3 γ4), lt_min h2 (lt_min h3 h4),
    fun {γ P q} hγ0 hγ1 hP hq hblpos jd cd Cw Co hCw hCo ↦ ?_⟩
  simp only [le_min_iff] at hγ1
  obtain ⟨hγ2', hγ3', hγ4'⟩ := hγ1
  set C₁ : ℝ := (d : ℝ) ^ P * Cw * Co + (d : ℝ) ^ P * Cw with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁0, fun {p} hp1 hpP Hw Ho ↦ ?_⟩
  intro M hM hrot e' he N₁ N₂ h₁ h₂ h₃ hN₂ hN₁
  have hp0 : 0 ≤ p := by linarith
  have hg0 : (0 : ℤ) ≤ ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    have : 0 ≤ Real.logb 3 ((N₁ : ℝ) + N₂ + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    have := Int.ceil_nonneg (show 0 ≤ 2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2) by positivity)
    positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ((blockLength κ γ).toNat : ℤ) +
      ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ := ⟨_, Int.toNat_of_nonneg hg0⟩
  have hkR : ((blockLength κ γ).toNat : ℝ) + (⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ : ℝ) = (k : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hk
    push_cast at this
    linarith
  revert h₃ hN₁
  rw [hkR, ← hk]
  intro h₃ hN₁
  have hT0 : (0 : ℝ) < ((N₁ + N₂ : ℝ) + 3) ^ (30 * p) * (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2) := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    positivity
  set T : ℝ≥0∞ := ENNReal.ofReal (((N₁ + N₂ : ℝ) + 3) ^ (30 * p) *
    (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2)) with hTdef
  have hTne : T ≠ 0 := by simp [hTdef, hT0]
  have hwin : ∀ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (-(N₁ + N₂) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ (a : Fin d) (z : Fin d → ℤ), z ∈ cellIndex d 0 N₁.toNat →
      cube ((3 : ℝ) ^ (-N₁ + k) • fun i ↦ (exjmain_zs k z i : ℝ)) (-N₁ + k + jd + 4) ⊆
        Metric.ball (0 : Vec d) (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p (childWindow N₁.toNat (baseWindow d 0) z)
          (exjGrad { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) ω)) ∂M.P.toMeasure ≤
        ENNReal.ofReal Cw * T *
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (-N₁) (-(N₁ + N₂)) (by omega) *
        ∫⁻ ω, ENNReal.ofReal (exjOsc { M with nu := ν.1, nu_pos := ν.2 }
            ((3 : ℝ) ^ (-N₁ + k) • fun i ↦ (exjmain_zs k z i : ℝ)) (-N₁ + k + jd + 4) (Pi.single a 1) ω) ^ p
          ∂M.P.toMeasure + ENNReal.ofReal Cw := by
    intro ν hmol a z hz
    have hw := Hw { M with nu := ν.1, nu_pos := ν.2 } hM hrot N₁ N₂ h₁ h₂
    dsimp only at hw
    rw [← hk] at hw
    simp only [Int.cast_natCast] at hw
    have e : ENNReal.ofReal (Cw * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
        (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2)) = ENNReal.ofReal Cw * T := by
      rw [hTdef, mul_assoc, ENNReal.ofReal_mul hCw.le]
    rw [e] at hw
    exact hw hN₂ hN₁ hmol e' (Pi.single a 1) he (by simp [vecNorm]) (childWindow N₁.toNat (baseWindow d 0) z) rfl
      (by simp only [childWindow, baseWindow]; omega) (exjmain_child_cube h₁ hz) (exjmain_zs k z)
      (exjmain_zs_dist h₁ k z)
  have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
    rintro a b rfl _ _
    rfl
  obtain ⟨-, hFace⟩ := HF γ hγ0 hγ4' M hM hrot e' he p hp1
  have hlow : ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN ≠ 0 := fun N hN h0 ↦ by
    have := hFace N hN
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (by positivity))
  set R : ℝ := ((N₁ + N₂ : ℝ) + 3) ^ q with hRdef
  have hTar : ENNReal.ofReal (C₁ * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p + q) *
      (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2)) = ENNReal.ofReal C₁ * T * ENNReal.ofReal R := by
    have hbase : 0 < (N₁ + N₂ : ℝ) + 3 := by
      have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
      have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
      linarith
    rw [hTdef, hRdef, Real.rpow_add hbase, ← ENNReal.ofReal_mul hC₁0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hRne : ENNReal.ofReal R ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, hRdef]
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    exact not_le.mpr (Real.rpow_pos_of_pos (by linarith) _)
  rw [hTar]
  by_cases hS2 : inviscidStructureFn M e' p N₂ h₂ = ⊤
  · rw [hS2, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (by simp [hC₁0]) hTne) hRne), ENNReal.top_mul (hlow _ h₃)]
    simp
  by_cases hSJ : inviscidStructureFn M e' p (N₁ - k) h₃ = ⊤
  · rw [hSJ, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp [hC₁0]) hTne) hRne) (hlow _ h₂))]
    simp
  -- the limit `ν ↓ 0`
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := ivlim_neBot
  have hmol := exjmain_eventually_molecular γ cstar (-(N₁ + N₂) + 2) (inv_pos.2 hblpos)
  have hν := hmol.mono fun ν hν ↦ exjmain_nu_bound { M with nu := ν.1, nu_pos := ν.2 } h₁ h₂ e' hp1 k jd
    (ENNReal.ofReal Cw * T) (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (-N₁) (-(N₁ + N₂))
      (by omega)) (ENNReal.ofReal Cw) (hwin ν hν)
  obtain ⟨ν₀, hZball, -⟩ := hν.exists
  have hZ' : ∀ m ∈ exjmain_Z d N₁ k, 0 ≤ exjmain_w d N₁ k m ∧
      exjmain_w d N₁ k m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-((N₁ - k) * d : ℤ)) ∧
      cube (latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k)) ⊆ Metric.ball (0 : Vec d) (1 / 4) :=
    fun m hm ↦ ⟨exjmain_w_nonneg d N₁ k m, exjmain_w_le d h₁ k m, hZball m hm⟩
  have hRJ : (((N₁ - k : ℤ) : ℝ) + 3) ^ q ≤ R := by
    refine Real.rpow_le_rpow ?_ ?_ hq
    · have hJ : (2 : ℝ) ≤ ((N₁ - k : ℤ) : ℝ) := by exact_mod_cast h₃
      linarith
    · push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ N₂ := by exact_mod_cast (show 0 ≤ N₂ by omega)
      linarith
  have hG0le : ∀ a : Fin d, ∫⁻ ω, ENNReal.ofReal (∑ m ∈ exjmain_Z d N₁ k, exjmain_w d N₁ k m *
      cubeOscillation (cube (latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k)))
        (((jd + 4 : ℕ) : ℤ) - (N₁ - k)) (inviscidSolution 0 (Pi.single a 1) ω) ^ p) ∂M.P.toMeasure ≤
      ENNReal.ofReal (Co * R) * inviscidStructureFn M e' p (N₁ - k) h₃ := fun a ↦
    (Ho M hM hrot e' (Pi.single a 1) he (by simp [vecNorm]) (N₁ - k) h₃ _ (exjmain_w d N₁ k) hZ').trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRJ hCo.le)) le_rfl)
  have hX := HC γ hγ0 hγ3' M hM hrot e' he p (by linarith) 0 (-(N₁ + N₂)) (by omega)
  have hS := HC γ hγ0 hγ3' M hM hrot e' he p (by linarith) (-N₁) (-(N₁ + N₂)) (by omega)
  rw [hcongr (0 - -(N₁ + N₂)) (N₁ + N₂) (by ring) _ (by omega)] at hX
  rw [hcongr (-N₁ - -(N₁ + N₂)) N₂ (by ring) _ h₂] at hS
  have hG := fun a : Fin d ↦ HL γ hγ0 hγ2' M hM hrot p hp0 (jd + 4) (Pi.single a 1) (N₁ - k) (exjmain_Z d N₁ k)
    (exjmain_w d N₁ k) fun m hm ↦ ⟨(hZ' m hm).1, (hZ' m hm).2.2⟩
  have hKne : ENNReal.ofReal Cw * T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [hTdef]; exact ENNReal.ofReal_ne_top)
  have hlim := exjmain_limit (A := ENNReal.ofReal ((d : ℝ) ^ (p - 1))) (K := ENNReal.ofReal Cw * T)
    (c := ENNReal.ofReal Cw) ENNReal.ofReal_ne_top hKne hX hS hG hS2
    (fun a ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSJ) (hG0le a))
    (hν.mono fun _ h ↦ h.2)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have e1 : ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * (d : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hd0.ne',
      div_mul_cancel₀ _ hd0.ne']
  have e2 : ENNReal.ofReal ((d : ℝ) ^ p * Cw * Co) =
      ENNReal.ofReal ((d : ℝ) ^ p) * ENNReal.ofReal Cw * ENNReal.ofReal Co := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have e3 : ENNReal.ofReal ((d : ℝ) ^ p * Cw) = ENNReal.ofReal ((d : ℝ) ^ p) * ENNReal.ofReal Cw := by
    rw [ENNReal.ofReal_mul (by positivity)]
  calc inviscidStructureFn M e' p (N₁ + N₂) (by omega)
      ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d, (ENNReal.ofReal Cw * T *
        inviscidStructureFn M e' p N₂ h₂ * (ENNReal.ofReal (Co * R) * inviscidStructureFn M e' p (N₁ - k) h₃) +
          ENNReal.ofReal Cw) :=
        hlim.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦
          add_le_add (mul_le_mul' le_rfl (hG0le a)) le_rfl))
    _ = ENNReal.ofReal ((d : ℝ) ^ p * Cw * Co) * T * ENNReal.ofReal R * inviscidStructureFn M e' p N₂ h₂ *
          inviscidStructureFn M e' p (N₁ - k) h₃ + ENNReal.ofReal ((d : ℝ) ^ p * Cw) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, e1, e2, e3, ENNReal.ofReal_mul hCo.le]
        ring
    _ ≤ _ := by
        have hdp : (d : ℝ) ^ p ≤ (d : ℝ) ^ P :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega)) hpP
        refine add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl) le_rfl) le_rfl) (ENNReal.ofReal_le_ofReal ?_)
        · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdp hCw.le) hCo.le).trans
            (le_add_of_nonneg_right (by positivity))
        · exact (mul_le_mul_of_nonneg_right hdp hCw.le).trans (le_add_of_nonneg_left (by positivity))

theorem exjmain_step2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cd : ℕ, 2 ≤ cd ∧ ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂)
        (h₃ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)),
        ((blockLength κ γ).toNat : ℤ) + 2 ≤ N₂ →
        ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd ≤ N₁ →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C₁ * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (((blockLength κ γ).toNat : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
              p / 2)) * inviscidStructureFn M e' p N₂ h₂ * inviscidStructureFn M e' p
              (N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ +
            ENNReal.ofReal C₁ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨jd, cd, hjd, hcd, c, γ₀, hc, hγ₀, HW⟩ := exjwin_window d hd cstar hcstar κ hκ
  obtain ⟨γ1, crg1, h1, hc1, HS⟩ := exosc_sum d hd cstar hcstar κ hκ
  obtain ⟨γ2, h2, Hstep⟩ := exjmain_step2_of_window_oscillation d hd cstar hcstar κ
  refine ⟨cd, hcd, min c crg1, min γ₀ (min γ1 γ2), lt_min hc hc1,
    lt_min hγ₀ (lt_min h1 h2), fun {γ p} hr ↦ ?_⟩
  obtain ⟨hγ0, hγ1, hp2, hpc⟩ := hr
  simp only [le_min_iff] at hγ1
  obtain ⟨hγ₀', hγ1', hγ2'⟩ := hγ1
  have hbl0 : (0 : ℝ) ≤ blockLength κ γ := by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hX : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ0.le hbl0) _
  have hpcW : p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX)
  have hpcS : p ≤ crg1 * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX)
  have hblpos : (0 : ℝ) < blockLength κ γ := by
    refine hbl0.lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero, Real.zero_rpow (by norm_num), mul_zero] at hpcW
    linarith
  obtain ⟨Cw, hCw, Hw⟩ := HW (γ := γ) (p := p) ⟨hγ0, hγ₀', hp2, hpcW⟩
  obtain ⟨Co, hCo, Ho⟩ := HS γ hγ0 hγ1' p hp2 hpcS (jd + 4) (9 ^ d) (one_le_pow₀ (by norm_num))
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨C₁, hC₁, H⟩ := Hstep (P := p) (q := 0) hγ0 hγ2' hp1 le_rfl hblpos jd cd Cw Co hCw hCo
  have H' := H hp1 le_rfl Hw
    (fun M hM hrot e' ξ he hξ J hJ Z w hZ ↦ by
      simpa only [Real.rpow_zero, mul_one] using Ho M hM hrot e' ξ he hξ J hJ Z w hZ)
  exact ⟨C₁, hC₁, fun M hM hrot e' he N₁ N₂ h₁ h₂ h₃ ha hb ↦ by
    simpa only [add_zero] using H' M hM hrot e' he N₁ N₂ h₁ h₂ h₃ ha hb⟩
