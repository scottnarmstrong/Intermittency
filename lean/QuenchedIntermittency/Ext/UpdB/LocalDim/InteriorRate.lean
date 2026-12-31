module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Model.CellPartition.Basic
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Exponents.Quenched.Upper
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Lower.Cells.Index
import QuenchedIntermittency.Lower.Ninth.Real
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Ninth
import QuenchedIntermittency.Zero.Limits.Rates
import QuenchedIntermittency.Zero.Limits.Scale

/-! # A local lower rate on every interior cell (Theorem 3.17, Step 5)

(e.l.local), `sections/11-large.tex:58-63`: Theorem 3.1 on a fixed cell `U ⊆ A_*` at the depth `k_N ~ log N`,
passed to zero viscosity by `qizero_lower_pt_at`, over the countably many cells and rational energy levels.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Zero

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A cell whose centre lies in a larger triadic cell is contained in it. -/
theorem qidim_subcell {n s : ℤ} (hns : n ≤ s) {u y : Fin d → ℤ}
    (hy : latticePt n y ∈ cube (latticePt s u) s) :
    cube (latticePt n y) n ⊆ cube (latticePt s u) s := by
  have hy' : y ∈ lowCellsOf n s u := hy
  rw [lowCellsOf_eq_image hns] at hy'
  obtain ⟨z, hz, rfl⟩ := hy'
  rw [latticePt_add_lowShift hns]
  exact (cube_cellPartition hns (latticePt s u)).2.1 z hz

/-- The scale loss of Theorem 3.1 at the depth `k_N` is polynomial in `N`. -/
private theorem qidim_prefactor_le {c₀ A E T : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hA : 0 ≤ A) (N : ℕ)
    (hdepth : 0 ≤ (Ninth.depth c₀ N : ℝ)) :
    A * (3 : ℝ) ^ (-(E * T)) * ((N : ℝ) + 3) ^ (-(|E| * (4 / c₀) * Real.log 3)) ≤
      A * (3 : ℝ) ^ (-(E * (T + Ninth.depth c₀ N))) := by
  have hN : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  rw [mul_assoc, show -(E * (T + (Ninth.depth c₀ N : ℝ))) = -(E * T) + -(E * Ninth.depth c₀ N) by ring,
    Real.rpow_add (by norm_num)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA
  rw [Real.rpow_def_of_pos hN, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine Real.exp_le_exp.2 ?_
  have h₁ := mul_le_mul_of_nonneg_left (Ninth.depth_le hc₀ hc₁ N) (abs_nonneg E)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self E) hdepth
  have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  linarith only [h₃]

/-- Theorem 3.1 on a fixed cell of `A_*` and at one order, for small viscosity: the hypothesis of
`qizero_lower_pt_at`. -/
private theorem qidim_interior_events (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ cflat C₁ : ℝ, 0 < γ₀ ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ P : ℝ, 2 ≤ P →
      P ≤ cflat * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) →
      ∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
      ∀ η : ℝ, 0 < η → ∃ (c E : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → -(N : ℤ) ≤ m' ∧ ∀ hl : -(N : ℤ) + 2 ≤ 0,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
              η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt m' z) m') ω) ξ) →
              ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-E)) *
                structureFn { M with nu := ν.1, nu_pos := ν.2 } e' P 0 (-(N : ℤ)) hl ≤
              ENNReal.ofReal (cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix ν.2 0 0 (qizeroCell N y) ω) ξ) ^ P) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cflat, c₀, Cexp, Cα, C₆, C₁, k₀, Δ, hcf, -, hc₀, hc₀₁, -, -, -, hC₁, hk₀, hΔ, H⟩ :=
    lower_bound_interior d hd cstar hcstar κ hκ
  obtain ⟨cs, γ₀, hcs, -, hγ₀, H⟩ := H 1 zero_le_one
  refine ⟨γ₀, cflat, C₁, hγ₀, hcf, fun γ hγ hle M hM hrot e' he P hP hPc m' z hU η hη ↦ ?_⟩
  have H := H γ hγ hle
  dsimp only at H
  set h : ℝ := (blockLength κ γ : ℝ) with hh
  have hx : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) :=
    pos_of_mul_pos_right (zero_lt_two.trans_le (hP.trans hPc)) hcf.le
  have hh0 : 0 < h := pos_of_mul_pos_right (qizero_pos_of_rpow_neg_half_pos hx) hγ.le
  set kin : ℤ := max 2 ⌈C₆ * P / h⌉ * blockLength κ γ + 2 with hkin
  let T : ℝ := ((0 - m' : ℤ) : ℝ)
  let E : ℝ := γ * (growthExponent d P * (1 + Cexp / h) - P / 2)
  let A : ℝ := cs ^ P * η ^ (P / 2)
  have hA : 0 < A := by positivity
  obtain ⟨K, hK⟩ := Ninth.exists_eta_small
    (C₁ := C₁ * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (T - 2))) (Cα := Cα) (γ := γ) (Δ := Δ) (η := η)
    (by positivity) hΔ hη
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((Ninth.tendsto_depth hc₀).eventually_ge_atTop (k₀ : ℝ)).and
      (((Ninth.tendsto_depth hc₀).eventually_ge_atTop (K : ℝ)).and
        (Ninth.eventually_depth_le hc₀ (((kin - m' + k₀ : ℤ)) : ℝ))))
  refine ⟨A * (3 : ℝ) ^ (-(E * T)), |E| * (4 / c₀) * Real.log 3, N₀, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hN₀ N hN
  have h₁' : (k₀ : ℤ) ≤ Ninth.depth c₀ N := by exact_mod_cast h₁
  have h₃' : Ninth.depth c₀ N + 2 + (kin - m' + k₀) ≤ N := by exact_mod_cast h₃
  have hkin0 : 0 ≤ kin := by
    have hb' : (0 : ℝ) < (blockLength κ γ : ℝ) := hh0
    have hb : (0 : ℤ) ≤ blockLength κ γ := by exact_mod_cast hb'.le
    have := mul_nonneg ((by norm_num : (0 : ℤ) ≤ 2).trans (le_max_left 2 ⌈C₆ * P / h⌉)) hb
    omega
  refine ⟨by omega, fun hl ↦ ?_⟩
  have hmol := (qizero_tendsto_molecularRatio γ cstar (-(N : ℤ) + 2)).eventually
    (gt_mem_nhds (div_pos one_pos hh0))
  filter_upwards [hmol] with ν hν
  obtain ⟨G, hG, hGb⟩ := H { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he P hP hPc (-(N : ℤ))
    hν.le 0 hl m' z (by simpa using hU) (by omega) (Ninth.depth c₀ N) h₁' (by omega)
  refine ⟨G, hG.trans (ENNReal.ofReal_le_ofReal ?_), fun ω hω ξ hξ hηξ ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC₁])
    rw [Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.2 ?_
    have h := Ninth.depth_ge (c₀ := c₀) N
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at h
    linarith only [h]
  · have hsmall := hK (Ninth.depth c₀ N) (by exact_mod_cast h₂)
    have hexp : (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (T - 2)) *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (2 : ℝ)) = (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * T) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hb := hGb η hη (by
      refine le_trans (le_of_eq ?_) hsmall
      rw [← hexp]
      ring) ω hω ξ hξ hηξ
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hb
    have h := qidim_prefactor_le (E := E) (T := T) hc₀ hc₀₁ hA.le N
      ((Nat.cast_nonneg k₀).trans h₁)
    refine h.trans_eq ?_
    simp only [T, E, A]
    push_cast
    rfl

/-- An almost sure statement for all positive rational levels gives the statement for every slope
of positive energy. -/
theorem order_ae_of_rational_levels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → VectorMeasure (Vec d) (Mat d)} (l : ℤ) (z : Fin d → ℤ) {R : Ω → Vec d → Prop}
    (h : ∀ η : ℚ, 0 < η → ∀ᵐ ω ∂P, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      (η : ℝ) < vecDot ξ (matVecMul ((volume (cube (latticePt l z) l)).toReal⁻¹ •
        μ ω (cube (latticePt l z) l)) ξ) → R ω ξ) :
    ∀ᵐ ω ∂P, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      0 < vecDot ξ (matVecMul (μ ω (cube (latticePt l z) l)) ξ) → R ω ξ := by
  have h' := ae_all_iff.2 fun η : ℚ ↦ ae_all_iff.2 (h η)
  filter_upwards [h'] with ω hω ξ hξ hpos
  have hY := mul_pos (qizero_volume_inv_pos (latticePt l z) l) hpos
  rw [← quenched_vecDot_smul] at hY
  obtain ⟨η, hη, hηY⟩ := exists_rat_btwn hY
  exact hω η (by exact_mod_cast hη) ξ hξ hηY

/-- Step 5 of the proof of Theorem 3.17 (e.l.local, `11-large.tex:58-63`): almost surely the lower rate of the
order-`P` average on every cell of `A_*` charged by the slope energy is at least the exponent. -/
theorem qidim_interior_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ cflat : ℝ, 0 < γ₀ ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ P ξP : ℝ, 2 ≤ P → P ≤ cflat * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) →
      IsInviscidExponent M P ξP →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (ξP : EReal) ≤ lowerLogRate (fun k ↦ ENNReal.ofReal
            (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
              fun y ↦ Book.Ch02.vecNorm (matVecMul
                (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ P)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, cflat, C₁, hγ₁, hcf, H₁⟩ := qidim_interior_events d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := qizero_lower_pt_at d hd cstar hcstar
  obtain ⟨e', he⟩ := exexist_unit_vec d hd
  refine ⟨min γ₁ γ₂, cflat, lt_min hγ₁ hγ₂, hcf, fun γ hγ hle M hM hrot μ hμ P ξP hP hPc hξP ↦ ?_⟩
  refine ae_all_iff.2 fun m' ↦ ae_all_iff.2 fun z ↦ ?_
  by_cases hU : cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2)
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hU
  have hU0 := hU.trans (qizero_ninth_sub d)
  suffices h : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
      (ξP : EReal) ≤ lowerLogRate (fun k ↦ ENNReal.ofReal
        (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
          fun y ↦ Book.Ch02.vecNorm (matVecMul
            (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ P)) by
    filter_upwards [h] with ω hω _ using hω
  refine order_ae_of_rational_levels m' z fun η hη ↦ ?_
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨c, E, N₀, hc, H⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he P hP hPc m' z hU
    (η / 2) (by positivity)
  filter_upwards [H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ
    (fun N ↦ lowCellsOf (-(N : ℤ)) m' z) m' z hU0 e' he P η C₁ (fun N ↦ c * ((N : ℝ) + 3) ^ (-E))
    N₀ hP hη' (fun N ↦ by positivity)
    (fun N hN ↦ ⟨lowCellsOf_finite (H N hN).1 z, fun y hy ↦
      (qidim_subcell (H N hN).1 hy).trans hU0⟩)
    (fun N hN ↦ (H N hN).2)] with ω hω ξ hξ hYη
  have hlim := qizero_liminf_of_mul (c := c * (2 : ℝ) ^ (-P)) (E := E) (s := 0)
    (x := fun k : ℕ ↦ ENNReal.ofReal
      (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        fun y ↦ Book.Ch02.vecNorm (matVecMul
          (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ P))
    (y := fun k : ℕ ↦ inviscidStructureFn M e' P ((k : ℤ) + 2) (by omega))
    (by positivity) ?_ (hξP e' he).liminf_eq.ge
  · rw [add_zero] at hlim
    exact hlim
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually hω] with k hk
    have h := hk (by omega) ξ hξ hYη
    simp only [Nat.cast_add, Nat.cast_ofNat] at h ⊢
    rw [zero_mul, Real.rpow_zero, mul_one, mul_right_comm]
    exact h

end

end QuenchedIntermittency
