module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.energyTensor
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Ext.UpdB.OrderLimits.BottomMoment
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Interior
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Viscous
import QuenchedIntermittency.Lower.Bad.BottomOne
import QuenchedIntermittency.Lower.Ninth.Real
import QuenchedIntermittency.Zero.Limits.Lower

/-! # The local lower event at the depth `k_N`

§11, Step 8.5. On a fixed cell `U` of the central cube of scale `-2`, and for a viscosity which is
small depending on `N`, there is an event of probability at least `1 - C (N + 3) ^ (-3)` on which
the average of `|B_Q ξ| ^ p` over the cells of scale `-N` in `U` is at least a power of `N + 3`
times the structure function, for every unit slope which charges `U`. The event does not depend on
the slope. The only input which is not proved here is the window bound (B1). -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Zero
open scoped ENNReal

namespace QuenchedIntermittency

/-- A factor `3 ^ (-E k)` at the depth `k = k_N` is a power of `N + 3`. -/
private theorem order_depth_factor_ge {c₀ E t : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hE : 0 ≤ E)
    (N : ℕ) : (3 : ℝ) ^ (-(E * t)) * ((N : ℝ) + 3) ^ (-(E * (4 / c₀) * Real.log 3)) ≤
      (3 : ℝ) ^ (-(E * (t + Ninth.depth c₀ N))) := by
  have h := mul_le_mul_of_nonneg_left (Ninth.depth_le hc₀ hc₁ N) hE
  have h₃ : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < N + 3), Real.rpow_def_of_pos three_pos,
    Real.rpow_def_of_pos three_pos, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith only [mul_le_mul_of_nonneg_left h h₃]

/-- The failure probability at the depth `k_N`. -/
private theorem order_depth_prob_le {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) (N : ℕ) :
    C₁ * Real.exp (-(c₀ * Ninth.depth c₀ N)) ≤ C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ)) := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < N + 3)]
  gcongr
  have h := mul_le_mul_of_nonneg_left (Ninth.depth_ge (c₀ := c₀) N) hc₀.le
  have h' : c₀ * (3 / c₀ * Real.log ((N : ℝ) + 3)) = Real.log ((N : ℝ) + 3) * 3 := by field_simp
  linarith only [h, h']

/-- The two window tests of the cells above the inner scale and the lower comparison of the
structure functions, for a viscosity small depending on `N`. -/
private theorem order_window_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cδ K2 : ℝ, 1 ≤ Cδ ∧ 1 ≤ K2 ∧ ∀ Λ : ℝ, 0 < Λ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))), ∃ b E : ℝ, 0 < b ∧ 0 ≤ E ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (cw : ℝ) (kin : ℤ) (N : ℕ),
      (∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ → ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l),
        -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
        M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
          hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) →
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
        molecularRatio Mν.nu γ cstar (-(N : ℤ) + 2) ≤ 1 ∧
        (∀ l : ℤ, -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ hnl : -(N : ℤ) ≤ l, ∀ zQ uJ,
          Mν.P.toMeasure {ω | ¬ LowBottomOne Mν ω e' p (-(N : ℤ)) cw l hnl zQ uJ} ≤ 1 / 500) ∧
        (∀ l : ℤ, ∀ hnl : -(N : ℤ) + 5 ≤ l, l + 2 ≤ 0 → ∀ zQ uJ,
          Mν.P.toMeasure {ω | ¬ LowBottomTwo Mν ω e' p (-(N : ℤ)) Cδ K2 l (by omega) zQ uJ} ≤
            1 / 1000) ∧
        ∀ l (h : -(N : ℤ) + 2 ≤ l) (hm : l ≤ 0),
          ENNReal.ofReal (b * (3 : ℝ) ^ (E * (l : ℝ))) *
            structureFn Mν e' p 0 (-(N : ℤ)) (h.trans hm) ≤ structureFn Mν e' p l (-(N : ℤ)) h := by
  obtain ⟨Cδ, K2, hCδ, hK2, H₁⟩ := order_bottom_moment d hd (cstar := cstar) hcstar
  refine ⟨Cδ, K2, hCδ, hK2, fun Λ hΛ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ Λ
  obtain ⟨γ₂, hγ₂, H₂⟩ := order_viscous_structure d hd cstar hcstar hΛ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle p hp ↦ ?_⟩
  obtain ⟨b, E, hb, hE, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right ..)) p hp
  refine ⟨b, E, hb, hE, fun M hM hrot e' he cw kin N ⟨ν₂, hν₂, hwin⟩ ↦ ?_⟩
  have hsmall : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), ν.1 ≤ ν₂ :=
    (tendsto_comap.mono_right nhdsWithin_le_nhds).eventually (eventually_le_nhds hν₂)
  filter_upwards [hsmall, H₂ M hM hrot e' he (-(N : ℤ)) 0,
    (qizero_tendsto_molecularRatio γ cstar (-(N : ℤ) + 2)).eventually (eventually_le_nhds one_pos)]
    with ν hν hS hmol
  obtain ⟨hS₁, hS₂, hS₃⟩ := hS
  refine ⟨hmol, fun l hl hl₀ hnl zQ uJ ↦ ?_, fun l hnl hl₀ zQ uJ ↦ ?_, fun l h hm ↦ ?_⟩
  · have h := qilowB_bottom_one_translate d hd hcstar { M with nu := ν.1, nu_pos := ν.2 } hM hrot
      e' (zero_le_two.trans hp.1) hnl cw zQ (uJ - IntermittentField.dcScale (l - 5) l zQ)
    rw [sub_add_cancel] at h
    rw [h]
    refine (hwin ν.1 ν.2 hν l hnl hl hl₀ _).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · have h₀ := hS₁ (l + 2) (by omega) hl₀
    exact H₁ γ hγ (hle.trans (min_le_left ..)) { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he p
      hp (-(N : ℤ)) l hnl h₀.1 h₀.2 (fun l' h h' ↦ hS₂ l' (l + 2) h h' hl₀) zQ uJ
  · refine le_trans (le_of_eq ?_) (hS₃ l h hm)
    congr 4
    push_cast
    ring

/-- The local lower event. For a cell `U = z + □_{m'}` of `□_{-2}`, a level `η > 0` and all large
`N`, at a viscosity small depending on `N`, outside an event of probability `C₁ (N + 3) ^ (-3)` the
average of `|B_Q ξ| ^ p` over the cells `Q` of scale `-N` in `U` is at least `c (N + 3) ^ (-E)` times
`𝒮_p(0; -N)`, for every unit `ξ` with `η ≤ ξ · Y_U ξ`. The event is chosen before the slope. -/
theorem order_local_lower_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {cw : ℝ} (hcw : cw ∈ Set.Ioc 0 1) :
    ∃ C₁ : ℝ, ∀ Λ : ℝ, 0 < Λ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))), ∀ kin : ℤ,
      (∀ N : ℕ, kin + 2 ≤ N → ∃ ν₂ : ℝ, 0 < ν₂ ∧ ∀ (ν : ℝ) (hν : 0 < ν), ν ≤ ν₂ →
        ∀ (l : ℤ) (hnl : -(N : ℤ) ≤ l), -(N : ℤ) + kin ≤ l → l + 2 ≤ 0 → ∀ uJ : Fin d → ℤ,
        M.P.toMeasure {ω | ¬ LowBottomOne { M with nu := ν, nu_pos := hν } ω e' p (-(N : ℤ)) cw l
          hnl 0 uJ} ≤ ENNReal.ofReal (1 / 500)) →
      ∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
      ∀ η : ℝ, 0 < η → ∃ (c E : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N : ℕ, N₀ ≤ N → -(N : ℤ) ≤ m' ∧
        ∀ hl : -(N : ℤ) + 2 ≤ 0, ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
              η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt m' z) m') ω) ξ) →
              ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-E)) *
                structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl ≤
              ENNReal.ofReal (cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ vecNorm
                (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^
                  p) := by
  obtain ⟨Cδ, K2, hCδ, hK2, H₂⟩ := order_window_inputs d hd cstar hcstar
  obtain ⟨c₀, Cα, C₁, c, γ₁, k₀, Δ, hc₀, hc₀₁, -, hC₁, hc, hγ₁, hΔ, H₁⟩ :=
    order_lower_interior_of_window_tests d hd (cstar := cstar) hcstar hcw hCδ hK2
  refine ⟨C₁, fun Λ hΛ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, H₂⟩ := H₂ Λ hΛ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot e' he p hp kin hwin m' z hU η hη ↦ ?_⟩
  obtain ⟨b, E, hb, hE, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right ..)) p hp
  have hm' : m' ≤ -2 := FirstOrder.foGood_scale_le hU
  obtain ⟨K, hK⟩ := Ninth.exists_eta_small (Cα := Cα) (γ := γ) (Δ := Δ) (η := η)
    (C₁ := C₁ * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((0 - m' : ℤ) - 2 : ℝ))) (by positivity) hΔ hη
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((Ninth.tendsto_depth hc₀).eventually_ge_atTop (max (k₀ : ℝ) K)).and
      (Ninth.eventually_depth_le hc₀ ((max kin 5 - m' : ℤ) : ℝ)))
  refine ⟨c ^ p * η ^ (p / 2) * (b * (3 : ℝ) ^ (-(E * ((-m' : ℤ) : ℝ)))),
    E * (4 / c₀) * Real.log 3, N₀, by positivity, fun N hN ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hN₀ N hN
  have hk : (k₀ : ℤ) ≤ Ninth.depth c₀ N := by exact_mod_cast (le_max_left ..).trans h₁
  have hkK : K ≤ Ninth.depth c₀ N := by exact_mod_cast (le_max_right ..).trans h₁
  have hkN : Ninth.depth c₀ N + 2 + (max kin 5 - m') ≤ N := by exact_mod_cast h₂
  have hbud := hK _ hkK
  refine ⟨by omega, fun hl ↦ ?_⟩
  filter_upwards [H₂ M hM hrot e' he cw kin N (hwin N (by omega))] with ν ⟨hmol, hB1, hB2, hS⟩
  obtain ⟨G, hG, HG⟩ := H₁ γ ⟨hγ, hle.trans (min_le_left ..)⟩ { M with nu := ν.1, nu_pos := ν.2 }
    hM hrot e' p hp.1 (-(N : ℤ)) (max kin 5) (le_max_right ..) hmol 0 hl
    (fun l hl hl₀ hnl zQ uJ ↦ hB1 l (by omega) hl₀ hnl zQ uJ) hB2 m' z (by simpa using hU)
    (Ninth.depth c₀ N) hk (by omega)
    (ENNReal.ofReal (b * (3 : ℝ) ^ (-(E * (((-m' : ℤ) : ℝ) + Ninth.depth c₀ N)))))
    (fun l hl hl₀ hnl ↦ by
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (hS (l + 2) hnl hl₀)
      gcongr
      · norm_num
      · have h : ((m' - Ninth.depth c₀ N : ℤ) : ℝ) ≤ ((l + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        have h' := mul_le_mul_of_nonneg_left h hE
        push_cast at h' ⊢
        linarith only [h'])
  refine ⟨G, hG.trans (ENNReal.ofReal_le_ofReal
    (order_depth_prob_le hc₀ (zero_le_one.trans hC₁) N)), fun ω hω ξ hξ hηξ ↦ ?_⟩
  refine le_trans ?_ (HG η hη (le_trans (le_of_eq ?_) hbud) ω hω ξ hξ hηξ)
  · rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h := order_depth_factor_ge (t := ((-m' : ℤ) : ℝ)) hc₀ hc₀₁ hE N
    calc _ = c ^ p * η ^ (p / 2) * (b * ((3 : ℝ) ^ (-(E * ((-m' : ℤ) : ℝ))) *
          ((N : ℝ) + 3) ^ (-(E * (4 / c₀) * Real.log 3)))) := by ring
      _ ≤ _ := by gcongr
  · have h : (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((0 - m' : ℤ) : ℝ)) =
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((0 - m' : ℤ) - 2 : ℝ)) *
          (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (2 : ℝ)) := by
      rw [← Real.rpow_add three_pos]
      ring_nf
    rw [h]
    ring

end QuenchedIntermittency
