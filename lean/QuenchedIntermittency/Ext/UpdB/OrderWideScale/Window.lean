module

public import QuenchedIntermittency.Ext.UpdB.OrderWideScale.ScaleInequality
import QuenchedIntermittency.Ext.UpdB.OrderWideWindow.Window

/-!
# The scale inequality, with the window bound

`sections/12-order.tex:452-461` (`e.ord7.scale`): the window bound (e.ord7.win) for one window is the
hypothesis of `order_scale_floor` and `order_scale_of_upper_profile`. Here it is supplied, so that case (a)
holds without conditions, and case (b) needs only the upper profile of Step 5.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- **(e.ord7.win) for one window** and the cells of its inner cube, the form that the scale
inequality uses. -/
theorem order_window_single (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
      ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
      ∀ (w : Window d) (x : Vec d), w.rot = 1 → ∀ hscale : w.scale = l,
      ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2 →
      ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ hI : cube w.centre (w.scale - 2) ⊆ cube 0 m,
      let r₀ : ℝ := 1 - 2 / R
      (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) *
          (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (p / r₀)
            ∂M.P.toMeasure) ^ r₀ := by
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := orderWideWindow_cellAvg_multi d hd hcstar hjd hR Λ
  refine ⟨C, hC, γ₀, hγ₀.1, fun γ hγ p hp M hM hrot hrd n e he m l hn hl w x hw hscale hx hU ξ hξ
    hI ↦ ?_⟩
  simpa using H γ hγ p hp M hM hrot hrd n e he m l hn hl 1 one_pos one_le_two (fun _ ↦ w)
    (fun _ ↦ x) (fun _ ↦ ⟨hw, hscale⟩) (fun _ ↦ hx)
    (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hU) ξ hξ

/-- A depth `jd` that satisfies the geometric condition of the window bound. -/
private theorem exists_window_depth (d : ℕ) :
    ∃ jd : ℕ, 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 := by
  obtain ⟨jd, h⟩ := pow_unbounded_of_one_lt (2 * (1 + (rhoC d + 4) * Real.sqrt d))
    (show (1 : ℝ) < 3 by norm_num)
  exact ⟨jd, by linarith only [h]⟩

/-- **(e.ord7.scale), case (a).** With the constant `Creg` of the Hölder bound of *Lagrangian intermittency*,
for every `τ > 0`, `Λ > 0` and every integer `R ≥ 10` with `1 / (1 - 2 / R) ≤ 1 + τ`: the bounds of Step 8.1
(i) and
(iii) at the orders `2 ≤ v ≤ 2 (1 + τ) Λ γ ^ (-1/2)`, and, for `2 ≤ p ≤ Λ γ ^ (-1/2)`, the scale
inequality with `β = p b(p / r₀)`, `r₀ = 1 - 2 / R`. -/
theorem orderWide_scale_floor (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ τ : ℝ, 0 < τ → ∀ Λ : ℝ, 0 < Λ →
      ∀ R : ℕ, 10 ≤ R → 1 / (1 - 2 / (R : ℝ)) ≤ 1 + τ →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ v ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))),
          (∀ (m n : ℤ) (hl : n + 2 ≤ m), structureFn M e' v m n hl ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * ((m : ℝ) - n)))) ∧
          (∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * (N : ℝ)))) ∧
          ∀ J : ℕ, orderF M e' v J ≤ C * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * J)) ∧
        ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
          ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
            inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p *
                (3 : ℝ) ^ (p * orderFloorRate Creg τ γ (p / (1 - 2 / R)) * s)) *
              inviscidStructureFn M e' p (N - s) (by omega) := by
  obtain ⟨Creg, hCreg, H⟩ := order_scale_floor d hd cstar hcstar
  obtain ⟨jd, hjd⟩ := exists_window_depth d
  refine ⟨Creg, hCreg, fun τ hτ Λ hΛ R hR hRτ ↦ ?_⟩
  obtain ⟨C, hC, γA, hγA, H⟩ := H τ hτ Λ hΛ R hR hRτ jd
    (order_window_single d hd cstar hcstar hjd hR Λ)
  exact ⟨C, hC, γA, hγA, fun γ hγ hle M hM hrot e' he ↦
    ⟨(H γ hγ hle M hM hrot e' he).1, (H γ hγ hle M hM hrot e' he).2 hM.2.2⟩⟩

/-- **(e.ord7.scale), case (b).** Let `0 < τ ≤ 1` and `1 / r₀ ≤ 1 + τ`, `r₀ = 1 - 2 / R`. At the orders
`p = λ γ ^ (-1/2)`, `λ ∈ [Λ₀, Λ]`, the upper profile of Step 5 at the order `p / r₀ = (λ / r₀) γ ^ (-1/2)`,
where `λ / r₀ ∈ [Λ₀, 2 Λ]`, gives the scale inequality with `β = (1 + ε) Υ((1 + τ) λ)`. -/
theorem orderWide_scale_of_upper_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ∀ Λ₀ Λ : ℝ, 0 < Λ₀ → Λ₀ ≤ Λ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ R : ℕ, 10 ≤ R → 1 / (1 - 2 / (R : ℝ)) ≤ 1 + τ →
    ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      ∀ lam ∈ Set.Icc Λ₀ Λ,
        let t : ℝ := lam / (1 - 2 / R)
        let v : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let p : ℝ := lam * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        t ∈ Set.Icc Λ₀ (2 * Λ) ∧ ∀ e' : Vec d, vecNorm e' = 1 →
          ((∀ (m n : ℤ) (hmn : n + 2 ≤ m), structureFn M e' v m n hmn ≤ ENNReal.ofReal
              (Cp ^ v * (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ t * ((m : ℝ) - n)))) ∧
            ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤ ENNReal.ofReal
              (Cp ^ v * (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ t * N))) →
          ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
            inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p *
                (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ ((1 + τ) * lam) * s)) *
              inviscidStructureFn M e' p (N - s) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε Λ₀ Λ hΛ₀ hΛ τ hτ hτ₁ R hR hRτ Cp hCp
  obtain ⟨jd, hjd⟩ := exists_window_depth d
  obtain ⟨C, hC, γA, hγA, H⟩ := order_scale_of_upper_profile d hd cstar hcstar ε hε Λ₀ Λ hΛ₀ hΛ τ hτ
    hτ₁ R hR hRτ jd (order_window_single d hd cstar hcstar hjd hR Λ) Cp hCp
  exact ⟨C, hC, γA, hγA, fun γ hγ hle M hM hRot ↦ H γ hγ hle M hM hRot hM.2.2⟩

end QuenchedIntermittency
