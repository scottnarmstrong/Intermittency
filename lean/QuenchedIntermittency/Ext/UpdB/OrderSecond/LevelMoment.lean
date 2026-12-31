module

public import QuenchedIntermittency.Ext.UpdB.OrderSecond.Grid
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.WindowZero
import IntermittentField.Exponents.Quenched.Cells
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.ClassSum
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Level
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Peclet.Upper.Holder3
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import QuenchedIntermittency.Moments.Second.PairGeometry

/-!
# The moments of one level and the second moment

`sections/12-order.tex`, Steps 8.2 and 8.3, before the exponents are compared.

* `order_level_moment`: the first moment of the cells with a weight of the oscillation of the window of
  one level (the discarded part of a level).
* `order_secondMoment_of_levels`: the second moment of a weighted spatial average, as the sum over the
  classes. With the weight `1` it serves case (a), and with the truncations case (b).

The oscillation moments enter through a bound `O` of their averages over the windows of each level.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- **One level.** The average over the cells `Q` of the moments of `g(M(W_{w(Q)}; u⁰)) |𝔹_Q ξ| ^ p`, where
`w(Q)` is the window of scale `-s` whose inner cube contains `Q`. -/
theorem order_level_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, vecNorm e = 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ (N : ℤ) (s S : ℕ), jd + 10 ≤ s → (S : ℤ) = N - s → 2 ≤ S →
    ∀ [∀ n l : ℤ, Fintype (cellIndex d n l)]
      (h₁ : -N ≤ -(s : ℤ) - 2) (h₂ : -(s : ℤ) - 2 ≤ -2),
    ∀ (g : ℝ → ℝ) (κ : ℝ), Continuous g → 0 ≤ κ → (∀ x, 0 ≤ x → g x * x ^ p ≤ κ * x ^ t) →
    let r₀ : ℝ := 1 - 2 / R
    ∀ O : ℝ≥0∞, (∀ z : cellIndex d (-(s : ℤ) - 2) (-2) → Fin d → ℤ,
      (∀ a, ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) (z a)‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2) →
      (Fintype.card (cellIndex d (-(s : ℤ) - 2) (-2)) : ℝ≥0∞)⁻¹ * ∑ a, ∫⁻ ω, ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-(s : ℤ)) (z a)) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
          (inviscidSolution 0 ξ ω) ^ (t / r₀)) ∂M.P.toMeasure ≤ O) →
    ∫⁻ ω, (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d (-N) (-2),
        ENNReal.ofReal (g (cubeOscillation (cube (latticePt (-(s : ℤ) - 2)
          ((crvar2Equiv h₁ h₂).symm y).1.1) (-(s : ℤ))) (-(s : ℤ)) (inviscidSolution 0 ξ ω))) *
        ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p)
        ∂M.P.toMeasure ≤
      ENNReal.ofReal κ * (ENNReal.ofReal (C ^ p) * exexistSeq M e p S) * O ^ r₀ := by
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := order_window_zero d hd hcstar hjd hR Λ
  obtain ⟨γ₁, hγ₁, HO⟩ := order_aemeasurable_oscillation d hd cstar hcstar.1
  obtain ⟨γ₂, hγ₂, HB⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  refine ⟨C, hC, min γ₀ (min γ₁ γ₂), ⟨lt_min hγ₀.1 (lt_min hγ₁ hγ₂), (min_le_left ..).trans hγ₀.2⟩, ?_⟩
  intro γ hγ p hp t ht M hM hrot e he ξ hξ N s S hs hS hS₂ _ h₁ h₂ g κ hg hκ hgκ r₀ O hO
  obtain ⟨hγ, hle⟩ := hγ
  simp only [le_min_iff] at hle
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have hr₀ : 0 < r₀ := sub_pos.2 ((div_lt_one (by linarith only [hR'])).2 (by linarith only [hR']))
  have hr₁ : r₀ ≤ 1 := sub_le_self _ (by positivity)
  let I := cellIndex d (-(s : ℤ) - 2) (-2)
  let J := cellIndex d (-N) (-(s : ℤ) - 2)
  have hI : Nonempty I := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  have hJ : Nonempty J := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  have hfin {c : ℕ} (hc : c ≠ 0) : (c : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hc)
  have hWl (a : I) : cube (latticePt (-(s : ℤ) - 2) a.1) (-(s : ℤ)) ⊆ cube 0 0 := by
    exact order_level_window hs a
  choose z hz using fun a : I ↦ quenched_round (latticePt (-(s : ℤ) - 2) a.1) (-(s : ℤ))
  let G (a : I) (ω : ℤ → ShellField d) : ℝ≥0∞ := ENNReal.ofReal
    (g (cubeOscillation (cube (latticePt (-(s : ℤ) - 2) a.1) (-(s : ℤ))) (-(s : ℤ)) (inviscidSolution 0 ξ ω)))
  let B (y : cellIndex d (-N) (-2)) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p)
  let q (a : I) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal
    (cubeOscillation (cube (latticePt (-(s : ℤ)) (z a)) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
      (inviscidSolution 0 ξ ω) ^ (t / r₀)) ∂M.P.toMeasure
  have hGm (a : I) : AEMeasurable (G a) M.P.toMeasure :=
    (hg.measurable.comp_aemeasurable (HO γ hγ hle.2.1 M hM hrot ξ _ _ (hWl a))).ennreal_ofReal
  have hBm (y : cellIndex d (-N) (-2)) : AEMeasurable (B y) M.P.toMeasure :=
    HB γ hγ hle.2.2 M hM hrot ξ p (by linarith only [hp.1]) N (by omega) y
  have hone (a : I) : ∫⁻ ω, G a ω * ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b : J, B (crvar2Equiv h₁ h₂ (a, b)) ω)
      ∂M.P.toMeasure ≤ ENNReal.ofReal κ * (ENNReal.ofReal (C ^ p) * exexistSeq M e p S) * q a ^ r₀ := by
    have h := H γ ⟨hγ, hle.1⟩ p hp t ht M hM hrot e he ξ hξ N (-(s : ℤ)) s S rfl (by omega) hS₂ h₁ h₂
      1 one_pos one_le_two (fun _ ↦ a) (fun _ ↦ z a) (fun _ ↦ hz a)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ (order_level_cubes hs a _ (hz a)).1) g κ hg hκ hgκ
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, pow_one, Nat.cast_one, one_mul, ← mul_assoc] at h
    simpa only [← mul_assoc] using h
  have hsplit (ω : ℤ → ShellField d) : (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
      ∑ y, G ((crvar2Equiv h₁ h₂).symm y).1 ω * B y ω =
      (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a : I, G a ω *
        ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b : J, B (crvar2Equiv h₁ h₂ (a, b)) ω) := by
    rw [← (crvar2Equiv h₁ h₂).sum_comp, Fintype.sum_prod_type, ← Fintype.card_congr (crvar2Equiv h₁ h₂),
      Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.mul_sum, mul_left_comm]
  calc _ = ∫⁻ ω, (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a : I, G a ω *
        ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b : J, B (crvar2Equiv h₁ h₂ (a, b)) ω) ∂M.P.toMeasure :=
        lintegral_congr hsplit
    _ = (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a : I, ∫⁻ ω, G a ω *
        ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b : J, B (crvar2Equiv h₁ h₂ (a, b)) ω) ∂M.P.toMeasure := by
        have hm (a : I) : AEMeasurable (fun ω ↦ G a ω *
            ((Fintype.card J : ℝ≥0∞)⁻¹ * ∑ b : J, B (crvar2Equiv h₁ h₂ (a, b)) ω)) M.P.toMeasure :=
          (hGm a).mul (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun b _ ↦ hBm _))
        rw [lintegral_const_mul' _ _ (hfin Fintype.card_ne_zero), lintegral_finsetSum' _ fun a _ ↦ hm a]
    _ ≤ (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a : I,
        ENNReal.ofReal κ * (ENNReal.ofReal (C ^ p) * exexistSeq M e p S) * q a ^ r₀ :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hone a)
    _ = ENNReal.ofReal κ * (ENNReal.ofReal (C ^ p) * exexistSeq M e p S) *
        ((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ a : I, q a ^ r₀) := by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl ((lipeu_avg_rpow_le hr₀ hr₁ q).trans
        (ENNReal.rpow_le_rpow (hO z hz) hr₀.le))

open Classical in
/-- **The second moment as a sum over the classes**, at the depth `N ≥ 4 L₀`, `L₀ = j_d + 10`. The weighted
cells `F Q` are at most `g_k(M(W_{w_k(Q)}; u⁰)) |𝔹_Q ξ| ^ p` at every level `k`. The class `k` has the
oscillations at the order `2 t / r₀`, and the terminal class the second moments of the cells. -/
theorem order_secondMoment_of_levels (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {R : ℕ} (hR : 10 ≤ R) (Λ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, vecNorm e = 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ N : ℤ, 4 * ((jd + 10 : ℕ) : ℤ) ≤ N → ∀ [∀ n l : ℤ, Fintype (cellIndex d n l)]
      (F : cellIndex d (-N) (-2) → (ℤ → ShellField d) → ℝ≥0∞), (∀ y, AEMeasurable (F y) M.P.toMeasure) →
    ∀ (g : ℕ → ℝ → ℝ) (κ : ℕ → ℝ), (∀ k, Continuous (g k)) → (∀ k, 0 ≤ κ k) →
      (∀ k x, 0 ≤ x → g k x * x ^ p ≤ κ k * x ^ t) →
      (∀ k < orderLevels (jd + 10) N, ∀ (h₁ : -N ≤ -(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2)
        (h₂ : -(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2 ≤ -2) y ω,
        F y ω ≤ ENNReal.ofReal (g k (cubeOscillation (cube (latticePt (-(((k + 1) * (jd + 10) : ℕ) : ℤ) - 2)
          ((crvar2Equiv h₁ h₂).symm y).1.1) (-(((k + 1) * (jd + 10) : ℕ) : ℤ)))
          (-(((k + 1) * (jd + 10) : ℕ) : ℤ)) (inviscidSolution 0 ξ ω))) *
        ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p)) →
    let r₀ : ℝ := 1 - 2 / R
    ∀ O : ℕ → ℝ≥0∞, (∀ k < orderLevels (jd + 10) N, ∀ s : ℕ, s = (k + 1) * (jd + 10) →
      ∀ z : cellIndex d (-(s : ℤ) - 2) (-2) → Fin d → ℤ,
      (∀ a, ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) (z a)‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2) →
      (Fintype.card (cellIndex d (-(s : ℤ) - 2) (-2)) : ℝ≥0∞)⁻¹ * ∑ a, ∫⁻ ω, ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-(s : ℤ)) (z a)) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
          (inviscidSolution 0 ξ ω) ^ (2 * t / r₀)) ∂M.P.toMeasure ≤ O k) →
    ∀ T : ℝ≥0∞, (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
        ∑ y, ∫⁻ ω, F y ω ^ 2 ∂M.P.toMeasure ≤ T →
    ∫⁻ ω, ((Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y, F y ω) ^ 2 ∂M.P.toMeasure ≤
      2 * (3 ^ (d * (3 * (jd + 10))) : ℕ) * ((3 ^ (d * (N - 2).toNat) : ℕ) : ℝ≥0∞)⁻¹ * T +
        ∑ k ∈ Finset.range (orderLevels (jd + 10) N), ENNReal.ofReal (κ k) ^ 2 *
          (ENNReal.ofReal (C ^ p) * exexistSeq M e p (N - ((k + 1) * (jd + 10) : ℕ)).toNat ^ 2) *
          (2 * (3 ^ (d * (2 * (jd + 10))) : ℕ) * ((3 ^ (d * ((k + 1) * (jd + 10))) : ℕ) : ℝ≥0∞)⁻¹) *
          O k ^ r₀ := by
  obtain ⟨C, hC, γ₀, hγ₀, H⟩ := order_window_zero d hd hcstar hjd hR Λ
  refine ⟨C, hC, γ₀, hγ₀, ?_⟩
  intro γ hγ p hp t ht M hM hrot e he ξ hξ N hN _ F hF g κ hg hκ hgκ hFg r₀ O hO T hT
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have hr₀ : 0 < r₀ := sub_pos.2 ((div_lt_one (by linarith only [hR'])).2 (by linarith only [hR']))
  have hr₁ : r₀ ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨-, hlev, -⟩ := orderLevels_bounds (L₀ := jd + 10) (by omega) hN
  let K := Fin (orderLevels (jd + 10) N)
  let s (k : K) : ℕ := (k + 1) * (jd + 10)
  have hscale (k : K) : orderLevelScale (jd + 10) k = -(s k : ℤ) := by
    simp only [orderLevelScale, s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsk (k : K) : jd + 10 ≤ s k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hsN (k : K) : (s k : ℤ) + (jd + 12) ≤ N := by
    have h := hlev k k.2
    rw [hscale] at h
    push_cast at h
    omega
  have h₁ (k : K) : -N ≤ -(s k : ℤ) - 2 := by have := hsN k; omega
  have h₂ (k : K) : -(s k : ℤ) - 2 ≤ -2 := by omega
  let I (k : K) := cellIndex d (-(s k : ℤ) - 2) (-2)
  let J (k : K) := cellIndex d (-N) (-(s k : ℤ) - 2)
  let L := cellIndex d (-N) (-2)
  have hI (k : K) : Nonempty (I k) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  have hL : Nonempty L := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  choose z hz using fun (k : K) (a : I k) ↦ quenched_round (latticePt (-(s k : ℤ) - 2) a.1) (-(s k : ℤ))
  let q (k : K) (a : I k) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal
    (cubeOscillation (cube (latticePt (-(s k : ℤ)) (z k a)) (-(s k : ℤ) + jd + 4)) (-(s k : ℤ) + jd + 4)
      (inviscidSolution 0 ξ ω) ^ (2 * t / r₀)) ∂M.P.toMeasure
  let Rel (k : K) (a b : I k) : Prop := orderSeparated jd (jd + 10) (-(s k : ℤ)) a.1 b.1
  let Close (a b : L) : Prop :=
    ‖latticePt (-N) a.1 - latticePt (-N) b.1‖ < (3 : ℝ) ^ (-N + ((3 * (jd + 10) : ℕ) : ℤ)) / 2
  have hcover (a b : L) : Close a b ∨ ∃ k, Rel k ((crvar2Equiv (h₁ k) (h₂ k)).symm a).1
      ((crvar2Equiv (h₁ k) (h₂ k)).symm b).1 := by
    have h := orderSeparated_cover (d := d) (jd := jd) hN
      (fun k ↦ by rw [hscale]; exact ⟨h₁ k, h₂ k⟩) a b
    simp only [hscale] at h
    exact h
  have hpair (k : K) (a b : I k) (hab : Rel k a b) :
      ∫⁻ ω, ((Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (crvar2Equiv (h₁ k) (h₂ k) (a, x)) ω) *
        ((Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (crvar2Equiv (h₁ k) (h₂ k) (b, x)) ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal (κ k) ^ 2 * (ENNReal.ofReal (C ^ p) * exexistSeq M e p (N - (s k : ℕ)).toNat ^ 2) *
        (q k a ^ r₀ + q k b ^ r₀) := by
    let u : Fin 2 → I k := ![a, b]
    have hu : Pairwise fun i j ↦ (3 : ℝ) ^ (-(s k : ℤ) + jd + 5) <
        ‖latticePt (-(s k : ℤ) - 2) (u i).1 - latticePt (-(s k : ℤ) - 2) (u j).1‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hab.1
      · exact (orderSeparated_symm hab).1
      · exact (hij rfl).elim
    have h := H γ hγ p hp t ht M hM hrot e he ξ hξ N (-(s k : ℤ)) (s k) (N - (s k : ℕ)).toNat rfl
      (by have := hsN k; omega) (by have := hsN k; omega) (h₁ k) (h₂ k) 2 two_pos le_rfl u
      (fun i ↦ z k (u i)) (fun i ↦ hz k (u i)) hu (fun i ↦ (order_level_cubes (hsk k) _ _ (hz k (u i))).1)
      (g k) (κ k) (hg k) (hκ k) (hgκ k)
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat, ← mul_assoc] at h
    refine le_trans (lintegral_mono fun ω ↦ ?_) (h.trans_eq (by simp only [q, r₀, ← mul_assoc]))
    have hle (c : I k) : (Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x, F (crvar2Equiv (h₁ k) (h₂ k) (c, x)) ω ≤
        ENNReal.ofReal (g k (cubeOscillation (cube (latticePt (-(s k : ℤ) - 2) c.1) (-(s k : ℤ)))
          (-(s k : ℤ)) (inviscidSolution 0 ξ ω))) * ((Fintype.card (J k) : ℝ≥0∞)⁻¹ * ∑ x : J k,
            ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0
              (latticePt (-N) (crvar2Equiv (h₁ k) (h₂ k) (c, x)).1) (-N) ω) ξ) ^ p)) := by
      rw [mul_left_comm, Finset.mul_sum (a := ENNReal.ofReal (g k _))]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ ↦ ?_)
      have h := hFg k k.2 (h₁ k) (h₂ k) (crvar2Equiv (h₁ k) (h₂ k) (c, x)) ω
      rwa [Equiv.symm_apply_apply] at h
    refine (mul_le_mul' (hle a) (hle b)).trans_eq ?_
    simp only [← mul_assoc]
    rfl
  have h := orderSecond_classSum (μ := M.P.toMeasure) (fun k : K ↦ crvar2Equiv (h₁ k) (h₂ k)) Rel
    (fun k a b h ↦ orderSeparated_symm h) Close (fun a b h ↦ by
      change _ < _
      rw [norm_sub_rev]
      exact h) hcover
    (N := fun _ ↦ 3 ^ (d * (2 * (jd + 10)))) (NT := 3 ^ (d * (3 * (jd + 10))))
    (fun k a ↦ (Finset.card_le_card fun b hb ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2.2⟩).trans
        (qisecond_lattice_degree (-(s k : ℤ) - 2) (2 * (jd + 10)) a.1))
    (fun a ↦ qisecond_lattice_degree (-N) (3 * (jd + 10)) a.1) hF hr₀ hr₁ q
    (fun k ↦ ENNReal.ofReal (κ k) ^ 2 *
      (ENNReal.ofReal (C ^ p) * exexistSeq M e p (N - (s k : ℕ)).toNat ^ 2)) (fun k ↦ O k) T hpair
    (fun k ↦ hO k k.2 (s k) rfl (z k) (hz k)) hT
  refine h.trans_eq ?_
  rw [Finset.sum_range (fun k ↦ ENNReal.ofReal (κ k) ^ 2 *
    (ENNReal.ofReal (C ^ p) * exexistSeq M e p (N - ((k + 1) * (jd + 10) : ℕ)).toNat ^ 2) *
    (2 * (3 ^ (d * (2 * (jd + 10))) : ℕ) * ((3 ^ (d * ((k + 1) * (jd + 10))) : ℕ) : ℝ≥0∞)⁻¹) * O k ^ r₀)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [order_card_cells (by omega), show (-2 - -N).toNat = (N - 2).toNat by omega]
  · rw [order_card_cells (h₂ k), show (-2 - (-(s k : ℤ) - 2)).toNat = s k by omega]

end QuenchedIntermittency
