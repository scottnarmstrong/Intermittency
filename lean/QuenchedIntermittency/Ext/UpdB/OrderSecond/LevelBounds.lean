module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Variance.Main.Cells
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Inviscid.Cells.Bound
import QuenchedIntermittency.Ext.UpdB.Extended.Oscillation
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Level
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit

/-!
# The bounds for the levels and for bounded depths

`sections/12-order.tex`, Steps 8.1 (iii), 8.2 and 8.3.

* `order_level_oscillation`: the average over the windows of a level of the moments of the oscillation,
  from (e.ord1.osc) and a growth rate of the smoothed roots.
* `order_spatialAvg_sq_le_of_depth_le`: the second moment of the spatial average at bounded depths.
* `order_geometric_levels`: the sum over the levels.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- An integer `R ≥ 10` with `1 / r₀ ≤ 1 + τ`, `r₀ = 1 - 2 / R`. -/
theorem order_exists_holder_index {τ : ℝ} (hτ : 0 < τ) : ∃ R : ℕ, 10 ≤ R ∧ 0 < (1 : ℝ) - 2 / R ∧
    (1 : ℝ) - 2 / R ≤ 1 ∧ 1 / (1 - 2 / (R : ℝ)) ≤ 1 + τ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (1 + τ) / τ)
  have hR : (10 : ℝ) ≤ (max 10 n : ℕ) := by exact_mod_cast le_max_left 10 n
  have hRn : 2 * (1 + τ) ≤ (max 10 n : ℕ) * τ :=
    (div_le_iff₀ hτ).1 (hn.trans (by exact_mod_cast le_max_right 10 n))
  refine ⟨max 10 n, le_max_left .., ?_⟩
  generalize ((max 10 n : ℕ) : ℝ) = R at hR hRn
  have hR₀ : 0 < R := by linarith only [hR]
  have h₀ : 0 < 1 - 2 / R := sub_pos.2 ((div_lt_one hR₀).2 (by linarith only [hR]))
  refine ⟨h₀, sub_le_self _ (by positivity), ?_⟩
  rw [div_le_iff₀ h₀, mul_sub, mul_one, mul_div_assoc', mul_comm (1 + τ) 2]
  have h : 2 * (1 + τ) / R ≤ τ := (div_le_iff₀ hR₀).2 (by linarith only [hRn])
  linarith only [h]

/-- For small `γ` the orders `v ≤ Q γ ^ (-1/2)` are at most `γ ^ (-3/4)`. -/
private theorem order_le_threeQuarters {Q : ℝ} (hQ : 0 < Q) : ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    Q * γ ^ (-(1 / 2 : ℝ)) ≤ γ ^ (-1 + (1 / 4 : ℝ)) := by
  refine ⟨(Q⁻¹) ^ (4 : ℝ), by positivity, fun γ hγ hle ↦ ?_⟩
  have h : γ ^ (1 / 4 : ℝ) ≤ Q⁻¹ := by
    have h := Real.rpow_le_rpow hγ.le hle (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
  have h₁ : γ ^ (-(1 / 2 : ℝ)) = γ ^ (1 / 4 : ℝ) * γ ^ (-1 + (1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hγ]
    norm_num
  calc Q * γ ^ (-(1 / 2 : ℝ)) = Q * γ ^ (1 / 4 : ℝ) * γ ^ (-1 + (1 / 4 : ℝ)) := by rw [h₁, mul_assoc]
    _ ≤ Q * Q⁻¹ * γ ^ (-1 + (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hQ.le) (by positivity)
    _ = _ := by rw [mul_inv_cancel₀ hQ.ne', one_mul]

/-- **The oscillations of a level.** If `F_v(J) ≤ K 3 ^ (β J)`, then the average over the windows of scale
`-s` of the moments of order `v` of the oscillation on the cubes `U_{*,w}`, to the power `r₀`, is at most
`(C K) ^ (v r₀) 3 ^ (β v r₀ s)`. -/
theorem order_level_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ v ∈ Set.Icc (2 : ℝ) (Q * γ ^ (-(1 / 2 : ℝ))),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ K β : ℝ, 0 ≤ K →
      ∀ s : ℕ, jd + 10 ≤ s → orderF M e v s ≤ K * (3 : ℝ) ^ (β * s) →
      ∀ [Fintype (cellIndex d (-(s : ℤ) - 2) (-2))] (z : cellIndex d (-(s : ℤ) - 2) (-2) → Fin d → ℤ),
      (∀ a, ‖latticePt (-(s : ℤ) - 2) a.1 - latticePt (-(s : ℤ)) (z a)‖ ≤ (3 : ℝ) ^ (-(s : ℤ)) / 2) →
      (Fintype.card (cellIndex d (-(s : ℤ) - 2) (-2)) : ℝ≥0∞)⁻¹ * ∑ a, ∫⁻ ω, ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-(s : ℤ)) (z a)) (-(s : ℤ) + jd + 4)) (-(s : ℤ) + jd + 4)
          (inviscidSolution 0 ξ ω) ^ v) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * K) ^ v * (3 : ℝ) ^ (β * v * s)) := by
  obtain ⟨C, hC, γ₁, hγ₁, HO⟩ := order_oscillation_sum_uniform d hd cstar hcstar
    (show (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
  obtain ⟨γ₂, hγ₂, HM⟩ := order_aemeasurable_oscillation d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, HQ⟩ := order_le_threeQuarters hQ
  obtain ⟨γ₄, hγ₄, HB⟩ := orderRoot_bounds d hd cstar hcstar
    (show (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)
  have h27 : (1 : ℝ) ≤ (27 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  refine ⟨max 1 C * (27 : ℝ) ^ d, one_le_mul_of_one_le_of_one_le (le_max_left ..) h27,
    min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  intro γ hγ hle v hv M hM hrot e ξ he hξ K β hK s hs hF _ z hz
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hv' : v ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + (1 / 4 : ℝ))) := ⟨hv.1, hv.2.trans (HQ γ hγ hle₃)⟩
  have hv₀ : 0 ≤ v := zero_le_two.trans hv.1
  have hv₁ : 1 ≤ v := one_le_two.trans hv.1
  have hF₀ : 0 ≤ orderF M e v s :=
    orderSmooth_nonneg orderWeight_pos (fun n ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) _
  refine (order_level_average hs ξ (HM γ hγ hle₂ M hM hrot ξ) (HO γ hγ hle₁ v hv' M hM hrot e ξ he hξ
    (jd + 4) ((27 : ℝ) ^ d) (by positivity) s) z hz).trans (ENNReal.ofReal_le_ofReal ?_)
  calc C ^ v * (27 : ℝ) ^ d * orderF M e v s ^ v
      ≤ max 1 C ^ v * ((27 : ℝ) ^ d) ^ v * (K * (3 : ℝ) ^ (β * s)) ^ v := by
        refine mul_le_mul (mul_le_mul (Real.rpow_le_rpow hC.le (le_max_right ..) hv₀)
          (Real.self_le_rpow_of_one_le h27 hv₁) (by positivity) (by positivity))
          (Real.rpow_le_rpow hF₀ hF hv₀) (by positivity) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul (by norm_num), Real.mul_rpow (by positivity) hK,
          Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
        congr 2
        ring

/-- **Bounded depths.** For `N ≤ N₀` the face bounds give `E[X⁰_N(p; ξ) ^ 2] ≤ C ^ p 𝒮⁰_p(N) ^ 2`. -/
theorem order_spatialAvg_sq_le_of_depth_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (N₀ : ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ p : ℝ, 1 ≤ p →
      ∀ (N : ℤ) (hN : 2 ≤ N), N ≤ N₀ →
        ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ^ 2 ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p) * inviscidStructureFn M e p N hN ^ 2 := by
  obtain ⟨C, hC, γ₁, hγ₁, HB⟩ := order_inviscid_face d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HS⟩ := scale_face d hd cstar hcstar
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C * (3 : ℝ) ^ (max N₀ 2) := ⟨_, rfl⟩
  have hD₁ : 1 ≤ D := hD ▸ one_le_mul_of_one_le_of_one_le hC
    (one_le_zpow₀ (by norm_num) (zero_le_two.trans (le_max_right N₀ 2)))
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  refine ⟨(D * (4 / 3)) ^ 2, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD₁ (by norm_num)), min γ₁ γ₂,
    by positivity, fun γ hγ hle M hM hrot e ξ he hξ p hp N hN hNN ↦ ?_⟩
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hS := (HS γ hγ (hle.trans (min_le_right ..)) M hM hrot e he p hp).2 N hN
  have hX : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ^ 2 ≤
      ENNReal.ofReal (D ^ p) ^ 2 := by
    filter_upwards [HB γ hγ (hle.trans (min_le_left ..)) M hM hrot ξ hξ N hN] with ω hω
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ ?_)) 2
    refine Real.rpow_le_rpow (vecNorm_nonneg _) ((hω y).trans ?_) hp₀
    rw [hD]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (hNN.trans (le_max_left ..))) hC₀.le
  refine (lintegral_mono_ae hX).trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (D ^ p) ^ 2 = ENNReal.ofReal (((D * (4 / 3)) ^ 2) ^ p) *
        ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_pow_comm (by positivity), ← mul_pow, ← Real.mul_rpow (by positivity) (by positivity),
          mul_assoc]
        norm_num
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hS 2)

/-- `x ^ p` absorbs a constant factor at least `1`. -/
theorem order_mul_rpow_absorb {x y p : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x * y ^ p ≤ (x * y) ^ p := by
  rw [Real.mul_rpow (zero_le_one.trans hx) hy]
  exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hx hp) (by positivity)

/-- The factor of a class: the number of partners times the normalization. -/
theorem order_classFactor (n m : ℕ) : 2 * ((3 ^ n : ℕ) : ℝ≥0∞) * ((3 ^ m : ℕ) : ℝ≥0∞)⁻¹ =
    ENNReal.ofReal (2 * (3 : ℝ) ^ n * (3 : ℝ) ^ (-(m : ℝ))) := by
  have h (k : ℕ) : ((3 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [h, h, ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- The power `r₀` of the bound of `order_level_oscillation`. -/
theorem order_level_rpow {A : ℝ} (hA : 0 ≤ A) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v β s : ℝ) :
    ENNReal.ofReal (A ^ v * (3 : ℝ) ^ (β * v * s)) ^ r₀ =
      ENNReal.ofReal (A ^ (v * r₀) * (3 : ℝ) ^ (β * (v * r₀) * s)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hA, ← Real.rpow_mul (by norm_num)]
  congr 3
  ring

/-- The mean of the moments of the cells is the first moment of the spatial average. -/
theorem order_mean_cellMoment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℤ) (hN : 2 ≤ N)
        [Fintype (cellIndex d (-N) (-2))],
        (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d (-N) (-2), ∫⁻ ω, ENNReal.ofReal
          (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e p N hN := by
  obtain ⟨γ₁, hγ₁, HD⟩ := order_inviscid_directions d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HM⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot e ξ he hξ p hp N hN _ ↦ ?_⟩
  have : Nonempty (cellIndex d (-N) (-2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  refine le_trans (le_of_eq ?_) (HD γ hγ (hle.trans (min_le_left ..)) M hM hrot e ξ he hξ p hp N hN).2
  simp only [order_spatialAvg_eq]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)),
    lintegral_finsetSum' _ fun y _ ↦ HM γ hγ (hle.trans (min_le_right ..)) M hM hrot ξ p
      (zero_le_two.trans hp) N hN y]

/-- The sum over the levels, `s = (k + 1) L₀`, of terms with a negative exponent. -/
theorem order_geometric_levels {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ (L₀ : ℕ), 1 ≤ L₀ → ∀ (B : ℝ), 0 ≤ B →
    ∀ (n : ℕ) (f : ℕ → ℝ≥0∞) (S : ℝ≥0∞),
      (∀ k < n, f k ≤ ENNReal.ofReal (B * (3 : ℝ) ^ (-θ * ((k + 1) * L₀ : ℕ))) * S) →
      ∑ k ∈ Finset.range n, f k ≤ ENNReal.ofReal (B * G) * S := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (3 : ℝ) ^ (-θ) := ⟨_, rfl⟩
  have hr₀ : 0 < r := by rw [hr]; positivity
  have hr₁ : r < 1 := hr ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)
  have h1r : 0 < 1 - r := sub_pos.2 hr₁
  refine ⟨(1 - r)⁻¹, (one_le_inv₀ h1r).2 (by linarith only [hr₀]), fun L₀ hL B hB n f S hf ↦ ?_⟩
  have hk (k : ℕ) : (3 : ℝ) ^ (-θ * ((k + 1) * L₀ : ℕ)) ≤ r ^ k := by
    rw [Real.rpow_mul (by norm_num), ← hr, Real.rpow_natCast]
    exact pow_le_pow_of_le_one hr₀.le hr₁.le ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hL))
  calc ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (B * r ^ k) * S :=
        Finset.sum_le_sum fun k hk' ↦ (hf k (Finset.mem_range.1 hk')).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk k) hB)) le_rfl)
    _ = ENNReal.ofReal (B * ∑ k ∈ Finset.range n, r ^ k) * S := by
        rw [← Finset.sum_mul, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB)) le_rfl
        rw [← tsum_geometric_of_lt_one hr₀.le hr₁]
        exact (summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum _ fun k _ ↦ by positivity

end QuenchedIntermittency
