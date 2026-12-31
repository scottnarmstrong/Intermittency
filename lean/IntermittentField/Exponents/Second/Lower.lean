module

public import IntermittentField.Exponents.Second.Upper
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Joining.Chain.Const
import IntermittentField.Exponents.Oscillation.Sum.Main
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Heights.Profile
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# Second order: the lower bound of (e.B.second) (08:262-263)

For `N ≥ 3`: `c₁ ≤ ∑_k τ_k(ν)` (Step 1), `extwo_energy_nu` with `t = 2N(2d+L)` and the oscillation sum
(`exosc_sum`, `exosc_sum_limit`, with `ν ↓ 0`) give `𝒮⁰_2(N) ≥ c (N+2)^{-24} 3^{γN}`; `N = 2` is `exconv_face`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The weights `w_m = 1/#𝒞_{-N}(A_*)` of `exosc_sum` for the windows `U_Q`. -/
theorem extwo_weights [NeZero d] {N : ℤ} (hN : 3 ≤ N) {m : Fin d → ℤ}
    (hm : m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset) :
    0 ≤ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ ∧
      (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ ≤ (3 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (-(N * d : ℤ)) ∧
      cube (latticePt (-N) m) (((2 : ℕ) : ℤ) - N) ⊆ Metric.ball (0 : Vec d) (1 / 4) := by
  refine ⟨by positivity, ?_, ?_⟩
  · have hc : Nat.card (cellIndex d (-N) (0 - 2)) = 3 ^ (d * (0 - 2 - -N).toNat) := by
      rw [Nat.card_coe_set_eq]
      exact TwoLevel.ncard_cellIndex_eq_pow (by omega)
    have e : (((-2 - -N).toNat : ℕ) : ℤ) = N - 2 := by omega
    rw [hc]
    push_cast
    simp only [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (three_ne_zero' ℝ), Nat.cast_mul, e]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    push_cast; linarith
  · rw [show (((2 : ℕ) : ℤ) - N) = -N + 2 by push_cast; ring]
    exact extwo_window (d := d) hN (y := m) (by simpa using hm)

/-- Choice of `L`: the error of the energy bound at depth `N` is at most `c₁/2`. -/
theorem extwo_lower_error {E c₁ : ℝ} (hE : 0 < E) (hc : 0 < c₁) (d : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℤ, 1 ≤ N →
      (((3 : ℝ) ^ (-N)) ^ d)⁻¹ * (E * Real.exp (-((N : ℝ) * (2 * d + L)))) ≤ c₁ / 2 := by
  refine ⟨max 0 (Real.log (2 * E / c₁)), le_max_left _ _, fun N hN ↦ ?_⟩
  set L := max 0 (Real.log (2 * E / c₁)) with hL
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (((3 : ℝ) ^ (-N)) ^ d)⁻¹ ≤ Real.exp (2 * (N : ℝ) * d) := by
    rw [zpow_neg, inv_pow, inv_inv]
    calc ((3 : ℝ) ^ N) ^ d ≤ Real.exp (2 * (N : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) (extwo_three_zpow_le N (by omega)) d
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-((N : ℝ) * L)) ≤ c₁ / (2 * E) := by
    have hlog : Real.log (2 * E / c₁) ≤ L := le_max_right _ _
    have h0 : 0 ≤ L := le_max_left _ _
    have : -((N : ℝ) * L) ≤ Real.log (c₁ / (2 * E)) := by
      rw [show c₁ / (2 * E) = (2 * E / c₁)⁻¹ by field_simp, Real.log_inv]
      nlinarith
    exact (Real.exp_le_exp.2 this).trans_eq (Real.exp_log (by positivity))
  calc _ ≤ Real.exp (2 * (N : ℝ) * d) * (E * Real.exp (-((N : ℝ) * (2 * d + L)))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = E * Real.exp (-((N : ℝ) * L)) := by
        rw [← mul_assoc, mul_comm _ E, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ E * (c₁ / (2 * E)) := mul_le_mul_of_nonneg_left h2 hE.le
    _ = c₁ / 2 := by field_simp

/-- The averaged window oscillations converge as `ν ↓ 0` and are bounded by `C 𝒮⁰_2(N)`. -/
theorem extwo_osc_limit (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ Co : ℝ, 0 < Co ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 3 ≤ N) (k : Fin d), ∃ L : ℝ≥0∞, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        ∫⁻ ω, ENNReal.ofReal (extwoOsc { M with nu := ν.1, nu_pos := ν.2 } N (Pi.single k 1) ω)
          ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 L) ∧
        L ≤ ENNReal.ofReal Co * inviscidStructureFn M e' 2 N (by omega) := by
  have hκ : (2 / 3 : ℝ) < 5 / 6 ∧ (5 / 6 : ℝ) < 1 := by norm_num
  obtain ⟨γB, crg, hγB, hcrg, HS⟩ := exosc_sum d hd cstar hc (5 / 6) hκ
  obtain ⟨γA, hγA, HL⟩ := exosc_sum_limit d hd cstar hc.1
  obtain ⟨γ', crg', hγ', hcrg', hcrg'le, -, H'⟩ := exjchain_const hκ.1 hcrg one_pos
  refine ⟨min (min γB γA) γ', lt_min (lt_min hγB hγA) hγ', fun γ hγ hle ↦ ?_⟩
  have h1 : γ ≤ γB := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : γ ≤ γA := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  obtain ⟨hpos, h4⟩ := H' γ hγ (hle.trans (min_le_right _ _))
  have hp : (2 : ℝ) ≤ crg * (γ * (blockLength (5 / 6) γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    calc (2 : ℝ) ≤ 4 := by norm_num
      _ ≤ _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_right hcrg'le (Real.rpow_nonneg hpos.le _)
  obtain ⟨Co, hCo, HS'⟩ := HS γ hγ h1 2 le_rfl hp 2 ((3 : ℝ) ^ (2 * d)) (one_le_pow₀ (by norm_num))
  refine ⟨Co, hCo, fun M hM hrot e' he N hN k ↦ ?_⟩
  set Z := (finite_cellIndex d (-N) (0 - 2)).toFinset with hZ
  have hw : ∀ m ∈ Z, 0 ≤ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ ∧ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ ≤
      (3 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (-(N * d : ℤ)) ∧
      cube (latticePt (-N) m) (((2 : ℕ) : ℤ) - N) ⊆ Metric.ball (0 : Vec d) (1 / 4) :=
    fun m hm ↦ extwo_weights hN hm
  have hS := HS' M hM hrot e' (Pi.single k 1) he (extwo_vecNorm_single k) N (by omega) Z
    (fun _ ↦ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹) hw
  have := HL γ hγ h2 M hM hrot 2 zero_le_two 2 (Pi.single k 1) N Z
    (fun _ ↦ (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹) (fun m hm ↦ ⟨(hw m hm).1, (hw m hm).2.2⟩)
  have e : (((2 : ℕ) : ℤ) - N) = -N + 2 := by push_cast; ring
  simp only [e] at hS this
  exact ⟨_, this, hS⟩

/-- The constant `a_N = 4 C₂ 3^{-γ(N-2)} K⁴` of `extwo_energy_nu` is at most `A₀ (N+2)^{24} 3^{-γN}`. -/
theorem extwo_lower_a {C₂ Ct L γ c₂ : ℝ} (hC₂ : 0 < C₂) (hCt : 0 < Ct) (hL : 0 ≤ L) (hγ1 : γ ≤ 1)
    (hc₂ : c₂ = 1 + 2 * (2 * d + L)) (N : ℤ) (hN : 3 ≤ N) :
    4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6) ^ 4 ≤
      (36 * C₂ * Ct ^ 4 * c₂ ^ 24) * (((N : ℝ) + 2) ^ 24 * (3 : ℝ) ^ (-(γ * N))) := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : (0 : ℝ) ≤ 2 * d + L := by positivity
  have h1 : (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) ≤ 9 * (3 : ℝ) ^ (-(γ * N)) := by
    rw [show -(γ * ((N : ℝ) - 2)) = 2 * γ + -(γ * N) by ring, Real.rpow_add (by norm_num)]
    have : (3 : ℝ) ^ (2 * γ) ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h9 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    exact mul_le_mul_of_nonneg_right (this.trans_eq h9) (Real.rpow_nonneg (by norm_num) _)
  have h2 : 1 + 2 * (N : ℝ) * (2 * d + L) ≤ c₂ * ((N : ℝ) + 2) := by
    have : c₂ * ((N : ℝ) + 2) = (1 + 2 * (N : ℝ) * (2 * d + L)) + ((N : ℝ) + 1 + 4 * (2 * d + L)) := by
      rw [hc₂]; ring
    linarith
  have h3 : (Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6) ^ 4 ≤ Ct ^ 4 * (c₂ ^ 24 * ((N : ℝ) + 2) ^ 24) := by
    have := pow_le_pow_left₀ (by positivity) h2 24
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow] at this
    exact this
  have h5 := mul_le_mul h1 h3 (by positivity) (by positivity)
  calc _ = 4 * C₂ * ((3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6) ^ 4) := by ring
    _ ≤ 4 * C₂ * (9 * (3 : ℝ) ^ (-(γ * N)) * (Ct ^ 4 * (c₂ ^ 24 * ((N : ℝ) + 2) ^ 24))) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

theorem extwo_lower_final {c₁ a A₀ Co P T s D : ℝ} (hA₀ : 0 < A₀) (hCo : 0 < Co) (hD : 0 < D)
    (hP : 0 < P) (hT : 0 < T) (hs : 0 ≤ s) (ha : a ≤ A₀ * (P * T)) (h : c₁ / 2 ≤ a * (D * (Co * s))) :
    c₁ / (2 * D * Co * A₀) * (P * T)⁻¹ ≤ s := by
  have h1 : c₁ / 2 ≤ A₀ * (P * T) * (D * (Co * s)) :=
    h.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

end IntermittentField
