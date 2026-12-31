module

public import IntermittentField.Exponents.Second.Lower
import IntermittentField.Heights.Profile
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.Limit.Dict

/-!
# Second order: the lower bound of (e.B.second), assembly (08:262-263)

At fixed small `ν`: `c₁ ≤ ∑_k τ_k ≤ a_N ∑_k ⨍_Q 𝔼 M(U_Q; u^ν_0[e_k])² + c₁/2` (`extwo_lower_ineq`); then `ν ↓ 0` with
`extwo_osc_limit` gives `𝒮⁰_2(N) ≥ c (N+2)^{-24} 3^{γN}` for `N ≥ 3`, and `N = 2` is `exconv_face`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- For small `ν` and `N ≥ 3`: `c₁ ≤ a_N ∑_k ⨍_Q 𝔼 M(U_Q; u^ν_0[e_k])² + c₁/2`. -/
theorem extwo_lower_ineq (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c₁ : ℝ, 0 < γ₀ ∧ 0 < c₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C₂ Ct L : ℝ, 0 < C₂ ∧ 0 < Ct ∧ 0 ≤ L ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (N : ℤ), 3 ≤ N →
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), ENNReal.ofReal c₁ ≤
        ENNReal.ofReal (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) *
          (Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6) ^ 4) *
          ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoOsc { M with nu := ν.1, nu_pos := ν.2 } N (Pi.single k 1) ω)
            ∂M.P.toMeasure + ENNReal.ofReal (c₁ / 2) := by
  obtain ⟨γb, C₂, hb, hC₂, HE⟩ := extwo_energy_nu d hd cstar hc
  obtain ⟨Ct, γt, hCt, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γd, c₁, hγd, hc₁, HD⟩ := extwo_energy_lower d hd cstar hc
  obtain ⟨γm, hγm, HMo⟩ := ivpre_R_moments d cstar hc.1
  refine ⟨min (min (min γb γt) γd) γm, c₁, lt_min (lt_min (lt_min hb hγt) hγd) hγm, hc₁, fun γ hγ hle ↦ ?_⟩
  have hγb : γ ≤ γb := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγt' : γ ≤ γt := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγd' : γ ≤ γd := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  obtain ⟨B, hB, HB⟩ := HMo γ hγ (hle.trans (min_le_right _ _)) 4
  have hBq : B ^ (1 / 2 : ℝ) = ENNReal.ofReal (B ^ (1 / 2 : ℝ)).toReal :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB.ne)).symm
  obtain ⟨L, hL, HLe⟩ := extwo_lower_error (E := d * ((B ^ (1 / 2 : ℝ)).toReal + 1) * (Ct + 1)) (c₁ := c₁)
    (by positivity) hc₁ d
  refine ⟨C₂, Ct, L, hC₂, hCt, hL, fun M hM hrot N hN ↦ ?_⟩
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0 : ℝ) ≤ (N : ℝ) * (2 * d + L) := by positivity
  have ht1 : (1 : ℝ) ≤ 2 * (N : ℝ) * (2 * d + L) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hνe : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ν.1 ≤ profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) := by
    have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝[>] 0) :=
      tendsto_comap
    exact (hv.mono_right nhdsWithin_le_nhds).eventually (eventually_le_nhds (profile_pos hγ hc.1 _))
  filter_upwards [hνe, HD γ hγ hγd' M hM hrot] with ν hν1 hν2
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  have hη : ∀ y, y - 0 ∈ cellIndex d (-N) (0 - 2) → M'.P.toMeasure {ω | Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6 <
      exjZ M' (N := 0) (fun _ ↦ latticePt (-N) y) (-N + 2) ω} ≤
      ENNReal.ofReal ((Ct + 1) * Real.exp (-((N : ℝ) * (2 * d + L)))) ^ 2 := fun y _ ↦ by
    refine (HT γ M' hM hrot hγt' _ (-N + 2) (by omega) (2 * (N : ℝ) * (2 * d + L)) ht1).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (-(2 * (N : ℝ) * (2 * d + L))) = Real.exp (-((N : ℝ) * (2 * d + L))) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [mul_pow, ← this]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Ct]) (Real.exp_pos _).le
  have hY := HE γ hγ hγb M' hM hrot N hN _ _ B hν1 hη (HB M' hM hrot ⟨M'.nu, M'.nu_pos⟩)
  have herr : (d : ℝ≥0∞) * (ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹) * B ^ (1 / 2 : ℝ) *
      ENNReal.ofReal ((Ct + 1) * Real.exp (-((N : ℝ) * (2 * d + L))))) ≤ ENNReal.ofReal (c₁ / 2) := by
    rw [hBq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (HLe N (by omega)))
    have hw : 0 ≤ (((3 : ℝ) ^ (-N)) ^ d)⁻¹ := by positivity
    have hq : 0 ≤ (B ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_nonneg
    have := Real.exp_pos (-((N : ℝ) * (2 * d + L)))
    have h1 : (d : ℝ) * (((((3 : ℝ) ^ (-N)) ^ d)⁻¹) * ((B ^ (1 / 2 : ℝ)).toReal * ((Ct + 1) *
        Real.exp (-((N : ℝ) * (2 * d + L)))))) = (((3 : ℝ) ^ (-N)) ^ d)⁻¹ * ((d * (B ^ (1 / 2 : ℝ)).toReal * (Ct + 1)) *
        Real.exp (-((N : ℝ) * (2 * d + L)))) := by ring
    rw [mul_assoc, h1]
    gcongr
    nlinarith
  exact hν2.trans (hY.trans (add_le_add le_rfl herr))

/-- The lower bound of (e.B.second): `𝒮⁰_2(N) ≥ c (N+2)^{-24} 3^{γN}`. -/
theorem extwo_two_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ c : ℝ, 0 < c ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal (c * ((N : ℝ) + 2) ^ (-(24 : ℝ)) * (3 : ℝ) ^ (γ * N)) ≤
        inviscidStructureFn M e' 2 N hN := by
  obtain ⟨γa, c₁, ha, hc₁, HI⟩ := extwo_lower_ineq d hd cstar hc
  obtain ⟨γo, hγo, HO⟩ := extwo_osc_limit d hd cstar hc
  obtain ⟨γf, hγf, HF⟩ := exconv_face d hd cstar hc
  refine ⟨min (min (min γa γo) γf) 1, lt_min (lt_min (lt_min ha hγo) hγf) one_pos, fun γ hγ hle ↦ ?_⟩
  have hγa : γ ≤ γa := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγo' : γ ≤ γo := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγf' : γ ≤ γf := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := hle.trans (min_le_right _ _)
  obtain ⟨C₂, Ct, L, hC₂, hCt, hL, HI'⟩ := HI γ hγ hγa
  obtain ⟨Co, hCo, HO'⟩ := HO γ hγ hγo'
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c₂ : ℝ := 1 + 2 * (2 * d + L) with hc₂
  set A₀ : ℝ := 36 * C₂ * Ct ^ 4 * c₂ ^ 24 with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  refine ⟨min (c₁ / (2 * d * Co * A₀)) 1, lt_min (by positivity) one_pos, fun M hM hrot e' he N hN ↦ ?_⟩
  by_cases h3 : 3 ≤ N
  · choose Lk hLk using fun k : Fin d ↦ HO' M hM hrot e' he N h3 k
    have := ivlim_neBot
    have hlim := ge_of_tendsto (b := ENNReal.ofReal c₁) ((ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun k _ ↦ (hLk k).1)
      (Or.inr ENNReal.ofReal_ne_top)).add_const (ENNReal.ofReal (c₁ / 2))) (HI' M hM hrot N h3)
    have hsum : ∑ k, Lk k ≤ d * (ENNReal.ofReal Co * inviscidStructureFn M e' 2 N hN) := by
      refine (Finset.sum_le_sum fun k _ ↦ (hLk k).2).trans ?_
      simp
    set a : ℝ := 4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + 2 * (N : ℝ) * (2 * d + L)) ^ 6) ^ 4 with ha
    have ha0 : 0 ≤ a := by positivity
    have hhalf : ENNReal.ofReal (c₁ / 2) ≤ ENNReal.ofReal a * (d * (ENNReal.ofReal Co *
        inviscidStructureFn M e' 2 N hN)) := by
      have e : ENNReal.ofReal c₁ = ENNReal.ofReal (c₁ / 2) + ENNReal.ofReal (c₁ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      rw [e] at hlim
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
        (hlim.trans (add_le_add (mul_le_mul' le_rfl hsum) le_rfl))
    by_cases hS : inviscidStructureFn M e' 2 N hN = ⊤
    · rw [hS]; exact le_top
    rw [← ENNReal.ofReal_toReal hS] at hhalf ⊢
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hhalf
    refine ENNReal.ofReal_le_ofReal ?_
    have hfin := extwo_lower_final (c₁ := c₁) (A₀ := A₀) (Co := Co) (P := ((N : ℝ) + 2) ^ 24)
      (T := (3 : ℝ) ^ (-(γ * N))) (D := d) hA₀0 hCo hdpos (by positivity) (by positivity) ENNReal.toReal_nonneg
      (extwo_lower_a hC₂ hCt hL hγ1 hc₂ N h3) hhalf
    have e1 : (((N : ℝ) + 2) ^ 24 * (3 : ℝ) ^ (-(γ * N)))⁻¹ = ((N : ℝ) + 2) ^ (-(24 : ℝ)) * (3 : ℝ) ^ (γ * N) := by
      have hN2 : (0 : ℝ) ≤ (N : ℝ) + 2 := by positivity
      rw [mul_inv, Real.rpow_neg hN2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv,
        show ((24 : ℝ)) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1] at hfin
    refine le_trans ?_ hfin
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · have h2 : N = 2 := by omega
    subst h2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((HF γ hγ hγf' M hM hrot e' he 2 le_rfl).2 2 hN)
    have h9 : (3 : ℝ) ^ (γ * ((2 : ℤ) : ℝ)) ≤ 9 := by
      calc (3 : ℝ) ^ (γ * ((2 : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = 9 := by norm_num
    have h4 : ((((2 : ℤ) : ℝ) + 2) ^ (-(24 : ℝ))) ≤ 1 / 16 := by
      rw [show (((2 : ℤ) : ℝ) + 2) = 4 by norm_num, Real.rpow_neg (by norm_num)]
      have : (4 : ℝ) ^ (24 : ℝ) = 4 ^ (24 : ℕ) := Real.rpow_natCast 4 24
      rw [this]
      norm_num
    have h5 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by norm_num
    rw [h5]
    have hmin : min (c₁ / (2 * d * Co * A₀)) 1 ≤ 1 := min_le_right _ _
    have hmin0 : 0 ≤ min (c₁ / (2 * d * Co * A₀)) 1 := le_min (by positivity) zero_le_one
    refine le_trans (b := 1 * (1 / 16) * 9) ?_ (le_of_eq (by norm_num))
    gcongr

end IntermittentField
