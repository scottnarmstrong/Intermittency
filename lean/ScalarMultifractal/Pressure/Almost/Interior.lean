module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Lower.Ninth.Real
import QuenchedIntermittency.Zero.Limits.Lower

/-!
# The interior lower bound on a fixed cube, at the depth `k_N ~ log N`

Step 1 of the proof of Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:164`) at positive
viscosity: Theorem 3.1 of *Quenched intermittency* at the orders `p ≥ 2`, and Lemma 6.6(b) = (e.pr.window) at the
orders `p < 2`, for a fixed cube `U ⊆ A_*`, a fixed level `η` of the energy, `m = 0`, `n = -N` and
`k = k_N = ⌈(3/c₀) log (N+3)⌉`. **Lemma 6.6(b) is a hypothesis here** (`hW`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

/-- At the depth `k_N` the losses in the scales are polynomial in `N`. -/
private theorem exists_prefactor_ge {c₀ A : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hA : 0 < A) (i : ℕ) (a T : ℝ) :
    ∃ c E : ℝ, 0 < c ∧ ∀ N : ℕ, (0 : ℝ) ≤ Ninth.depth c₀ N →
      c * ((N : ℝ) + 3) ^ (-E) ≤
        A * (((Ninth.depth c₀ N : ℝ) + 3) ^ i)⁻¹ * (3 : ℝ) ^ (-(a * (T + Ninth.depth c₀ N))) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set K : ℝ := 4 / c₀ + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨A * (K ^ i)⁻¹ * (3 : ℝ) ^ (-(a * T)), i + |a| * (4 / c₀) * Real.log 3, by positivity, fun N hD ↦ ?_⟩
  set D : ℝ := (Ninth.depth c₀ N : ℝ)
  have hx : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have hDle : D ≤ 4 / c₀ * Real.log ((N : ℝ) + 3) := Ninth.depth_le hc₀ hc₁ N
  have h1 : D + 3 ≤ K * ((N : ℝ) + 3) := by
    have h := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one))
      (show 0 ≤ 4 / c₀ by positivity)
    rw [hK, add_mul, one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h2 : ((N : ℝ) + 3) ^ (-(|a| * (4 / c₀) * Real.log 3)) ≤ (3 : ℝ) ^ (-(a * D)) := by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_abs_self a) hD).trans
      (mul_le_mul_of_nonneg_left hDle (abs_nonneg a))) hl3.le
    linarith
  calc _ = A * ((K * ((N : ℝ) + 3)) ^ i)⁻¹ * ((3 : ℝ) ^ (-(a * T)) *
        ((N : ℝ) + 3) ^ (-(|a| * (4 / c₀) * Real.log 3))) := by
        rw [neg_add, Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_natCast, mul_pow, mul_inv]
        ring
    _ ≤ A * ((D + 3) ^ i)⁻¹ * ((3 : ℝ) ^ (-(a * T)) * (3 : ℝ) ^ (-(a * D))) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 2; ring

/-- The choice of the depth `k_N` in a lower bound of the form of Theorem 3.1 of *Quenched intermittency*, for one
model, one order and one cube `U` of scale `m'`: `H` is that lower bound with `m = 0`, for all small viscosities and
all depths `k`. -/
private theorem events_of_interior_bound {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar p η c₀ Cα C₁ h A a : ℝ}
    {e' : Vec d} {k₀ Δ i : ℕ} {kin m' : ℤ} {z : Fin d → ℤ} (hη : 0 < η) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hC₁ : 1 ≤ C₁)
    (hΔ : 1 ≤ Δ) (hh : 0 < h) (hA : 0 < A) (hkin : 0 ≤ kin)
    (H : ∀ ν : {v : ℝ // 0 < v}, ∀ n : ℤ, molecularRatio ν.1 γ cstar (n + 2) ≤ 1 / h → ∀ hl : n + 2 ≤ 0,
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin → ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
        (C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((0 - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) + (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
            (cube (latticePt m' z) m') ω) ξ) →
          ENNReal.ofReal (A * (((k : ℝ) + 3) ^ i)⁻¹ * (3 : ℝ) ^ (-(a * ((0 - m' + k : ℤ) : ℝ)))) *
            structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 n hl ≤
          ENNReal.ofReal (cellAvg (lowCellsOf n m' z) fun y ↦ Book.Ch02.vecNorm
            (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω) ξ) ^ p))) :
    ∃ (c E C₁ : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → -(N : ℤ) ≤ m' ∧ ∀ hl : -(N : ℤ) + 2 ≤ 0,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          ∃ G : Set (ℤ → ShellField d),
            M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
              η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                (cube (latticePt m' z) m') ω) ξ) →
              ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-E)) *
                structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl ≤
              ENNReal.ofReal (cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^ p) := by
  obtain ⟨c, E, hc, hcE⟩ := exists_prefactor_ge hc₀ hc₁ hA i a ((0 - m' : ℤ) : ℝ)
  -- (3.2) holds for large `k`
  obtain ⟨K, hK⟩ := Ninth.exists_eta_small (Cα := Cα) (γ := γ) (Δ := Δ) (η := η)
    (C₁ := C₁ * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (((0 - m' : ℤ) : ℝ) - 2))) (by positivity) hΔ hη
  have hT := Ninth.tendsto_depth hc₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hT.eventually_ge_atTop ((max (k₀ : ℤ) K : ℤ) : ℝ)).and
    (Ninth.eventually_depth_le hc₀ ((kin - m' : ℤ) : ℝ)))
  refine ⟨c, E, C₁, N₀, hc, fun N hN ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have h1 : max (k₀ : ℤ) K ≤ Ninth.depth c₀ N := by exact_mod_cast h1
  have h2 : Ninth.depth c₀ N + 2 + (kin - m') ≤ N := by exact_mod_cast h2
  have hk0 : (k₀ : ℤ) ≤ Ninth.depth c₀ N := (le_max_left _ _).trans h1
  have hk00 : 0 ≤ Ninth.depth c₀ N := (Int.natCast_nonneg k₀).trans hk0
  refine ⟨by omega, fun hl ↦ ?_⟩
  filter_upwards [(Zero.qizero_tendsto_molecularRatio γ cstar (-(N : ℤ) + 2)).eventually
    (gt_mem_nhds (one_div_pos.2 hh))] with ν hν
  obtain ⟨G, hG, hGb⟩ := H ν (-(N : ℤ)) hν.le hl (Ninth.depth c₀ N) hk0 (by omega)
  refine ⟨G, hG.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))), fun ω hω ξ hξ hη' ↦ ?_⟩
  · rw [Real.rpow_def_of_pos (by positivity)]
    have h := mul_le_mul_of_nonneg_left (Ninth.depth_ge (c₀ := c₀) N) hc₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc₀.ne'] at h
    exact Real.exp_le_exp.2 (by linarith)
  · refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (hGb ?_ ω hω ξ hξ hη')
    · refine (hcE N (by exact_mod_cast hk00)).trans_eq ?_
      push_cast
      rfl
    · refine le_trans (le_of_eq ?_) (hK _ ((le_max_right _ _).trans h1))
      rw [show 2 * Cα * Real.sqrt γ * ((0 - m' : ℤ) : ℝ) = 2 * Cα * Real.sqrt γ * (((0 - m' : ℤ) : ℝ) - 2) +
        2 * Cα * Real.sqrt γ * 2 by ring, Real.rpow_add (by norm_num)]
      ring

/-- **The lower bounds of Step 1 at small viscosity**, for all orders `p ∈ (1, P]`, every cube `U ⊆ A_*` and every level
`η`: from Theorem 3.1 of *Quenched intermittency* if `p ≥ 2`. Conditional: for `p < 2` this is the hypothesis `hW`,
which is Lemma 6.6(b) of *The multifractal structure*, (e.pr.window), in the form of the conclusion of
`QuenchedIntermittency.qgood_lower_bound_interior_of_subquadratic_window_tests`. -/
theorem exists_interior_events (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hW : haveI : NeZero d := ⟨by omega⟩
      ∃ (C₆ c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      ∀ Cmol ≥ (0 : ℝ), ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) γstar,
        let h := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 1 < p → p < 2 →
        let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
        ∀ (m : ℤ) (hmn : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
        let U := cube (latticePt m' y) m'
        U ⊆ cube (0 : Vec d) (m - 2) →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
          ∀ η > (0 : ℝ),
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
            ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
            ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
              (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
              ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) (P : ℝ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 < p → p ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
      ∀ η : ℝ, 0 < η → ∃ (c E C₁ : ℝ) (N₀ : ℕ), 0 < c ∧
        ∀ N : ℕ, N₀ ≤ N → -(N : ℤ) ≤ m' ∧ ∀ hl : -(N : ℤ) + 2 ≤ 0,
          ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
            ∃ G : Set (ℤ → ShellField d),
              M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
              ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
                η ≤ vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
                  (cube (latticePt m' z) m') ω) ξ) →
                ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-E)) *
                  structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl ≤
                ENNReal.ofReal (cellAvg (lowCellsOf (-(N : ℤ)) m' z) fun y ↦ Book.Ch02.vecNorm
                  (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) ξ) ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cflat, c₀, Cexp, Cα, C₆, C₁, k₀, Δ, hcf, -, hc₀, hc₀₁, -, -, -, hC₁, -, hΔ, HL⟩ :=
    lower_bound_interior d hd cstar hcstar κ hκ
  obtain ⟨cs, γ₁, hcs, -, h₁, HL⟩ := HL 1 zero_le_one
  obtain ⟨D₆, d₀, Dα, D₁, D, l₀, Λ, hd₀, hd₀₁, -, hD₁, -, -, hΛ, HW⟩ := hW
  obtain ⟨cw, γ₂, hcw, h₂, HW⟩ := HW 1 zero_le_one
  have hP : 0 < max P 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨γ₃, h₃, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 (c := (max P 1 / cflat) ^ (-2 : ℝ)) (by positivity)
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min h₁ (lt_min h₂ h₃), fun γ hγ hle M hM hrot p hp hpP e' he m' z hU η hη ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, hγh⟩ := HT γ hγ hle.2.2
  have hh0 : (0 : ℝ) < blockLength κ γ := zero_lt_one.trans_le hh
  have hkin (x : ℤ) : 0 ≤ max 2 x * blockLength κ γ + 2 := by
    have : 0 < blockLength κ γ := by exact_mod_cast hh0
    have := mul_nonneg ((by norm_num : (0 : ℤ) ≤ 2).trans (le_max_left 2 x)) this.le
    omega
  rcases le_or_gt 2 p with hp2 | hp2
  · have hpf : p ≤ cflat * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hγh (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one,
        div_le_iff₀' hcf] at h
      exact (hpP.trans (le_max_left _ _)).trans h
    refine events_of_interior_bound M (γ := γ) (cstar := cstar) (k₀ := k₀) (Cα := Cα) (i := 0) (A := cs ^ p * η ^ (p / 2))
      (a := γ * (growthExponent d p * (1 + Cexp / (blockLength κ γ : ℝ)) - p / 2)) hη hc₀ hc₀₁ hC₁ hΔ hh0 (by positivity)
      (hkin ⌈C₆ * p / (blockLength κ γ : ℝ)⌉) fun ν n hν hl k hk hk' ↦ ?_
    obtain ⟨G, hG, hGb⟩ := HL γ hγ hle.1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he p hp2 hpf n hν 0 hl m' z hU
      (by omega) k hk hk'
    refine ⟨G, hG, fun hs ω hω ξ hξ hη' ↦ ?_⟩
    have h := hGb η hη hs ω hω ξ hξ hη'
    simp only [pow_zero, inv_one, mul_one]
    exact h
  · refine events_of_interior_bound M (γ := γ) (cstar := cstar) (k₀ := l₀) (Cα := Dα) (i := 6) (A := cw * η) (a := D * Real.sqrt γ) hη hd₀ hd₀₁ hD₁ hΛ hh0 (by positivity)
      (hkin ⌈D₆ * p / (blockLength κ γ : ℝ)⌉) fun ν n hν hl k hk hk' ↦ ?_
    obtain ⟨G, hG, hGb⟩ := HW γ ⟨hγ, hle.2.1⟩ { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he p hp hp2 n hν 0 hl m' z
      hU k hk hk'
    exact ⟨G, hG, hGb η hη⟩

end ScalarMultifractal.Pressure.Almost
