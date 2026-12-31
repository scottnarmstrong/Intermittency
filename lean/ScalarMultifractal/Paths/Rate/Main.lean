module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.inviscid_selection
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

import AnomalousScaling.Frozen.Defs.growthExponent
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Ext.Scale.Eta
import LagrangianIntermittency.PathMoments.LowerCell.Theta
import ScalarMultifractal.Paths.Rate.Lower
import ScalarMultifractal.Paths.Rate.Upper
import ScalarMultifractal.Pressure.Join.Exponent

/-!
# The rates of the path moments at a fixed law

Steps 1 and 2 of the proof of Theorem 3.20 (`sections/12-paths.tex:22-52`): the lower bound for the moment of the mean
dissipation and the upper bound for the structure function of the path, with the diffusivities `σ̄_m(0)`, the
selection exponent `κ'` of *The intermittent field*, Theorem 3.1, and the inviscid exponent `ξ_p`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- In the range `p ≤ c (γh)^{-1/2}` the exponent is below `p`. -/
private theorem exponent_lt {d : ℕ} {γ h p c C x : ℝ} (hγ : 0 < γ) (hh : 1 ≤ h) (hp : 2 ≤ p) (hc : 0 < c) (hC : 0 < C)
    (hcC : c * (1 + C) ≤ 1) (hpc : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)))
    (hx : x ≤ γ * growthExponent d p * (1 + C / h)) : x < p := by
  have hh0 : 0 < h := by linarith
  have hγh : 0 < γ * h := by positivity
  have h1 : γ * p ^ 2 ≤ c ^ 2 := by
    have h2 : p ^ 2 ≤ c ^ 2 * (γ * h)⁻¹ := by
      refine (pow_le_pow_left₀ (by linarith) hpc 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hγh.le, ← Real.rpow_neg_one]
      norm_num
    rw [← div_eq_mul_inv, le_div_iff₀ hγh] at h2
    nlinarith only [h2, mul_le_mul_of_nonneg_left hh (mul_nonneg hγ.le (sq_nonneg p))]
  have hA : 0 ≤ growthExponent d p ∧ growthExponent d p ≤ p ^ 2 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [growthExponent]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith only [hp, hd0, mul_nonneg hd0 (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p - 1)), sq_nonneg p,
      mul_nonneg hd0 (sq_nonneg p)]
  have hCh : 1 + C / h ≤ 1 + C := by
    gcongr; exact div_le_self hC.le hh
  have hc1 : c ≤ 1 := by nlinarith only [hcC, hc, hC]
  calc x ≤ γ * growthExponent d p * (1 + C / h) := hx
    _ ≤ γ * p ^ 2 * (1 + C) := mul_le_mul (mul_le_mul_of_nonneg_left hA.2 hγ.le) hCh (by positivity) (by positivity)
    _ ≤ c ^ 2 * (1 + C) := by gcongr
    _ = c * (c * (1 + C)) := by ring
    _ ≤ 1 := by nlinarith only [hc, hc1, hcC]
    _ < p := by linarith

/-- **Steps 1 and 2 of the proof of Theorem 3.20**: in the regime `3^N (ν_k / σ̄_{m_k}(0))^{κ'/p} → 0`, eventually, for
every unit slope `ξ`, `S^L_p` and `D^L_p` are at least `3^{np + (ξ_p - ε) N}`, and `S^L_p ≤ 3^{np + (ξ_p + ε) N}`. -/
theorem path_rate_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let nuZero : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
    ∃ c γ0 : ℝ, ∃ hγ032 : γ0 ≤ 1 / 32, 0 < c ∧ 0 < γ0 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγ0 : γ ≤ γ0),
      have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hγ0.trans hγ032⟩
      let h : ℝ := blockLength κ γ
      let pmax : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∃ κ' Csel : ℝ, 0 < κ' ∧ κ' < 1 ∧ 0 < Csel ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ s₀ : ℤ → ℝ,
        (∀ m, 0 < s₀ m ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) nuZero (𝓝 (s₀ m))) ∧
      let u : {v : ℝ // 0 < v} → ℤ → Vec d → (ℤ → ShellField d) → Vec d → ℝ :=
        fun ν m ξ ω ↦ TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
          (coeffField ν.1 m ω)
          (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0
      (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m →
        ∀ p : ℝ, 1 ≤ p →
          (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v})
              (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
            eLpNorm (fun x ↦ u t m ξ ω x - u t' m ξ ω x) ⊤
              (volume.restrict (cube 0 m))) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
            ENNReal.ofReal (Csel * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ *
              (ν.1 / s₀ m) ^ (κ' / p))) ∧
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pmax, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ p ∈ Set.Icc 2 pmax,
      ∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ),
        Tendsto (fun k ↦ m k - n k) atTop atTop →
        (∀ k, ν k ≤ s₀ (m k)) →
        Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ (κ' / p)) atTop (𝓝 0) →
        let Mk : ℕ → ABKModel d := fun k ↦ { M with nu := ν k, nu_pos := hν k }
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < lagStructureFn (Mk k) hd hγ' p (m k) (n k) ξ ∧
          0 < lagDissipationFn (Mk k) hd hγ' p (m k) (n k) ξ ∧
          ENNReal.ofReal ((3 : ℝ) ^
            ((n k : ℝ) * p + (ξe p - ε) * ((m k - n k : ℤ) : ℝ))) ≤
              lagStructureFn (Mk k) hd hγ' p (m k) (n k) ξ ∧
          ENNReal.ofReal ((3 : ℝ) ^
            ((n k : ℝ) * p + (ξe p - ε) * ((m k - n k : ℤ) : ℝ))) ≤
              lagDissipationFn (Mk k) hd hγ' p (m k) (n k) ξ ∧
          lagStructureFn (Mk k) hd hγ' p (m k) (n k) ξ ≤
            ENNReal.ofReal ((3 : ℝ) ^
              ((n k : ℝ) * p + (ξe p + ε) * ((m k - n k : ℤ) : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, γ₁, hc₁, hγ₁, HL⟩ := Paths.Rate.exists_theta_lower d hd cstar hcstar κ hκ
  obtain ⟨c₂, γ₂, hc₂, hγ₂, HU⟩ := Paths.Rate.exists_lagStructureFn_upper d hd cstar hcstar κ hκ
  obtain ⟨c₃, C, hc₃, hC, HE⟩ := Pressure.Join.exists_isInviscidExponent_iff d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, HE⟩ := HE 0
  obtain ⟨γ₄, hγ₄, HS⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HT⟩ := ivscale_eta_exists d hd cstar hcstar.1
  obtain ⟨γ₆, hγ₆, -, HB⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  refine ⟨min (min c₁ c₂) (min c₃ (1 + C)⁻¹), min (1 / 32) (min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ γ₆))),
    min_le_left _ _, by positivity, by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle0, ⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  obtain ⟨_, _, κ', Cs, -, -, hκ', HS⟩ := HS γ hγ hle₄
  refine ⟨κ', max Cs 1, hκ'.1, hκ'.2, lt_max_of_lt_right one_pos, fun M hM hRot ↦ ?_⟩
  obtain ⟨s₀, hs₀, -⟩ := HT γ hγ hle₅ M hM
  obtain ⟨-, hsel, -⟩ := HS M hM hRot s₀ fun m ↦ (hs₀ m).2.1
  obtain ⟨-, _, HE⟩ := HE γ hγ hle₃
  obtain ⟨ξe, hiff, hlim, -, -, hbd, -⟩ := HE M hM hRot
  have hsel' : ∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m → ∀ p : ℝ, 1 ≤ p →
      (∫⁻ ω, ivlim_osc m ξ ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (max Cs 1 * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p)) := by
    intro m ξ ν hν p hp
    refine (hsel m ξ ν hν p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ Book.Ch02.vecNorm ξ := norm_nonneg _
    have h2 : 0 ≤ (ν.1 / s₀ m) ^ (κ' / p) := Real.rpow_nonneg (div_nonneg ν.2.le (hs₀ m).1.le) _
    gcongr
    exact le_max_left _ _
  have hR : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (zero_le_one.trans (HB γ hγ hle₆).1)) _
  refine ⟨s₀, fun m ↦ ⟨(hs₀ m).1, (hs₀ m).2.1⟩, hsel', ξe, fun p hp ↦ ?_, fun p hp ν hν m n hmn hνs hreg ε hε ↦ ?_⟩
  · have hp₃ := hp.2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR)
    exact ⟨(hiff p hp.1 hp₃ _).2 rfl, fun x ↦ (hiff p hp.1 hp₃ x).1⟩
  have hp₁ := hp.2.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hR)
  have hp₂ := hp.2.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hR)
  have hp₃ := hp.2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR)
  have hp₄ := hp.2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR)
  have hp1 : 1 ≤ p := by linarith [hp.1]
  have hx : 0 < ξe p := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (hbd p hp.1 hp₃).1)
  have hxp : ξe p < p := exponent_lt hγ (HB γ hγ hle₆).1 hp.1 (by positivity) hC
    (inv_mul_cancel₀ (by positivity)).le hp₄ (hbd p hp.1 hp₃).2
  have hrate := fun (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) ↦ (hlim e' he' p hp.1 hp₃).1
  have hCs : 0 < max Cs 1 := lt_max_of_lt_right one_pos
  filter_upwards [HL γ ⟨hγ, hle0⟩ hle₁ p hp.1 hp₁ M hM hRot s₀ (fun m ↦ (hs₀ m).1) (fun m ↦ (hs₀ m).2.2) κ' _ hκ'.1 hκ'.2
      hCs (fun m ξ ν hν ↦ hsel' m ξ ν hν p hp1) _ hx hrate ν hν m n hmn hνs hreg ε hε,
    HU γ ⟨hγ, hle0⟩ hle₂ p hp.1 hp₂ M hM hRot s₀ (fun m ↦ (hs₀ m).1) κ' _ hCs
      (fun m ξ ν hν ↦ hsel' m ξ ν hν p hp1) _ hx hxp hrate ν hν m n hmn hνs hreg ε hε] with k hL hU ξ hξ
  have h1 := (hL ξ hξ).trans (PathMoments.ljlowA_theta_le_lagStructureFn { M with nu := ν k, nu_pos := hν k } hd
    ⟨hγ, hle0⟩ hM hcstar.1 hp.1 (m k) (n k) (Measure.dirac ξ))
  have h2 := (hL ξ hξ).trans (PathMoments.ljlowA_theta_le_lagDissipationFn { M with nu := ν k, nu_pos := hν k } hd
    ⟨hγ, hle0⟩ hp.1 (m k) (n k) (Measure.dirac ξ))
  rw [lintegral_dirac] at h1 h2
  have h0 : 0 < ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (ξe p - ε) * ((m k - n k : ℤ) : ℝ))) :=
    ENNReal.ofReal_pos.2 (by positivity)
  exact ⟨h0.trans_le h1, h0.trans_le h2, h1, h2, hU ξ hξ⟩

end ScalarMultifractal
