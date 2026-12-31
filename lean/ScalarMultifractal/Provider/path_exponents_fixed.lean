module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.inviscid_selection
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

import LagrangianIntermittency.Frozen.aemeasurable_quenchedLag
import LagrangianIntermittency.Similarity.Share.Cells
import ScalarMultifractal.Paths.Fixed.Band
import ScalarMultifractal.Paths.Fixed.Clock
import ScalarMultifractal.Paths.Fixed.Moments
import ScalarMultifractal.Paths.Rate.Main

/-! # Path exponents at a fixed intensity (Theorem 3.20)

Source: `sections/02-results.tex:252-262`, proof in `sections/12-paths.tex:17-56`. The bounds of `S^L_p` and the lower
bound of `D^L_p` are `path_rate_bounds`; the upper bound of `D^L_p` is in `Paths/Fixed/Moments.lean`. Here they pass
to the maximal structure function (Doob), to the averages over the slopes, to the time exponent (the clock) and to the upper and lower limits as `ν ↓ 0`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open scoped ENNReal NNReal
open ScalarMultifractal.Paths.Fixed

namespace ScalarMultifractal.Provider

/-- Theorem 3.20 (path exponents at a fixed intensity), in the form. -/
theorem path_exponents_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
      let J : Fin 3 → ABKModel d → ℤ → ℤ → Vec d → ℝ≥0∞ := fun i M' m n ξ ↦
        ![lagStructureFn M' hd hγ' p m n ξ, lagMaxStructureFn M' hd hγ' p m n ξ,
          lagDissipationFn M' hd hγ' p m n ξ] i
      let Javg : Fin 3 → ABKModel d → ℤ → ℤ → ℝ≥0∞ := fun i M' m n ↦
        ![lagStructureFnAvg M' hd hγ' p m n, lagMaxStructureFnAvg M' hd hγ' p m n,
          lagDissipationFnAvg M' hd hγ' p m n] i
      (∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ),
        Tendsto (fun k ↦ m k - n k) atTop atTop →
        (∀ k, ν k ≤ s₀ (m k)) →
        Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ (κ' / p)) atTop (𝓝 0) →
        let Mk : ℕ → ABKModel d := fun k ↦ { M with nu := ν k, nu_pos := hν k }
        (∀ᶠ k in atTop,
          0 < diffusiveTime (Mk k) (n k) ∧
          0 < diffusiveTime (Mk k) (m k) ∧
          diffusiveTime (Mk k) (n k) ≠ diffusiveTime (Mk k) (m k)) ∧
        (∀ᶠ k in atTop,
          ∀ (π : Measure (Vec d)) [IsFiniteMeasure π],
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagStructureFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π) ∧
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagMaxStructureFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π) ∧
            AEMeasurable (fun z : (ℤ → ShellField d) × Vec d ↦
                quenchedLagDissipationFn (Mk k) hd hγ' p (m k) (n k) z.2 z.1)
              ((Mk k).P.toMeasure.prod π)) ∧
        ∀ i : Fin 3,
          (∀ᶠ k in atTop, (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
              0 < J i (Mk k) (m k) (n k) ξ ∧ J i (Mk k) (m k) (n k) ξ < ⊤) ∧
            0 < Javg i (Mk k) (m k) (n k) ∧ Javg i (Mk k) (m k) (n k) < ⊤) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            |Real.logb 3 ((3 : ℝ) ^ (-(n k : ℝ) * p) * (J i (Mk k) (m k) (n k) ξ).toReal) /
              ((m k - n k : ℤ) : ℝ) - ξe p| ≤ ε) ∧
          Tendsto (fun k ↦ Real.logb 3 ((3 : ℝ) ^ (-(n k : ℝ) * p) *
            (Javg i (Mk k) (m k) (n k)).toReal) / ((m k - n k : ℤ) : ℝ)) atTop (𝓝 (ξe p)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            |Real.log ((3 : ℝ) ^ (-(m k : ℝ) * p) * (J i (Mk k) (m k) (n k) ξ).toReal) /
              Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k)) -
                (p - ξe p) / (2 - γ)| ≤ ε) ∧
          Tendsto (fun k ↦ Real.log ((3 : ℝ) ^ (-(m k : ℝ) * p) *
              (Javg i (Mk k) (m k) (n k)).toReal) /
              Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k))) atTop
            (𝓝 ((p - ξe p) / (2 - γ)))) ∧
      ∀ i : Fin 3,
        let Jsup : ℕ → Vec d → ℝ≥0∞ := fun N ξ ↦ limsup (fun ν : {v : ℝ // 0 < v} ↦
          J i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ)) ξ) nuZero
        let Jinf : ℕ → Vec d → ℝ≥0∞ := fun N ξ ↦ liminf (fun ν : {v : ℝ // 0 < v} ↦
          J i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ)) ξ) nuZero
        let Jsupavg : ℕ → ℝ≥0∞ := fun N ↦ limsup (fun ν : {v : ℝ // 0 < v} ↦
          Javg i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ))) nuZero
        let Jinfavg : ℕ → ℝ≥0∞ := fun N ↦ liminf (fun ν : {v : ℝ // 0 < v} ↦
          Javg i { M with nu := ν.1, nu_pos := ν.2 } 0 (-(N : ℤ))) nuZero
        (∀ᶠ N : ℕ in atTop, (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            0 < Jsup N ξ ∧ Jsup N ξ < ⊤ ∧ 0 < Jinf N ξ ∧ Jinf N ξ < ⊤) ∧
          0 < Jsupavg N ∧ Jsupavg N < ⊤ ∧ 0 < Jinfavg N ∧ Jinfavg N < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsup N ξ).toReal) / N - ξe p| ≤ ε ∧
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinf N ξ).toReal) / N - ξe p| ≤ ε) ∧
        Tendsto (fun N : ℕ ↦ Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsupavg N).toReal) / N)
          atTop (𝓝 (ξe p)) ∧
        Tendsto (fun N : ℕ ↦ Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinfavg N).toReal) / N)
          atTop (𝓝 (ξe p)) := by
  have : NeZero d := ⟨by omega⟩
  intro nuZero
  have hV : nuZero.NeBot := comap_neBot fun t ht ↦ by
    obtain ⟨x, hxt, hx⟩ := nonempty_of_mem (inter_mem ht self_mem_nhdsWithin : t ∩ Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ))
    exact ⟨⟨x, hx⟩, hxt⟩
  obtain ⟨c, γ₁, hγ₁, hc, hγ₁0, H⟩ := path_rate_bounds d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂0, HC⟩ := exists_abs_log_diffusiveTime_div_le d hd cstar hcstar
  refine ⟨c, min γ₁ γ₂, (min_le_left _ _).trans hγ₁, hc, lt_min hγ₁0 hγ₂0, fun γ hγ hγ0 ↦ ?_⟩
  intro hγ' h pmax
  have hγ1 : γ ≤ 1 := by linarith [hγ'.2]
  obtain ⟨κ', Csel, hκ', hκ'1, hCsel, H⟩ := H γ hγ (hγ0.trans (min_le_left _ _))
  obtain ⟨B, hB, HC⟩ := HC γ hγ (hγ0.trans (min_le_right _ _)) hγ1
  refine ⟨κ', Csel, hκ', hκ'1, hCsel, fun M hM hRot ↦ ?_⟩
  obtain ⟨s₀, hs₀, hsel, ξe, hξe, H⟩ := H M hM hRot
  refine ⟨s₀, hs₀, hsel, ξe, hξe, fun p hp ↦ ?_⟩
  intro J Javg
  have hp0 : 0 < p := by linarith [hp.1]
  have ha : κ' / p ≤ 1 := (div_le_one hp0).2 (by linarith [hp.1])
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- the two-sided bounds for the three moments and their averages, along every sequence in the regime
  have hband := fun (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ) hmn hνs hreg (ε : ℝ) (hε : 0 < ε) ↦
    eventually_lagMoments_bounds (M := fun k ↦ { M with nu := ν k, nu_pos := hν k }) hd hγ' hcstar.1 hp.1
      (fun _ ↦ hM) hmn (H p hp ν hν m n hmn hνs hreg) hε
  refine ⟨fun ν hν m n hmn hνs hreg ↦ ?_, fun i ↦ ?_⟩
  · -- sequences in the regime
    intro Mk
    have hN : Tendsto (fun k ↦ ((m k - n k : ℤ) : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp hmn
    have hclock := HC M hM hRot s₀ hs₀ (κ' / p) ha ν hν m n hmn hνs hreg
    have hy := hN.atTop_mul_const hl
    have hpos : ∀ k l, 0 < diffusiveTime (Mk k) l := fun k l ↦
      div_pos (by positivity) (LagrangianIntermittency.Share.sigmaBar_pos (Mk k) l)
    -- both exponents of a quantity between the bounds
    have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ X : ℝ≥0∞,
        ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (ξe p - ε / 3) * ((m k - n k : ℤ) : ℝ))) ≤ X ∧
          X ≤ ENNReal.ofReal ((3 : ℝ) ^ ((n k : ℝ) * p + (ξe p + ε / 3) * ((m k - n k : ℤ) : ℝ))) →
        (0 < X ∧ X < ⊤) ∧
        |Real.logb 3 ((3 : ℝ) ^ (-(n k : ℝ) * p) * X.toReal) / ((m k - n k : ℤ) : ℝ) - ξe p| ≤ ε ∧
        |Real.log ((3 : ℝ) ^ (-(m k : ℝ) * p) * X.toReal) /
          Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k)) - (p - ξe p) / (2 - γ)| ≤ ε ∧
        diffusiveTime (Mk k) (n k) ≠ diffusiveTime (Mk k) (m k) := by
      intro ε hε
      filter_upwards [hclock, hN.eventually_gt_atTop 0, hy.eventually_ge_atTop (2 * B),
        hy.eventually_ge_atTop (2 * (|p - ξe p| * B) / (ε / 3))] with k h1 h2 h3 h4 X hX
      obtain ⟨hX0, hXt, hr⟩ := rate_of_bounds h2 hX.1 hX.2
      have ht := time_rate_of_rate (p := p) (g := 2 - γ) (ENNReal.toReal_pos hX0.ne' hXt.ne) (by linarith) h2
        (by positivity) h1 h3 (by rw [div_le_iff₀ (by positivity)] at h4; linarith) hr
      have em : -((n k : ℝ) * p + p * ((m k - n k : ℤ) : ℝ)) = -(m k : ℝ) * p := by push_cast; ring
      rw [em, mul_div_cancel₀ _ (three_ne_zero' ℝ)] at ht
      rw [← neg_mul] at hr
      refine ⟨⟨hX0, hXt⟩, hr.trans (by linarith), ht.2, fun he ↦ ht.1 ?_⟩
      change Real.log (diffusiveTime (Mk k) (n k) / diffusiveTime (Mk k) (m k)) = 0
      rw [he, div_self (hpos k (m k)).ne', Real.log_one]
    have hall := fun (ε : ℝ) (hε : 0 < ε) ↦
      (key ε hε).and (hband ν hν m n hmn hνs hreg (ε / 3) (by positivity))
    refine ⟨?_, .of_forall fun k π _ ↦ aemeasurable_quenchedLag d hd cstar hcstar γ hγ' (Mk k) hM hRot p
      (by linarith [hp.1]) (m k) (n k) π, fun i ↦ ⟨?_, fun ε hε ↦ ?_, ?_, fun ε hε ↦ ?_, ?_⟩⟩
    · filter_upwards [hall 1 one_pos] with k hk
      exact ⟨hpos k _, hpos k _, (hk.1 _ (hk.2 0).2).2.2.2⟩
    · filter_upwards [hall 1 one_pos] with k hk
      exact ⟨fun ξ hξ ↦ (hk.1 _ ((hk.2 i).1 ξ hξ)).1, (hk.1 _ (hk.2 i).2).1⟩
    · filter_upwards [hall ε hε] with k hk ξ hξ
      exact (hk.1 _ ((hk.2 i).1 ξ hξ)).2.1
    · exact tendsto_of_forall_abs_sub_le fun ε hε ↦ (hall ε hε).mono fun k hk ↦ (hk.1 _ (hk.2 i).2).2.1
    · filter_upwards [hall ε hε] with k hk ξ hξ
      exact (hk.1 _ ((hk.2 i).1 ξ hξ)).2.2.1
    · exact tendsto_of_forall_abs_sub_le fun ε hε ↦ (hall ε hε).mono fun k hk ↦ (hk.1 _ (hk.2 i).2).2.2.1
  · -- the limits as `ν ↓ 0` at each depth
    intro Jsup Jinf Jsupavg Jinfavg
    let Q : ℕ → {v : ℝ // 0 < v} → Prop := fun N v ↦
      v.1 ≤ s₀ 0 ∧ (3 : ℝ) ^ (N : ℤ) * (v.1 / s₀ 0) ^ (κ' / p) ≤ 1 / ((N : ℝ) + 1)
    have hQ : ∀ N, ∀ᶠ v in nuZero, Q N v := by
      intro N
      have h1 : Tendsto (fun v : ℝ ↦ (3 : ℝ) ^ (N : ℤ) * (v / s₀ 0) ^ (κ' / p)) (𝓝 0) (𝓝 0) := by
        have h2 := ((continuous_id.div_const (s₀ 0)).tendsto (0 : ℝ)).rpow_const (p := κ' / p)
          (Or.inr (by positivity))
        have h3 := h2.const_mul ((3 : ℝ) ^ (N : ℤ))
        simpa only [id_eq, zero_div, Real.zero_rpow (div_pos hκ' hp0).ne', mul_zero] using h3
      have hv : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) nuZero (𝓝 0) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      exact (hv.eventually (ge_mem_nhds (hs₀ 0).1)).and ((h1.comp hv).eventually (ge_mem_nhds (by positivity)))
    have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ∧ ∀ v, Q N v →
        (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p - ε) * (N : ℝ))) ≤
            J i { M with nu := v.1, nu_pos := v.2 } 0 (-(N : ℤ)) ξ ∧
          J i { M with nu := v.1, nu_pos := v.2 } 0 (-(N : ℤ)) ξ ≤
            ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p + ε) * (N : ℝ)))) ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p - ε) * (N : ℝ))) ≤
          Javg i { M with nu := v.1, nu_pos := v.2 } 0 (-(N : ℤ)) ∧
        Javg i { M with nu := v.1, nu_pos := v.2 } 0 (-(N : ℤ)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p + ε) * (N : ℝ))) := by
      intro ε hε
      refine (tendsto_natCast_atTop_atTop.eventually_gt_atTop 0).and
        (eventually_forall_of_forall_seq (fun N ↦ (hQ N).exists) fun v hv ↦ ?_)
      have e : ∀ N : ℕ, (0 : ℤ) - -(N : ℤ) = N := fun N ↦ by ring
      have h1 := hband (fun N ↦ (v N).1) (fun N ↦ (v N).2) (fun _ ↦ 0) (fun N ↦ -(N : ℤ))
        (by simp only [e]; exact tendsto_natCast_atTop_atTop) (fun N ↦ (hv N).1)
        (by
          simp only [e]
          exact squeeze_zero (fun N ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (div_nonneg (v N).2.le (hs₀ 0).1.le) _)) (fun N ↦ (hv N).2)
            tendsto_one_div_add_atTop_nhds_zero_nat) ε hε
      filter_upwards [h1] with N hN
      have h2 := hN i
      simp only [e, Int.cast_neg, Int.cast_natCast, neg_mul] at h2
      exact h2
    have hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ X : ℝ≥0∞,
        X ∈ Set.Icc (ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p - ε) * (N : ℝ))))
          (ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * p) + (ξe p + ε) * (N : ℝ)))) →
        0 < X ∧ X < ⊤ ∧ |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * X.toReal) / N - ξe p| ≤ ε := by
      intro ε hε
      filter_upwards [key ε hε] with N hN X hX
      have := rate_of_bounds hN.1 hX.1 hX.2
      rwa [neg_neg] at this
    have hξ : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        (0 < Jsup N ξ ∧ Jsup N ξ < ⊤ ∧ |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsup N ξ).toReal) / N - ξe p| ≤ ε) ∧
        0 < Jinf N ξ ∧ Jinf N ξ < ⊤ ∧
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinf N ξ).toReal) / N - ξe p| ≤ ε := by
      intro ε hε
      filter_upwards [key ε hε, hlim ε hε] with N hN hX ξ hξ
      have := limsup_liminf_mem_Icc ((hQ N).mono fun v hv ↦ (hN.2 v hv).1 ξ hξ)
      exact ⟨hX _ this.1, hX _ this.2⟩
    have havg : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (0 < Jsupavg N ∧ Jsupavg N < ⊤ ∧
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jsupavg N).toReal) / N - ξe p| ≤ ε) ∧
        0 < Jinfavg N ∧ Jinfavg N < ⊤ ∧
          |Real.logb 3 ((3 : ℝ) ^ ((N : ℝ) * p) * (Jinfavg N).toReal) / N - ξe p| ≤ ε := by
      intro ε hε
      filter_upwards [key ε hε, hlim ε hε] with N hN hX
      have := limsup_liminf_mem_Icc ((hQ N).mono fun v hv ↦ (hN.2 v hv).2)
      exact ⟨hX _ this.1, hX _ this.2⟩
    refine ⟨?_, fun ε hε ↦ (hξ ε hε).mono fun N hN ξ h1 ↦ ⟨(hN ξ h1).1.2.2, (hN ξ h1).2.2.2⟩,
      tendsto_of_forall_abs_sub_le fun ε hε ↦ (havg ε hε).mono fun N hN ↦ hN.1.2.2,
      tendsto_of_forall_abs_sub_le fun ε hε ↦ (havg ε hε).mono fun N hN ↦ hN.2.2.2⟩
    filter_upwards [hξ 1 one_pos, havg 1 one_pos] with N h1 h2
    exact ⟨fun ξ h ↦ ⟨(h1 ξ h).1.1, (h1 ξ h).1.2.1, (h1 ξ h).2.1, (h1 ξ h).2.2.1⟩, h2.1.1, h2.1.2.1, h2.2.1, h2.2.2.1⟩

end ScalarMultifractal.Provider
