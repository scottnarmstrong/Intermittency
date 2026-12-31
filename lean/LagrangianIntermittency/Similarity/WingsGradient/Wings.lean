module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.WingsGradient.Algebra
import LagrangianIntermittency.Similarity.WingsGradient.Limits
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Propagation.Law.BlockLen

/-! # Theorem 3.11, Steps 2 and 3, from the cube-level bounds (`sections/04:105-113`)

`liwa_wings` takes the conclusion of Lemma 4.4 on one cube as data, for an observable with tail
probability `Q γ hγ M m n ξ e = ℙ[Z ≥ e]` (`ξ` any datum with `A ξ`, `S γ` the condition on `γ`) and
levels `e = e^{x(p) H}`, `x(p) = α + v p`, `δ = C/h`, `K₀ = K w(p)`, and gives both forms of
Theorem 3.11 with the rate `I(x(p)) = v p²/2`:
(a) at fixed `γ`, with the tilt `s = L p/√h`, `L² = 32 C/v`; (b) along `γ_N → 0`, with `κ` any
admissible block exponent, `δ_N = C/h_N → 0` and `s ↓ 0`. It serves `Z = |𝔹_Q ξ|` (`liwa_cube`),
`Z = D_Q[ξ]/σ̄_m` (`liwd_cube`) and the path observables (`PathWings.ljwing_wings`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.WingsGradient

noncomputable section

variable {d : ℕ}

/-- `ℙ[Z ≥ e]` for `Z = D_Q[ξ]/σ̄_m`, `Q` uniform in `𝒞_n(□_{m-2})` and independent of the
shells. -/
@[expose] def liwa_dissFrac (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (e : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ if e ≤
    dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m then 1 else 0) ∂M.P.toMeasure

/-- Theorem 3.11(a) and (b) from the cube-level bounds `hcube`. The hypothesis on the laws
`(M N).P` in (a) is the one of the statements and is not used. -/
theorem liwa_wings {ι : Type*} {cstar κ v α y₀ p₀ : ℝ} {x I w : ℝ → ℝ} {S : ℝ → Prop}
    {A : ι → Prop} {Q : ∀ γ : ℝ, S γ → ABKModel d → ℤ → ℤ → ι → ℝ → ℝ≥0∞}
    (hcube : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, ∃ γhat C K : ℝ, 0 < γhat ∧ 1 ≤ C ∧ 0 ≤ K ∧
      ∀ (γ : ℝ) (hγ : S γ), γ ≤ γhat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, p₀ ≤ p → 2 * p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ ξ : ι, A ξ →
        let H : ℝ := height M.nu γ cstar m n
        let δ : ℝ := C / blockLength κ γ
        0 < H →
        Q γ hγ M m n ξ (Real.exp (x p * H)) ≤
          ENNReal.ofReal (Real.exp (-(v / 2 - δ) * p ^ 2 * H + K * w p)) ∧
        ∀ s : ℝ, 0 < s → 3 * s ≤ p →
          2 * δ * (p + 3 * s) ^ 2 * H + 2 * (K * w p) + Real.log 4 ≤ v / 2 * s ^ 2 * H →
          ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
            δ * (p + 2 * s) ^ 2) * H - K * w p - Real.log 2)) ≤
          Q γ hγ M m n ξ (Real.exp (x p * H)))
    (hS : ∀ γ, S γ → 0 < γ) (hv : 0 < v) (hp₀ : 0 < p₀) (hκ : 2 / 3 < κ) (hx : ∀ p, x p = α + v * p)
    (hI : ∀ p, I (x p) = v / 2 * p ^ 2) (hy₀ : x p₀ = y₀) :
    (∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
      ∀ (γ : ℝ) (hγ : S γ), γ ≤ γR → ∀ p : ℝ, p₀ ≤ p →
      p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) →
      (∀ N, IsRotationInvariant (M N)) → (∀ N, (M N).P = (M 0).P) →
      ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      ∀ ξ : ι, A ξ →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ Q γ hγ (M N) (m N) (n N) ξ (Real.exp (x p * H N))
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp
          (H N * (-I (x p) * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp
          (H N * (-I (x p) * (1 - CR / blockLength κ γ) + ε))))) ∧
    ∀ (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, S (γ N)), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop →
      ∀ ξ : ι, A ξ → ∀ y : ℝ, y₀ ≤ y →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ Q (γ N) (hγ N) (M N) (m N) (n N) ξ (Real.exp (y * H N))
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ENNReal.ofReal (Real.exp (H N * (-I y - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I y + ε)))) := by
  obtain ⟨c, hc, hc1, hcube⟩ := hcube
  refine ⟨⟨c / 2, by positivity, by linarith, fun R ↦ ?_⟩, ?_⟩
  · obtain ⟨γhat, C, K, hγ, hC1, hK, hcube⟩ := hcube R
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    obtain ⟨L, hL0, hL2⟩ : ∃ L : ℝ, 0 ≤ L ∧ L ^ 2 = 32 * C / v :=
      ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
    obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ (max (9 * L ^ 2) 1) one_pos
    refine ⟨min γhat γ₀, 6 * L + 8 * L ^ 2 + 8 * C / v, lt_min hγ hγ₀, by positivity, ?_⟩
    intro γ hγ' hγγ p hp hpc M hM hrot _ m n hnm hρ hH ξ hξ H Pr
    have hγ0 := hS γ hγ'
    have hp0 : 0 < p := hp₀.trans_le hp
    obtain ⟨hh1, -⟩ := hthr γ hγ0 (hγγ.trans (min_le_right _ _))
    set h : ℝ := (blockLength κ γ : ℝ) with hh
    have h9 : 9 * L ^ 2 ≤ h := (le_max_left _ _).trans hh1
    have h1 : 1 ≤ h := (le_max_right _ _).trans hh1
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt h := ⟨_, rfl⟩
    rw [← hr]
    have hr2 : r ^ 2 = h := by rw [hr]; exact Real.sq_sqrt (by linarith)
    have hr1 : 1 ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hr0 : 0 < r := by linarith
    have h3L : 3 * L ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hs3 : 3 * (L * p / r) ≤ p := by
      rw [show 3 * (L * p / r) = 3 * L * p / r by ring, div_le_iff₀ hr0]
      nlinarith
    have hs0 : 0 < L * p / r := by
      have h2 : 0 < L ^ 2 := by rw [hL2]; positivity
      have : 0 < L := lt_of_le_of_ne hL0 fun h0 ↦ by rw [← h0] at h2; norm_num at h2
      positivity
    have hN : ∀ N, 0 < H N → _ := fun N hN ↦
      hcube γ hγ' (hγγ.trans (min_le_left _ _)) (M N) (hM N) (hrot N) (m N) (n N) (hnm N) (hρ N)
        p hp (by linarith) ξ hξ hN
    have hcond := liwa_condition hv hC0 hL0 hL2 hp0.le hr1 hs3
    have htheta := liwa_theta hC0 hL0 hp0.le hr1 hs3
    have hexp := liwa_lower_exponent hv hC0 hL0 hp0.le hr1 (L := L) (C := C)
    rw [hr2] at hcond htheta hexp
    rw [hI]
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · have key := liwa_lower_eventually (K₀ := K * w p) (p := p) (Pr := Pr) (H := H)
        (δ := fun _ ↦ C / h)
        hv hH (Eventually.of_forall fun N hN0 ↦ (hN N hN0).2) (s := L * p / r)
        (θ := 4 * C * p ^ 2 / h) hs0 hs3 hε
        (Eventually.of_forall fun _ ↦ hcond) (Eventually.of_forall fun _ ↦ htheta)
      filter_upwards [key, hH.eventually_gt_atTop 0] with N hN1 hN0
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hN1
      exact mul_le_mul_of_nonneg_left (by linarith) hN0.le
    · have key := liwa_upper_eventually (K₀ := K * w p) (p := p) (Pr := Pr) (H := H)
        (δ := fun _ ↦ C / h)
        hH (Eventually.of_forall fun N hN0 ↦ (hN N hN0).1)
        (θ := v / 2 * p ^ 2 * ((6 * L + 8 * L ^ 2 + 8 * C / v) / h)) hε
        (Eventually.of_forall fun _ ↦ ?_)
      · filter_upwards [key] with N hN1
        refine hN1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
        ring
      · have e : v / 2 * p ^ 2 * ((6 * L + 8 * L ^ 2 + 8 * C / v) / h) =
            p ^ 2 * (v / 2 * (6 * L + 8 * L ^ 2) + 4 * C) / h := by field_simp; ring
        rw [e, show C / h * p ^ 2 = p ^ 2 * C / h by ring]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : 0 ≤ p ^ 2 * (v / 2 * (6 * L + 8 * L ^ 2) + 3 * C) := by positivity
        nlinarith
  · intro R γ hγ' hγ0 M hM hrot m n hnm hρ hH ξ hξ y hy H Pr
    have hγ : ∀ N, 0 < γ N := fun N ↦ hS _ (hγ' N)
    obtain ⟨γhat, C, K, hγhat, hC1, hK, hcube⟩ := hcube R
    obtain ⟨p, hp, rfl⟩ : ∃ p, p₀ ≤ p ∧ x p = y := by
      refine ⟨(y - α) / v, ?_, by rw [hx]; field_simp; ring⟩
      rw [le_div_iff₀ hv]
      rw [← hy₀, hx] at hy
      linarith
    have hp0 : 0 < p := hp₀.trans_le hp
    rw [hI]
    have hhN := pglaw_blockLength_atTop (κ := κ) (by linarith) hγ hγ0
    have hδ : Tendsto (fun N ↦ C / blockLength κ (γ N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hhN
    have hrange := liwa_eventually_range (c := c) (p := 2 * p) hc (by positivity)
      ((hhN.eventually_gt_atTop 0).mono fun N hN ↦ mul_pos (hγ N) hN)
      (pglaw_blockLength_mul hκ hγ hγ0)
    have hgood := ((hγ0.eventually (ge_mem_nhds hγhat)).and hrange).mono fun N h hN0 ↦
      hcube (γ N) (hγ' N) h.1 (M N) (hM N) (hrot N) (m N) (n N) (hnm N) (hρ N) p hp h.2 ξ hξ hN0
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨s, hs0, hs3, hsε⟩ : ∃ s : ℝ, 0 < s ∧ 3 * s ≤ p ∧
          3 * v * p * s + 4 * v * s ^ 2 ≤ ε / 3 := by
        have h1 := min_le_left (p / 3) (ε / (15 * v * p))
        have h2 : min (p / 3) (ε / (15 * v * p)) * (15 * v * p) ≤ ε :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        have h0 : 0 < min (p / 3) (ε / (15 * v * p)) := by positivity
        generalize min (p / 3) (ε / (15 * v * p)) = s at h0 h1 h2
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * v * s by positivity)
        exact ⟨s, h0, by linarith, by nlinarith⟩
      have hc' : ∀ᶠ N in atTop, 4 * (C / blockLength κ (γ N) * (p + 3 * s) ^ 2) ≤
          v / 2 * s ^ 2 := by
        have hη : 0 < v / 8 * s ^ 2 / (p + 3 * s) ^ 2 := by positivity
        filter_upwards [hδ.eventually (ge_mem_nhds hη)] with N hN
        calc 4 * (C / blockLength κ (γ N) * (p + 3 * s) ^ 2)
            ≤ 4 * (v / 8 * s ^ 2 / (p + 3 * s) ^ 2 * (p + 3 * s) ^ 2) := by gcongr
          _ = v / 2 * s ^ 2 := by field_simp; ring
      have hθ : ∀ᶠ N in atTop, C / blockLength κ (γ N) * (p + 2 * s) ^ 2 ≤ ε / 3 := by
        have hη : 0 < ε / 3 / (p + 2 * s) ^ 2 := by positivity
        filter_upwards [hδ.eventually (ge_mem_nhds hη)] with N hN
        calc C / blockLength κ (γ N) * (p + 2 * s) ^ 2
            ≤ ε / 3 / (p + 2 * s) ^ 2 * (p + 2 * s) ^ 2 := by gcongr
          _ = ε / 3 := by field_simp
      have key := liwa_lower_eventually (K₀ := K * w p) (p := p) (Pr := Pr) (H := H)
        (δ := fun N ↦ C / blockLength κ (γ N))
        hv hH (hgood.mono fun N hN h0 ↦ (hN h0).2) hs0 hs3 (by positivity : 0 < ε / 3) hc' hθ
      filter_upwards [key, hH.eventually_gt_atTop 0] with N hN hN0
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hN
      exact mul_le_mul_of_nonneg_left (by linarith) hN0.le
    · have hη : 0 < ε / 2 / p ^ 2 := by positivity
      have key := liwa_upper_eventually (K₀ := K * w p) (p := p) (Pr := Pr) (H := H)
        (δ := fun N ↦ C / blockLength κ (γ N))
        hH (hgood.mono fun N hN h0 ↦ (hN h0).1) (θ := ε / 2) (half_pos hε)
        ((hδ.eventually (ge_mem_nhds hη)).mono fun N hN ↦ by
          calc C / blockLength κ (γ N) * p ^ 2 ≤ ε / 2 / p ^ 2 * p ^ 2 := by gcongr
            _ = ε / 2 := by field_simp)
      filter_upwards [key] with N hN
      refine hN.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
      ring

end

end LagrangianIntermittency.WingsGradient
