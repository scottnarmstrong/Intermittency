module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Diff.Limit.Conclude
public import ScalarMultifractal.One.Pair.Common
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Diff.Limit.Quenched
import ScalarMultifractal.One.Diff.Limit.Realization
import ScalarMultifractal.One.Diff.Limit.TopEvents
import ScalarMultifractal.One.Diff.Limit.TruncatedMoment
import ScalarMultifractal.One.Diff.Limit.Viscosity
import ScalarMultifractal.One.Diff.Moments.Constants

/-! # The quenched estimate (Section 14.2, Step 8)

Source: `sections/14b-one.tex:556-579`, display `e.dif0.quenched`: almost surely the cells of `A_*` which miss `F_S`
on a positive proportion of the super-blocks have exponentially small mass. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.One.Blocks ScalarMultifractal.One.Pair ScalarMultifractal.One.Diff.Moments
open ScalarMultifractal.Levels.Parent
open ScalarMultifractal.One.Diff.Core
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Limit

/-- **Fatou's lemma for one level.** `mass n A` is the marked mass at the `n`-th viscosity. -/
private theorem exists_level_bound {Ω 𝒜 : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X m : Ω → ℝ≥0∞} {E : Set Ω}
    {C : ℝ≥0∞} {mass : ℕ → 𝒜 → Ω → ℝ≥0∞} {Ok : ℕ → 𝒜 → Prop}
    (hev : ∀ᶠ n in atTop, ∃ A, Ok n A ∧ AEMeasurable (fun ω ↦ E.indicator 1 ω * mass n A ω) P ∧
      ∫⁻ ω, E.indicator 1 ω * mass n A ω ∂P ≤ C)
    (hX : ∀ᵐ ω ∂P, ∀ A : ℕ → 𝒜, (∀ᶠ n in atTop, Ok n (A n)) → X ω ≤ m ω + liminf (fun n ↦ mass n (A n) ω) atTop) :
    ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧ ∫⁻ ω, Y ω ∂P ≤ C ∧ ∀ᵐ ω ∂P, ω ∈ E → X ω ≤ m ω + Y ω := by
  obtain ⟨A, hA⟩ := hev.choice
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  have hY (n : ℕ) := (hN (n + N) (Nat.le_add_left _ _)).2
  refine ⟨fun ω ↦ liminf (fun n ↦ E.indicator 1 ω * mass (n + N) (A (n + N)) ω) atTop, .liminf fun n ↦ (hY n).1, ?_, ?_⟩
  · exact (lintegral_liminf_le' fun n ↦ (hY n).1).trans
      ((liminf_le_liminf (.of_forall fun n ↦ (hY n).2)).trans_eq (liminf_const C))
  · filter_upwards [hX] with ω h hE
    refine (h A (hA.mono fun n h ↦ h.1)).trans_eq ?_
    simp only [Set.indicator_of_mem hE, Pi.one_apply, one_mul]
    rw [Filter.liminf_nat_add (fun n ↦ mass n (A n) ω) N]

/-- Arbitrarily large admissible numbers of blocks. -/
private theorem frequently_admissible (M₀ k s D : ℕ) (hD : 0 < D) :
    ∃ᶠ N : ℕ in atTop, M₀ ≤ N ∧ D ∣ N ∧ 10 * (s + 1) ≤ N ∧ 8 ≤ 2 / (k + 1 : ℝ) * (N - 3 * (N / 10) : ℕ) := by
  refine frequently_atTop.2 fun a ↦ ⟨D * (a + M₀ + 10 * (s + 1) + 8 * (k + 1)), ?_, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · exact le_trans (by lia) (Nat.le_mul_of_pos_left _ hD)
  · exact le_trans (by lia) (Nat.le_mul_of_pos_left _ hD)
  · exact le_trans (by lia) (Nat.le_mul_of_pos_left _ hD)
  · have h1 : a + M₀ + 10 * (s + 1) + 8 * (k + 1) ≤ D * (a + M₀ + 10 * (s + 1) + 8 * (k + 1)) :=
      Nat.le_mul_of_pos_left _ hD
    generalize D * (a + M₀ + 10 * (s + 1) + 8 * (k + 1)) = N at h1 ⊢
    have h2 : ((4 * (k + 1) : ℕ) : ℝ) ≤ ((N - 3 * (N / 10) : ℕ) : ℝ) := Nat.cast_le.2 (by lia)
    push_cast at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- **The estimate of one level**, with all the constants. -/
private theorem exists_level_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (s₀ J b g d₁ : ℕ) (K a γ₀ : ℝ), 1 ≤ K ∧ 0 < a ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
        IsWeakSeqCompact Z ∧ ∀ k : ℕ, ∃ (M₀ : ℕ) (C : ℝ), ∀ N, M₀ ≤ N → d₁ + 4 ∣ N → 10 * (s₀ + 1) ≤ N →
        8 ≤ 2 / (k + 1 : ℝ) * (N - 3 * (N / 10) : ℕ) → ∀ r < N * (b + g + 3), ∀ T : ℕ, 1 ≤ T →
        ∃ Y : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable Y M.P.toMeasure ∧
          ∫⁻ ω, Y ω ∂M.P.toMeasure ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(2 * T))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ω ∈ topEvent γ 1 d₁ (d₁ + 4) r N →
            traceMeasure (μ ω) (hμ ω) (cube 0 (-2) ∩ {x | (k + 1 : ℝ)⁻¹ < failedFraction
              (fun m z ↦ cellLaw (traceMeasure (μ ω) (hμ ω)) m z ∉ commonSet Z s₀ J K a)
                (b + g + 3) (b + g + 2) N r T x}) ≤
            ENNReal.ofReal (Real.exp (-(2 * T))) * traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) + Y ω := by
  obtain ⟨β, g₀, J, hβ, hJ, Ht⟩ := exists_truncated_moment d hd hcstar (κ := 3 / 4) (by norm_num)
  obtain ⟨s₀, hs₀⟩ := pow_unbounded_of_one_lt (45 * Real.sqrt d * J) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨η, K, v, γ₁, b, hη, hK, hv, hγ₁, Hf⟩ := exists_ae_failed_le d hd cstar hcstar g₀ hβ hJ hs₀.le
  obtain ⟨C₂, γ₂, hγ₂, Ht⟩ := Ht b g₀ v η le_rfl hv hη
  obtain ⟨γ₃, hγ₃, Hv⟩ := exists_eventually_viscosity d hcstar.1
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_annulusDepth d
  refine ⟨s₀, J, b, g₀, d₁, K, J * β, min γ₁ (min γ₂ γ₃), hK,
    mul_pos (Nat.cast_pos.2 hJ) hβ, lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle M hM hrot μ hμE hμ S hS half ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle3⟩ := hle
  obtain ⟨Z, hZr, hZc, Ht⟩ := Ht d₁ ((Nat.le_add_right _ _).trans hd₁) hd₁' γ hγ hle2 1 one_pos M hM hrot μ hμE hμ S hS
    half
  obtain ⟨ν, hν0, hν⟩ := Hf γ hγ hle1 M hM hrot μ hμE hμ
  refine ⟨Z, hZr, hZc, fun k ↦ ?_⟩
  obtain ⟨M₀, Ht⟩ := Ht (2 / (k + 1)) (by positivity)
  refine ⟨M₀, 2 * Real.sqrt C₂ * (Real.exp (100 / (2 / (k + 1))) + 1), fun N hN0 hN1 hN2 hN3 r hr T hT ↦ ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : BlockGrid, G = ⟨b, g₀, N, N / 10, r⟩ := ⟨_, rfl⟩
  obtain ⟨hGb, hGg, hGM, hGs, hGr⟩ : G.b = b ∧ G.g = g₀ ∧ G.M = N ∧ G.s₁ = N / 10 ∧ G.r = r := by
    rw [hG]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hGH : G.H = b + g₀ + 3 := by rw [BlockGrid.H, hGb, hGg]
  clear hG
  refine exists_level_bound (Ok := fun n A ↦ ∀ p, rareEvent { M with nu := (ν n).1, nu_pos := (ν n).2 } γ v
      (2 / (k + 1)) G T (latticePt (G.top T - 2) p) ⊆ A p)
    (mass := fun n A ω ↦ markedMass { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z γ v (2 / (k + 1)) β η J s₀
      G d₁ T A ω) ?_ ?_
  · filter_upwards [Hv γ hγ hle3 M hM ν hν0 G T] with n hn
    have h := Ht (ν n) s₀ hs₀.le G hGb hGg (by rwa [hGM]) (by rwa [hGM]) (by lia) (by lia)
      (by rw [hGr, hGM, hGH]; exact hr.le) T hT hn.1 hn.2
    rw [hGr, hGM] at h
    exact h
  · filter_upwards [hν] with ω hω A hA
    have h := hω S hS Z G hGb hGg (by lia) (by lia) (by lia) d₁ T k hT (by rwa [hGM, hGs]) A hA
    rw [hGH, hGb, hGg, hGM, hGr] at h
    exact h

/-- **The quenched estimate** (e.dif0.quenched). -/
theorem exists_ae_rarelyMissed (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (s₀ J H B : ℕ) (K a γ₀ : ℝ), B < H ∧ 1 ≤ K ∧ 0 < a ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
        IsWeakSeqCompact Z ∧ ∀ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ≠ 0 →
          RarelyMissed (traceMeasure (μ ω) (hμ ω)) (commonSet Z s₀ J K a) H B := by
  obtain ⟨s₀, J, b, g, d₁, K, a, γ₀, hK, ha, hγ₀, H⟩ := exists_level_moments d hd cstar hcstar
  refine ⟨s₀, J, b + g + 3, b + g + 2, K, a, γ₀, by lia, hK, ha, hγ₀, fun γ hγ hle M hM hrot μ hμE hμ S hS half ↦ ?_⟩
  obtain ⟨Z, hZr, hZc, H⟩ := H γ hγ hle M hM hrot μ hμE hμ S hS half
  refine ⟨Z, hZr, hZc, ?_⟩
  choose M₀ C H using H
  have main := ae_quenched_of_moments (P := M.P.toMeasure) (m := fun ω ↦ traceMeasure (μ ω) (hμ ω) (cube 0 (-2)))
    (X := fun k N r T ω ↦ traceMeasure (μ ω) (hμ ω) (cube 0 (-2) ∩ {x | (k + 1 : ℝ)⁻¹ < failedFraction
      (fun m z ↦ cellLaw (traceMeasure (μ ω) (hμ ω)) m z ∉ commonSet Z s₀ J K a)
        (b + g + 3) (b + g + 2) N r T x})) (R := fun N ↦ N * (b + g + 3))
    (G := fun r N ↦ topEvent γ 1 d₁ (d₁ + 4) r N)
    (.of_forall fun ω ↦ (eventually_forall_mem_topEvent γ one_pos d₁ (by lia) ω).mono fun N h r _ ↦ h r)
    (fun k ↦ frequently_admissible (M₀ k) k s₀ (d₁ + 4) (by lia)) fun k N ⟨hN0, hN1, hN2, hN3⟩ r hr ↦ ?_
  · filter_upwards [main] with ω h h0 k
    obtain ⟨N, T₀, hN, h⟩ := h h0 k
    refine ⟨N, T₀, hN, fun r hr T hT ↦ ?_⟩
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (h r hr T hT)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
  · choose Y hY using fun T : ℕ ↦ H k N hN0 hN1 hN2 hN3 r hr (T + 1) (by lia)
    refine ⟨fun T ↦ Y (T - 1), ENNReal.ofReal (C k), fun T ↦ (hY _).1, ENNReal.ofReal_ne_top, fun T hT ↦ ?_, ?_⟩
    · have h1 := (hY (T - 1)).2.1
      rwa [Nat.sub_add_cancel (by lia)] at h1
    · filter_upwards [ae_all_iff.2 fun T ↦ (hY T).2.2] with ω h hE T hT
      have h1 := h (T - 1) hE
      rwa [Nat.sub_add_cancel (by lia)] at h1

end ScalarMultifractal.One.Diff.Limit
