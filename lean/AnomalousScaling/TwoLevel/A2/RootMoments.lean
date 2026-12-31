module

public import AnomalousScaling.TwoLevel.A2.RootAssembly
import AnomalousScaling.TwoLevel.A2.Majorants
import AnomalousScaling.TwoLevel.C.Majorant

/-!
# Admissibility of the child size and drift

The degree and moment arithmetic of AZ 09:456–470 is carried out at
the largest requested order. Norm monotonicity covers the lower orders.
-/

public section

open MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

private theorem twoLevel_indices_of_admissible_power {Ω Atom ι : Type*} {m out : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m}
    {X : Ω → ℝ≥0∞} {ce : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ out ce error X) {D : ℕ}
    (hE : ∀ i, (E.index i).Admissible D 0)
    (hP : ∀ i, ((E.power 15).index i).Admissible D 0) :
    ∀ i, (E.index i).Admissible (D / 16) 0 := by
  intro i
  obtain ⟨j, _, hdeg⟩ := two_c_index_of_power E 15 i
  have hd := (hP j).1
  rw [hdeg] at hd
  exact ⟨by omega, (hE i).2⟩

/-- At a given root the rate-zero window bounds and the transferred count
bound give admissibility for both variables. -/
theorem twoLevel_admissible_size_drift_at_root (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p : ℝ} {D Dw j : ℕ} (hD : 16 * (j + Dw / 16) ≤ D) (hχ : 96 ≤ Dw)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    {F G P X Yn Yθ Yχ Ych Y₁ DD : (ℤ → ShellField d) → ℝ≥0∞} {c : ℝ≥0∞}
    (hF : Measurable[outsideSigma M V] F) (hG : Measurable[outsideSigma M V] G)
    (hP : Measurable[outsideSigma M V] P)
    {ι : Type} [Countable ι]
    (EX : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι X)
    (hEX : ∀ i, (EX.index i).Admissible j 1)
    {Bn Bθ Bχ Bch : ℝ≥0∞ → ℝ≥0∞}
    (hYn : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p Dw 0 Yn Bn)
    (hYθ : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p Dw 0 Yθ Bθ)
    (hYχ : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p 96 0 Yχ Bχ)
    (hYch : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p Dw 0 Ych Bch)
    (hYm : AEMeasurable Y₁ M.P.toMeasure) (hDm : AEMeasurable DD M.P.toMeasure)
    (hDD : ∀ ω, DD ω ≤ F ω * (X ω * (1 + Yn ω)))
    (hY₁ : ∀ ω, Y₁ ω ≤ Yθ ω + G ω + Ych ω + P ω * Yχ ω + c * DD ω)
    {bF bG bP bX bn bθ bχ bch : ℝ≥0∞}
    (nF : eLpNorm F (2 * q) (completedLaw M) ≤ bF)
    (nG : eLpNorm G q (completedLaw M) ≤ bG)
    (nP : eLpNorm P (2 * q) (completedLaw M) ≤ bP)
    (nX : EX.norm CX (radiusProfile Ct p M.gamma rs) (2 * (2 * q)) ≤ bX)
    (nn : Bn (2 * (2 * q)) ≤ bn) (nθ : Bθ q ≤ bθ)
    (nχ : Bχ (2 * q) ≤ bχ) (nch : Bch q ≤ bch)
    {B₁ BD : ℝ≥0∞ → ℝ≥0∞}
    (hBoundD : ∀ r ≤ q, bF * (bX * (1 + bn)) ≤ BD r)
    (hBound₁ : ∀ r ≤ q, bθ + bG + bch + bP * bχ + c * (bF * (bX * (1 + bn))) ≤ B₁ r)
    (hTopD : ∀ r, q < r → BD r = ⊤) (hTop₁ : ∀ r, q < r → B₁ r = ⊤) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 16 Y₁ B₁ ∧
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 16 DD BD := by
  obtain ⟨_, ιn, hnι, En, ihn, ihn', nEn⟩ := hYn
  obtain ⟨_, ιθ, hθι, Eθ, ihθ, ihθ', nEθ⟩ := hYθ
  obtain ⟨_, ιχ, hχι, Eχ, ihχ, ihχ', nEχ⟩ := hYχ
  obtain ⟨_, ιch, hchι, Ech, ihch, ihch', nEch⟩ := hYch
  let : Countable ιn := hnι
  let : Countable ιθ := hθι
  let : Countable ιχ := hχι
  let : Countable ιch := hchι
  let k := j + Dw / 16
  have hk : Dw / 16 ≤ k := Nat.le_add_left _ _
  have hout := outsideSigma_le_completedSigma M V
  have hEn := twoLevel_indices_of_admissible_power En ihn ihn'
  obtain ⟨ED, hED, nED⟩ := Expansion.exists_twoLevel_drift_product hout hF EX En hEX hEn
    (Filter.Eventually.of_forall hDD)
  have hND := (nED CX _ q hq hqt).trans
    (mul_le_mul' nF (mul_le_mul' nX (add_le_add_right ((nEn _).trans nn) _)))
  have hθ (i : ιθ) : (Eθ.index i).Admissible k 1 :=
    ⟨(twoLevel_indices_of_admissible_power Eθ ihθ ihθ' i).1.trans hk, (ihθ i).2.1.trans zero_le_one, (ihθ i).2.2⟩
  have hχ' (i : ιχ) : (Eχ.index i).Admissible k 1 :=
    ⟨(twoLevel_indices_of_admissible_power Eχ ihχ ihχ' i).1.trans
      ((Nat.div_le_div_right hχ).trans hk), (ihχ i).2.1.trans zero_le_one, (ihχ i).2.2⟩
  have hch (i : ιch) : (Ech.index i).Admissible k 1 :=
    ⟨(twoLevel_indices_of_admissible_power Ech ihch ihch' i).1.trans hk, (ihch i).2.1.trans zero_le_one, (ihch i).2.2⟩
  obtain ⟨EY, hEY, nEY⟩ := Expansion.exists_twoLevel_size_sum hout hG hP Eθ Ech Eχ ED
    hθ hch hχ' hED (Filter.Eventually.of_forall hY₁)
  have hNY := (nEY CX _ q hq hqt).trans
    (add_le_add (add_le_add (add_le_add (add_le_add ((nEθ _).trans nθ) nG) ((nEch _).trans nch))
      (mul_le_mul' nP ((nEχ _).trans nχ))) (mul_le_mul_right hND _))
  refine ⟨twoLevel_admissible_of_domination M hD le_rfl hYm EY hEY
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) ?_,
    twoLevel_admissible_of_domination M hD le_rfl hDm ED hED
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) ?_⟩
  · intro r
    obtain hr | hr := le_or_gt r q
    · exact (EY.norm_mono _ _ hr).trans (hNY.trans (hBound₁ r hr))
    · rw [hTop₁ r hr]
      exact le_top
  · intro r
    obtain hr | hr := le_or_gt r q
    · exact (ED.norm_mono _ _ hr).trans (hND.trans (hBoundD r hr))
    · rw [hTopD r hr]
      exact le_top

end AnomalousScaling.TwoLevel
