module

public import AnomalousScaling.TwoLevel.Defs.Admissible
import AnomalousScaling.TwoLevel.C.Majorant

/-!
# Calculus of expansions at one root and one order

AZ Lemma `l.root.calculus`(a), as used in the proof of Theorem `t.two.level`(b), Step 4
(`sections/09-two-levels.tex:552-571`). `TwoRemHas D a R Y b` says that `Y` has an expansion at
the root `(V, c_V)` with degree at most `D`, rate at most `a` and `𝔫_R(Y) ≤ b`. Sums, products
(at half the order) and constant multiples keep this form, and the sixteenth-power condition of
admissibility follows from the degree and rate bounds.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ}
  {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ}

variable (M CX δcnt ε₀ h T V cV s₀ rs Ct p) in
/-- `Y` has an expansion at the root of degree at most `D`, rate at most `a`, whose norm at the
order `R` is at most `b`. -/
@[expose] def TwoRemHas (D a : ℕ) (R : ℝ≥0∞) (Y : (ℤ → ShellField d) → ℝ≥0∞) (b : ℝ) : Prop :=
  AEMeasurable Y M.P.toMeasure ∧
    ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D a) ∧
        E.norm CX (radiusProfile Ct p M.gamma rs) R ≤ ENNReal.ofReal b

variable {D D' D₁ D₂ a a' a₁ a₂ : ℕ} {R R' : ℝ≥0∞} {Y Z : (ℤ → ShellField d) → ℝ≥0∞}
  {b b' : ℝ}

theorem TwoRemHas.mono
    (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Y b) (hD : D ≤ D') (ha : a ≤ a')
    (hR : R' ≤ R) (hb : b ≤ b') : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D' a' R' Y b' := by
  obtain ⟨hm, ι, hι, E, hE, hn⟩ := H
  exact ⟨hm, ι, hι, E, fun α ↦ ⟨(hE α).1.trans hD, (hE α).2.1.trans ha, (hE α).2.2⟩,
    (E.norm_mono CX _ hR).trans (hn.trans (ENNReal.ofReal_le_ofReal hb))⟩

theorem TwoRemHas.outside (hY : Measurable[outsideSigma M V] Y)
    (hn : eLpNorm Y R (completedLaw M) ≤ ENNReal.ofReal b) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Y b := by
  have ha : AEMeasurable Y M.P.toMeasure :=
    NullMeasurable.aemeasurable (hY.mono (outsideSigma_le_completedSigma M V) le_rfl)
  refine ⟨ha, Unit, inferInstance, Expansion.ofOutside hY, fun _ ↦ ?_, ?_⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  · exact (Expansion.norm_ofOutside hY _ _ _).trans_le hn

theorem TwoRemHas.const (hR : R ≠ 0) (x : ℝ) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (fun _ ↦ ENNReal.ofReal x) x := by
  refine TwoRemHas.outside measurable_const ?_
  rw [eLpNorm_const _ hR (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
    mul_one, enorm_eq_self]

theorem TwoRemHas.add (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Y b)
    (K : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Z b') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (fun ω ↦ Y ω + Z ω) (b + b') := by
  obtain ⟨hm, ι, hι, E, hE, hn⟩ := H
  obtain ⟨hm', κ, hκ, F, hF, hn'⟩ := K
  refine ⟨hm.add hm', _, inferInstance, E.add F, E.admissible_add F hE hF, ?_⟩
  rw [E.norm_add F, ENNReal.ofReal_add hb hb']
  exact add_le_add hn hn'

theorem TwoRemHas.const_mul
    (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Y b) {x : ℝ} (hx : 0 ≤ x) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (fun ω ↦ ENNReal.ofReal x * Y ω) (x * b) := by
  obtain ⟨hm, ι, hι, E, hE, hn⟩ := H
  refine ⟨hm.const_mul _, ι, hι,
    E.mulOutside (Z := fun _ ↦ ENNReal.ofReal x) measurable_const, hE, ?_⟩
  refine (E.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) _ CX _ R).trans ?_
  rw [ENNReal.ofReal_mul hx]
  exact mul_le_mul' le_rfl hn

theorem TwoRemHas.mul (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D₁ a₁ (2 * R) Y b)
    (K : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D₂ a₂ (2 * R) Z b') (hR : 1 ≤ R)
    (hR' : R ≠ ⊤) (hb : 0 ≤ b) (hD : D₁ + D₂ ≤ D) (ha : a₁ + a₂ ≤ a) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (fun ω ↦ Y ω * Z ω) (b * b') := by
  obtain ⟨hm, ι, hι, E, hE, hn⟩ := H
  obtain ⟨hm', κ, hκ, F, hF, hn'⟩ := K
  refine ⟨hm.mul hm', _, inferInstance, E.mul F le_rfl le_rfl, fun α ↦ ?_, ?_⟩
  · exact E.admissible_mul F le_rfl le_rfl ((add_le_add (hE α.1).1 (hF α.2).1).trans hD)
      ((add_le_add (hE α.1).2.1 (hF α.2).2.1).trans ha) (hE α.1).2.2 (hF α.2).2.2
  · refine (E.norm_mul_le F le_rfl le_rfl (outsideSigma_le_completedSigma M V) CX _ hR hR').trans
      ?_
    rw [ENNReal.ofReal_mul hb]
    exact mul_le_mul' hn hn'

theorem TwoRemHas.sum {A : Type*} (I : Finset A) {W : A → (ℤ → ShellField d) → ℝ≥0∞}
    {c : A → ℝ} (hR : R ≠ 0)
    (H : ∀ i ∈ I, TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (W i) (c i))
    (hc : ∀ i ∈ I, 0 ≤ c i) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R (fun ω ↦ ∑ i ∈ I, W i ω) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := TwoRemHas.const (M := M) (CX := CX) (δcnt := δcnt) (ε₀ := ε₀) (h := h) (T := T)
      (V := V) (cV := cV) (s₀ := s₀) (rs := rs) (Ct := Ct) (p := p) (D := D) (a := a) hR 0
    simpa only [ENNReal.ofReal_zero] using h0
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ H j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)))
      (hc i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))

/-- An admissible variable has, at every order whose bound is finite, an expansion with a
sixteenth of the degree and of the rate. -/
theorem TwoRemHas.of_admissible {B : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    (hB : B R ≤ ENNReal.ofReal b) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (D / 16) (a / 16) R Y b := by
  obtain ⟨hm, ι, hι, E, -, hP, hn⟩ := H
  refine ⟨hm, ι, hι, E, fun i ↦ ?_, (hn R).trans hB⟩
  obtain ⟨j, hr, hl⟩ := two_c_index_of_power E 15 i
  have hj := hP j
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · have h1 := hj.1
    omega
  · have h1 := hj.2.1
    omega
  · -- the radii: every factor of `i` is a factor of the repeated index
    have key : ∀ n (x : Expansion.PowerIndex ι n × ι),
        ((E.power (n + 1)).index x).factors =
          ((E.power n).index x.1).factors ++ (E.index x.2).factors := fun _ _ ↦ rfl
    have rep : ∀ n, ∃ x : Expansion.PowerIndex ι (n + 1),
        k ∈ ((E.power (n + 1)).index x).factors := by
      intro n
      have j0 : Expansion.PowerIndex ι n := by
        induction n with
        | zero => exact i
        | succ n ih => exact (ih, i)
      refine ⟨(j0, i), ?_⟩
      rw [key n (j0, i)]
      exact List.mem_append_right _ hk
    obtain ⟨x, hx⟩ := rep 14
    exact (hP x).2.2 k hx

/-- The sixteenth power condition: an expansion of a sixteenth of the degree and rate certifies
admissibility, with its bound at every order below `R`. -/
theorem TwoRemHas.isAdmissible {q₀ : ℝ≥0∞ → Prop} [DecidablePred q₀]
    (H : TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p D a R Y b)
    (hD : 16 * D ≤ D') (ha : 16 * a ≤ a') (hq : ∀ q, q₀ q → q ≤ R) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D' a' Y
      (fun q ↦ if q₀ q then ENNReal.ofReal b else ⊤) := by
  obtain ⟨hm, ι, hι, E, hE, hn⟩ := H
  refine ⟨hm, ι, hι, E, fun α ↦ ?_, fun α ↦ ?_, fun q ↦ ?_⟩
  · exact ⟨(hE α).1.trans (by omega), (hE α).2.1.trans (by omega), (hE α).2.2⟩
  · have H := E.admissible_power hE 15 α
    exact ⟨H.1.trans (by omega), H.2.1.trans (by omega), H.2.2⟩
  · change _ ≤ (if q₀ q then _ else _)
    split_ifs with h
    · exact (E.norm_mono CX _ (hq q h)).trans hn
    · exact le_top

end AnomalousScaling.TwoLevel
