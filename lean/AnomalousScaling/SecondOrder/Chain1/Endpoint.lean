module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.SecondOrder.Chain1.Defect
public import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.SecondOrder.Chain1.Transport
import AnomalousScaling.SecondOrder.Chain1.Window
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# The (p)-moment over all cells

The first inequality of AZ `sections/11-second-order.tex:207`: average the estimates over
all grandchild windows. The higher-shell weight is constant on each of them.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

private theorem so_chain_marked_root {d : ℕ} {n : ℤ} {h r b Nstar : ℕ}
    {V : Window d} {k : ℤ} (hV : V.scale = residueScale n h r b)
    (hk : V.scale ≤ k) (hN : k ≤ V.scale + Nstar * h) :
    ∃ T : Finset ℤ, IsAdapted n h r b T ∧ IsRoot h Nstar V k T := by
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := Nstar) hV
  exact ⟨T, hT, hk, hN, hroot.2.2⟩

/-- **Averaging over windows**: a common bound for the moments of the means of `D^p` over the
windows of scale `k₀`, weighted by a factor that is constant on each window, gives the same bound
for the mean over all cells. -/
theorem so_lintegral_windows_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {n k₀ k m : ℤ} (ht : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ m) {p : ℝ} (hp : 0 ≤ p)
    {X : cellIndex d n (m - 2) → Ω → ℝ} {D : (Fin d → ℤ) → Ω → ℝ} (hX₀ : ∀ y ω, 0 ≤ X y ω)
    (hD₀ : ∀ y ω, 0 ≤ D y ω) (hX : ∀ y, AEMeasurable (X y) μ) (hD : ∀ y, AEMeasurable (D y) μ)
    (hXc : ∀ y z : cellIndex d n (m - 2), soCentre n k₀ y.1 = soCentre n k₀ z.1 → X y = X z)
    {B : ℝ≥0∞} (hB : ∀ (i : pairIndex d n k₀ k m) (z : cellIndex d n (m - 2)),
      soCentre n k₀ z.1 = i.1.2 → (∫⁻ ω, ENNReal.ofReal (X z ω) ^ p * ENNReal.ofReal
        (cellAvg _ fun y : pairCells d n k₀ i.1 ↦ D y.1 ω ^ p) ∂μ) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y : cellIndex d n (m - 2) ↦
      X y ω ^ p * D y.1 ω ^ p) ∂μ) ≤ B := by
  simp_rw [← Proof.pairCellAvg_reindex ht]
  refine so_lintegral_pair_le (fun ω i y ↦ X (Proof.pairCellEquiv ht ⟨i, y⟩) ω ^ p *
    D (Proof.pairCellEquiv ht ⟨i, y⟩).1 ω ^ p)
    (fun i y ↦ ((hX _).pow_const p).mul ((hD _).pow_const p))
    (fun ω i y ↦ mul_nonneg (Real.rpow_nonneg (hX₀ _ ω) _) (Real.rpow_nonneg (hD₀ _ ω) _))
    fun i ↦ ?_
  let y₀ : pairCells d n k₀ i.1 := ⟨i.1.2, by
    change i.1.2 - i.1.2 ∈ cellIndex d n (k₀ - 2)
    rw [sub_self]
    exact Proof.recurrence_zero_mem_cellIndex d n _⟩
  let z := Proof.pairCellEquiv ht ⟨i, y₀⟩
  have hc (y : pairCells d n k₀ i.1) : soCentre n k₀ (Proof.pairCellEquiv ht ⟨i, y⟩).1 = i.1.2 := by
    rw [Proof.pairCellEquiv_apply_val]
    exact (so_chain_grandchild_centres ht i y).1
  refine (lintegral_congr fun ω ↦ ?_).trans_le (hB i z (hc y₀))
  have hz (y : pairCells d n k₀ i.1) : X (Proof.pairCellEquiv ht ⟨i, y⟩) = X z :=
    hXc _ _ ((hc y).trans (hc y₀).symm)
  simp only [hz, Proof.pairCellEquiv_apply_val]
  rw [so_cellAvg_mul, ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ z ω) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hX₀ z ω) hp]

theorem so_defect_weighted_p_of_order (a : ℝ) (ha : 1 ≤ a) (hC : Interfaces.TwoLevelCFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ (D : ℕ) (C c₀ : ℝ), 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n e e' p κ r 2 b →
    ∀ (k₀ k l m : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l),
    l ≤ m → k₀ = residueScale n (blockLength κ M.gamma) r b →
    ∀ (X : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ),
      (∀ y ω, 0 ≤ X y ω) →
      (∀ y, Measurable[sigmaGT M k₀] (X y)) →
      (∀ y z : cellIndex d n (m - 2), soCentre n k₀ y.1 = soCentre n k₀ z.1 → X y = X z) →
    ∀ (A : ℝ≥0∞),
      (∀ y, eLpNorm (fun ω ↦ ENNReal.ofReal (X y ω))
        (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M) ≤ A) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : cellIndex d n (m - 2) ↦
        X y ω ^ p * vecNorm (so_chain_defect M hs.order e' y.1 ω) ^ p)) ∂completedLaw M) ≤
          (ENNReal.ofReal (C * p * γ) * A) ^ p * structureFunction M n e e' p k₀ := by
  obtain ⟨D, C, c₀, hC₁, hc₀, H⟩ := so_grandchild_p_moment_of_order a ha hC d hd cstar κ hcstar hκ J₀ Nstar hNstar
  refine ⟨D, C, c₀, hC₁, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hmono k₀ k l m hs hlm hk₀ X hX₀ hXm hXc A hX
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg (by have := r.2; omega)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hp₀ : 0 ≤ p := (zero_le_one.trans ha).trans hr.2.2.1
  have hXcomp (y) : Measurable[completedSigma M] (X y) :=
    (hXm y).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioi k₀))) le_rfl
  refine so_lintegral_windows_le ⟨hs.order.1, hs.order.2.1, hs.order.2.2.trans hlm⟩ hp₀
    (D := fun y ω ↦ vecNorm (so_chain_defect M hs.order e' y ω)) hX₀ (fun _ _ ↦ vecNorm_nonneg _)
    (fun y ↦ (hXcomp y).aemeasurable) (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp
      (so_measurable_completed M (so_chain_defect_aemeasurable M hM hrot hs.order y e'))).aemeasurable)
    hXc fun i z _ ↦ ?_
  rw [so_lintegral_defect_translate M hM hrot hs.order i e' p _ (hXcomp z).ennreal_ofReal]
  let x := latticePt n (soCentre n l i.1.2)
  let j := so_chain_pair n k₀ k l hs.order i.1.2
  have hdvd (u : Fin d) : (3 : ℤ) ^ (k₀ - 2 - n).toNat ∣ j.1.2 u := by
    have hd' := (pow_dvd_pow (3 : ℤ) (show (k₀ - 2 - n).toNat ≤ (k - 2 - n).toNat by have := hs.order; omega))
      |>.trans (j.2.1.1 u)
    have hd'' := dvd_add (j.2.2.1 u) hd'
    rwa [Pi.sub_apply, sub_add_cancel] at hd''
  let V := rootWindow n k₀ j.1.2 hs.order.1 hdvd
  have hV : V.scale = residueScale n h r b := by change k₀ = _; rwa [hh]
  have hN : k ≤ k₀ + Nstar * (h : ℤ) := by
    have hN' := hs.2.2.2.2.2.2.2.2
    simp only [Nat.cast_zero, sub_zero] at hN'
    change l - k₀ ≤ Nstar * (h : ℤ) at hN'
    have := hs.order.2.2
    omega
  obtain ⟨T, hT, hroot⟩ := so_chain_marked_root hV hs.order.2.1 hN
  let X' ω := ENNReal.ofReal (X z (envPull 1 (-x) ω))
  have hXm' : Measurable[sigmaGT M k₀] X' :=
    (hXm z).ennreal_ofReal.comp (so_envPull_measurable_sigmaGT M hrot k₀ (-x))
  have hpX : eLpNorm X' (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M) ≤ A := by
    rw [show X' = (fun ω ↦ ENNReal.ofReal (X z ω)) ∘ envPull 1 (-x) from rfl,
      eLpNorm_comp_measurePreserving (hXcomp z).ennreal_ofReal.aestronglyMeasurable
        (so_measurePreserving_completed M hrot (-x))]
    exact hX z
  exact (H γ p hr M hM hrot n e e' he he' r b hmono k₀ k l hs hk₀ j V rfl rfl rfl T hT hroot X' hXm').trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hpX) hp₀) le_rfl)

theorem so_defect_weighted_p_of_if (hC : AnomalousScaling.Interfaces.TwoLevelCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ (D : ℕ) (C c₀ : ℝ), 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n e e' p κ r 2 b →
    ∀ (k₀ k l m : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l),
    l ≤ m → k₀ = residueScale n (blockLength κ M.gamma) r b →
    ∀ (X : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ),
      (∀ y ω, 0 ≤ X y ω) →
      (∀ y, Measurable[sigmaGT M k₀] (X y)) →
      (∀ y z : cellIndex d n (m - 2), soCentre n k₀ y.1 = soCentre n k₀ z.1 → X y = X z) →
    ∀ (A : ℝ≥0∞),
      (∀ y, eLpNorm (fun ω ↦ ENNReal.ofReal (X y ω))
        (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M) ≤ A) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : cellIndex d n (m - 2) ↦
        X y ω ^ p * vecNorm (so_chain_defect M hs.order e' y.1 ω) ^ p)) ∂completedLaw M) ≤
          (ENNReal.ofReal (C * p * γ) * A) ^ p * structureFunction M n e e' p k₀ := by
  exact so_defect_weighted_p_of_order 2 (by norm_num) hC d hd cstar κ hcstar hκ J₀ Nstar hNstar


end AnomalousScaling.SecondOrder
