module

public import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Measurability of the factors in the replacement estimate

The annular error and the window factor depend only on the high shells and on
the low shells restricted to the appropriate region (03-moments.tex:105).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Moments

private theorem qiwinB6_coeff_entry {d : ℕ} (M : ABKModel d) (l m : ℤ)
    {E : Set (Vec d)} {x : Vec d} (hx : x ∈ E) (i j : Fin d) :
    Measurable[sigmaGT M l ⊔ sigmaLE M l E] fun ω ↦ coeffField M.nu m ω x i j := by
  refine measurable_coeffField_entry_of (mΩ := sigmaGT M l ⊔ sigmaLE M l E) M.nu m x
    ((le_sup_left : sigmaGT M l ≤ _) _ ((le_sup_right : _ ≤ sigmaGT M l) _
      (rootMeasurableSet_good M))) (fun k _ a b ↦ ?_) i j
  rcases le_or_gt k l with hk | hk
  · exact (measurable_shell_sigmaLE M hk hx a b).mono le_sup_right le_rfl
  · have hs : shellsSigma d (Set.Ioi l) ≤ sigmaGT M l := le_sup_left
    exact ((ShellField.measurable_eval_entry x a b).comp
      (Measurable.of_comap_le ((comap_le_shellsSigma (Set.mem_Ioi.2 hk)).trans hs))).mono le_sup_left le_rfl

/-- An error whose cube closures are contained in the observation region is measurable there. -/
theorem qiwinB6_local_error {d : ℕ} [NeZero d] (M : ABKModel d) (l i m : ℤ)
    {N : ℕ} (x : Fin (N + 1) → Vec d) {E : Set (Vec d)}
    (hx : ∀ j, closure (cube (x j) i) ⊆ E) :
    Measurable[sigmaGT M l ⊔ sigmaLE M l E] (qiresampleZ M i m x) := by
  have hx' j : closure (rotCube 1 (x j) i) ⊆ E := by rw [compare_rotCube_one]; exact hx j
  exact qiwinB5_measurable_error M i m x _ (fun j _ hy a b ↦ qiwinB6_coeff_entry M l m (hx' j hy) a b)
    (fun _ hy a b ↦ qiwinB6_coeff_entry M l i (hx' 0 hy) a b)

/-- The factor on the second window is measurable on the first window's conditioning algebra
whenever the closure of the second window lies in that algebra's observation region. The error
and the maximal observable may have different orders. -/
theorem qiwin_local_window_factor_of_orders {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ)
    {n l m : ℤ} {t p : ℝ} (hp : 0 ≤ p) (w : Window d) (hw : w.rot = 1) (hn : n + 2 ≤ w.scale)
    {E : Set (Vec d)} (hE : closure w.carrier ⊆ E) :
    Measurable[sigmaGT M l ⊔ sigmaLE M l E] (fun ω ↦
      ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ t *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω) := by
  have hcube : w.carrier = cube w.centre w.scale := by
    rw [Window.carrier, hw]
    exact compare_rotCube_one _ _
  have hz := qiwinB6_local_error M l w.scale m (fun _ : Fin 1 ↦ w.centre)
    (fun _ ↦ hcube ▸ hE)
  exact (hz.ennreal_ofReal.pow_const t).mul (Finset.measurable_sum _ fun j _ ↦
    measurable_flatObservable M.nu_pos _ Cδ (Pi.single j 1) hn hp
      (fun i _ _ hy a b ↦ qiwinB6_coeff_entry M l i (hE hy) a b))

/-- The factor on the second window is measurable on the first window's conditioning algebra
whenever the closure of the second window lies in that algebra's observation region. -/
theorem qiwinB6_local_window_factor {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ)
    {n l m : ℤ} {p : ℝ} (hp : 0 ≤ p) (w : Window d) (hw : w.rot = 1) (hn : n + 2 ≤ w.scale)
    {E : Set (Vec d)} (hE : closure w.carrier ⊆ E) :
    Measurable[sigmaGT M l ⊔ sigmaLE M l E] (fun ω ↦
      ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ p *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m w ω) :=
  qiwin_local_window_factor_of_orders M Cδ hp w hw hn hE

end QuenchedIntermittency.Moments
