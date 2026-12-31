module

public import SpontaneousStochasticity.Chain.Success
public import SpontaneousStochasticity.Chain.Cover
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Viscous.Data.Freezing
import Algsuperdiff.Section5.Support.VecGauge

/-! # Advance to the last cube and stay there until observation -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory
open Localexit
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The next (n) centers of the unit chain, with the current center omitted. -/
@[expose] noncomputable def chainAdvanceCenters (e : Vec d) (j : ℕ) : ℕ → List (Vec d)
  | 0 => []
  | n + 1 => chainCenter e (j + 1) :: chainAdvanceCenters e (j + 1) n

private theorem chainAdvanceCenters_length (e : Vec d) (j n : ℕ) :
    (chainAdvanceCenters e j n).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [chainAdvanceCenters, List.length_cons, ih]

private theorem chainAdvanceCenters_last (e : Vec d) (j n : ℕ) :
    (chainCenter e j :: chainAdvanceCenters e j n).getLast (by simp) =
      chainCenter e (j + n) := by
  induction n generalizing j with
  | zero => simp only [chainAdvanceCenters, List.getLast_singleton, Nat.add_zero]
  | succ n ih =>
    rw [chainAdvanceCenters, List.getLast_cons_cons, ih, Nat.add_right_comm j 1 n]
    rfl

private theorem chainCenter_succ_sub (e : Vec d) (j : ℕ) :
    chainCenter e (j + 1) - chainCenter e j = (1 / 8 : ℝ) • e := by
  rw [chainCenter, chainCenter, ← sub_smul]
  congr 1
  push_cast
  ring

private theorem chain_run_centers_good {L : Vec d → PathLaw d}
    (D delta₁ delta₂ p₀ : ℝ) (e : Vec d) (j n k : ℕ)
    (hgood : ∀ i ≤ j + n, IsGoodCube L D (chainCenter e i) e delta₁ delta₂ p₀) :
    List.IsChain (fun u v =>
      IsGoodCube L D u e delta₁ delta₂ p₀ ∧
        v - u ∈ ({0, (1 / 8 : ℝ) • e} : Set (Vec d)))
      (chainCenter e j :: (chainAdvanceCenters e j n ++ List.replicate k (chainCenter e (j + n)))) := by
  induction n generalizing j with
  | zero =>
    simp only [chainAdvanceCenters, List.nil_append, Nat.add_zero] at hgood ⊢
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [List.replicate_succ, List.isChain_cons_cons]
      exact ⟨⟨hgood j le_rfl, by rw [sub_self]; exact Set.mem_insert _ _⟩, ih⟩
  | succ n ih =>
    rw [chainAdvanceCenters, List.cons_append, List.isChain_cons_cons]
    refine ⟨⟨hgood j (Nat.le_add_right _ _), ?_⟩, ?_⟩
    · rw [chainCenter_succ_sub]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [show j + (n + 1) = j + 1 + n by omega]
      exact ih (j + 1) (fun i hi => hgood i (by omega))

/-- The event of all advances followed by all returns in the final cube. -/
@[expose] noncomputable def chainRunEvent (a b : ℝ≥0) (e : Vec d) (N N' : ℕ) :
    Set (ContinuousPath (Vec d)) :=
  chainSuccess a b (chainCenter e 0)
    (chainAdvanceCenters e 0 N ++ List.replicate N' (chainCenter e N))

theorem measurableSet_chainRunEvent (a b : ℝ≥0) (e : Vec d) (N N' : ℕ) :
    MeasurableSet (chainRunEvent a b e N N') :=
  measurableSet_chainSuccess a b _ _

private theorem chain_run_measure {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hMarkov : IsStrongMarkovPathFamily L K) (D delta₁ delta₂ p₀ : ℝ) (e : Vec d) (N N' : ℕ)
    (hgood : ∀ j ≤ N, IsGoodCube L D (chainCenter e j) e delta₁ delta₂ p₀) :
    ENNReal.ofReal p₀ ^ (N + N') ≤ (L 0).toMeasure
      (chainRunEvent (Real.toNNReal (delta₁ / D)) (Real.toNNReal (delta₂ / D)) e N N') := by
  have hc : chainCenter e 0 = 0 := by simp only [chainCenter, Nat.cast_zero, zero_div, zero_smul]
  have hx : (0 : Vec d) ∈ goodCubeBall (chainCenter e 0) := by
    change euclideanDist 0 (chainCenter e 0) ≤ 1 / 32
    rw [hc, euclideanDist_self]
    norm_num
  have h := chainSuccess_measure hMarkov D delta₁ delta₂ p₀ e (chainCenter e 0)
    _ (chain_run_centers_good D delta₁ delta₂ p₀ e 0 N N'
      (fun i hi => hgood i (by simpa only [Nat.zero_add] using hi))) 0 hx
  simpa only [Nat.zero_add, List.length_append, List.length_replicate,
    chainAdvanceCenters_length, chainRunEvent] using h

/-- The event that the projected displacement reaches the stated threshold. -/
@[expose] def chainDirectionalEvent (e : Vec d) (T : ℝ≥0) (b : ℝ) :
    Set (ContinuousPath (Vec d)) :=
  {w | b ≤ vecDot e (w T)}

theorem isClosed_chainDirectionalEvent (e : Vec d) (T : ℝ≥0) (b : ℝ) :
    IsClosed (chainDirectionalEvent e T b) := by
  apply isClosed_le continuous_const
  change Continuous (fun w : ContinuousPath (Vec d) => ∑ i : Fin d, e i * (w T) i)
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp (ContinuousPath.continuous_eval T))

private theorem chain_projection_in_final_cube (e : Vec d) (he : euclideanNorm e = 1)
    (N : ℕ) {x : Vec d} (hx : x ∈ openCube (chainCenter e N) 1) :
    (N : ℝ) / 8 - Real.sqrt d / 2 ≤ vecDot e x := by
  let y := chainCenter e N
  have hN : vecDot e y = (N : ℝ) / 8 := by
    rw [show y = ((N : ℝ) / 8) • e from rfl, vecDot_smul_right]
    have h := euclideanNorm_sq e
    rw [he, one_pow] at h
    change 1 = vecDot e e at h
    rw [← h, mul_one]
  rw [Classical.openCube_eq_supBall _ (by norm_num : (0 : ℝ) < 1),
    Metric.mem_ball, dist_eq_norm] at hx
  have hnorm := (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm (x - y)).trans
    (mul_le_mul_of_nonneg_left hx.le (Real.sqrt_nonneg _))
  have hdot := abs_vecDot_le_vecNorm_mul_vecNorm e (x - y)
  rw [Viscous.viscous_vecNorm_eq_euclideanNorm e, he, one_mul] at hdot
  have hadd : vecDot e x = vecDot e y + vecDot e (x - y) := by
    rw [← vecDot_add_right, add_sub_cancel]
  have hlow := (abs_le.mp (hdot.trans hnorm)).1
  rw [hadd, hN]
  linarith only [hlow]

/-- At time (T) the successful chain is in the last cube. With the source
floor and ceiling parameters this yields the directional displacement bound. -/
theorem chainStopping (L : Vec d → PathLaw d) {K : SubMarkovKernelSemigroup (Vec d)}
    (hMarkov : IsStrongMarkovPathFamily L K)
    (D delta₁ delta₂ p₀ : ℝ) (hD : 0 < D) (hδ₁ : 0 < delta₁) (hδ₂ : 0 < delta₂)
    (e : Vec d) (he : euclideanNorm e = 1) (T : ℝ≥0)
    (hT : 2 * delta₂ + 8 * Real.sqrt d * delta₂ ≤ D * T) :
    let N := ⌊D * (T : ℝ) / delta₂⌋₊
    let N' := ⌈D * (T : ℝ) / delta₁⌉₊
    let a := Real.toNNReal (delta₁ / D)
    let b := Real.toNNReal (delta₂ / D)
    (∀ j ≤ N, IsGoodCube L D (chainCenter e j) e delta₁ delta₂ p₀) →
    ENNReal.ofReal p₀ ^ (N + N') ≤ (L 0).toMeasure (chainRunEvent a b e N N') ∧
      chainRunEvent a b e N N' ⊆ chainDirectionalEvent e T (1 / (16 * delta₂) * D * T) := by
  intro N N' a b hgood
  refine ⟨chain_run_measure hMarkov D delta₁ delta₂ p₀ e N N' hgood, ?_⟩
  have hTa : (T : ℝ) ≤ (N' : ℝ) * (delta₁ / D) := by
    have hc : D * (T : ℝ) / delta₁ ≤ (N' : ℝ) := Nat.le_ceil _
    have h := (div_le_iff₀ hδ₁).mp hc
    rw [← mul_div_assoc, le_div_iff₀ hD, mul_comm (T : ℝ)]
    exact h
  have hTb : (N : ℝ) * (delta₂ / D) ≤ T := by
    have hf : (N : ℝ) ≤ D * (T : ℝ) / delta₂ := Nat.floor_le (by positivity)
    have h := (le_div_iff₀ hδ₂).mp hf
    rw [← mul_div_assoc, div_le_iff₀ hD, mul_comm (T : ℝ)]
    exact h
  have hNp : 0 < N := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_one, le_div_iff₀ hδ₂, one_mul]
    nlinarith only [hT, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hδ₂.le, hδ₂]
  have hNfloor : D * (T : ℝ) / delta₂ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  intro w hw
  obtain ⟨t, hta, htb, hrest⟩ := chainSuccess_append_duration a b (chainCenter e 0)
    (chainAdvanceCenters e 0 N) (List.replicate N' (chainCenter e N)) hw
  rw [chainAdvanceCenters_length] at hta htb
  rw [chainAdvanceCenters_last, Nat.zero_add] at hrest
  have ha : 0 < a := Real.toNNReal_pos.mpr (div_pos hδ₁ hD)
  have htpos : 0 < t := (mul_pos (by exact_mod_cast hNp) ha).trans_le hta
  have hbcoe : (b : ℝ) = delta₂ / D := Real.coe_toNNReal _ (div_pos hδ₂ hD).le
  have hacoe : (a : ℝ) = delta₁ / D := Real.coe_toNNReal _ (div_pos hδ₁ hD).le
  have htT : t ≤ T := by
    have htb' : ((t : ℝ≥0) : ℝ) ≤ (N : ℝ) * (b : ℝ) := by exact_mod_cast htb
    have hTb' : (N : ℝ) * (b : ℝ) ≤ (T : ℝ) := by rw [hbcoe]; exact hTb
    exact_mod_cast htb'.trans hTb'
  have hTr : T - t < (N' : ℝ≥0) * a := by
    have hTa' : T ≤ (N' : ℝ≥0) * a := by
      exact_mod_cast (show (T : ℝ) ≤ (N' : ℝ) * (a : ℝ) by
        simpa only [hacoe] using hTa)
    exact (tsub_lt_iff_left htT).2 (lt_of_le_of_lt hTa' (lt_add_of_pos_left _ htpos))
  have hcube := chainSuccess_replicate_stays a b (chainCenter e N) N' hrest (T - t) hTr
  rw [ContinuousPath.shift_apply, add_tsub_cancel_of_le htT] at hcube
  have hl := chain_projection_in_final_cube e he N hcube
  change 1 / (16 * delta₂) * D * (T : ℝ) ≤ vecDot e (w T)
  refine le_trans ?_ hl
  have hTb' : 2 + 8 * Real.sqrt d ≤ D * (T : ℝ) / delta₂ := by
    apply (le_div_iff₀ hδ₂).mpr
    linarith only [hT]
  rw [show 1 / (16 * delta₂) * D * (T : ℝ) = (D * (T : ℝ) / delta₂) / 16 by
    field_simp]
  linarith only [hNfloor, hTb']

end SpontaneousStochasticity.Chain
