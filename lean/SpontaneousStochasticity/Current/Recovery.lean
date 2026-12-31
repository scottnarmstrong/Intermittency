module

public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.RangeDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Strong recovery for the two-load conjugates -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Filter Homogenization Interfaces Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform Resolvent
open scoped ENNReal Ring Topology

/-- On the range of a positive operator the quadratic conjugate equals the
quadratic pairing with the load, including when the operator has a kernel. -/
theorem current_conjugate_apply_range {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H →L[ℝ] H} (hB : B.IsPositive) (F : H) :
    twoLoadConjugate B (B F) = ((inner ℝ F (B F) : ℝ) : EReal) := by
  unfold twoLoadConjugate
  apply le_antisymm
  · apply iSup_le
    intro G
    apply EReal.coe_le_coe_iff.mpr
    have h := hB.inner_nonneg_right (G - F)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← hB.isSymmetric.apply_clm F G, real_inner_comm G (B F)] at h
    linarith only [h]
  · have htest := le_iSup (fun G : H =>
      ((2 * inner ℝ G (B F) - inner ℝ G (B G) : ℝ) : EReal)) F
    rwa [two_mul, add_sub_cancel_right] at htest

private theorem current_metric_diagonal {A I : Type*} [PseudoMetricSpace A] [Nonempty I]
    (x : ℕ → I → A) (y : I → A) (p : A)
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i)))
    (hy : p ∈ closure (Set.range y)) :
    ∃ choice : ℕ → I, Tendsto (fun n => x n (choice n)) atTop (𝓝 p) := by
  let error : ℕ → I → ℝ := fun n i => dist (x n i) p
  let tol : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have htol n : 0 < tol n := inv_pos.mpr (by positivity)
  have htend : Tendsto tol atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  choose choice hchoice using fun n => exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ i, error n i) (htol n))
  refine ⟨choice, Metric.tendsto_nhds.mpr fun eps heps => ?_⟩
  have hhalf : 0 < eps / 2 := by positivity
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hy (eps / 2) hhalf
  filter_upwards [Metric.tendsto_nhds.mp (hx i) (eps / 4) (by positivity),
    htend.eventually (gt_mem_nhds (show 0 < eps / 4 by positivity))] with n hn hsmall
  have hinf : (⨅ j, error n j) ≤ error n i :=
    ciInf_le ⟨0, fun _ ⟨_, hj⟩ => hj ▸ dist_nonneg⟩ i
  have htriangle := dist_triangle (x n i) (y i) p
  rw [dist_comm p (y i)] at hi
  change dist (x n (choice n)) p < eps
  have hbound := (hchoice n).trans_le (add_le_add_left hinf (tol n))
  change dist (x n (choice n)) p < dist (x n i) p + tol n at hbound
  linarith only [hbound, htriangle, hn, hi, hsmall]

universe u

/-- Strong convergence of positive operators gives a recovery sequence for
every finite value of their limiting conjugate.
Conditional on `e.legendre`. -/
theorem currents_conjugate_recovery_cond (h_legendre : legendreStmt.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Bseq : ℕ → H →L[ℝ] H} {B S : H →L[ℝ] H}
    (hBseq : ∀ n, (Bseq n).IsPositive) (hB : B.IsPositive) (hS : isPositiveSquareRoot B S)
    (hconv : ∀ F, Tendsto (fun n => Bseq n F) atTop (𝓝 (B F))) {X : H}
    (hX : twoLoadConjugate B X < ⊤) :
    ∃ F : ℕ → H, Tendsto (fun n => Bseq n (F n)) atTop (𝓝 X) ∧
      Tendsto (fun n => twoLoadConjugate (Bseq n) (Bseq n (F n))) atTop
        (𝓝 (twoLoadConjugate B X)) := by
  let q := twoLoadConjugate B X
  obtain ⟨Y, _, _, hq⟩ := current_exists_minimal_lift_cond h_legendre hB hS hX
  change q = ((‖Y‖ ^ 2 : ℝ) : EReal) at hq
  have hreal : (q.toReal : EReal) = q := by rw [hq, EReal.toReal_coe]
  let x (n : ℕ) (F : H) : H × ℝ := (Bseq n F, inner ℝ F (Bseq n F))
  let y (F : H) : H × ℝ := (B F, inner ℝ F (B F))
  have hx (F : H) : Tendsto (fun n => x n F) atTop (𝓝 (y F)) :=
    (hconv F).prodMk_nhds (tendsto_const_nhds.inner (hconv F))
  obtain ⟨hrange, hpos, hval⟩ := currents_range_density_cond h_legendre hB hS hX
  let T (delta : ℝ) := B * (B + delta • 1)⁻¹ʳ
  have hfin : ContinuousAt EReal.toReal q := by
    refine EReal.continuousOn_toReal.continuousAt ?_
    apply IsOpen.mem_nhds (by simp : ({⊥, ⊤} : Set EReal).Finite).isClosed.isOpen_compl
    rw [hq]
    exact fun h => (Set.mem_insert_iff.mp h).elim (EReal.coe_ne_bot _)
      (fun htop => EReal.coe_ne_top _ (Set.mem_singleton_iff.mp htop))
  have hpair : Tendsto (fun delta => (T delta X, (twoLoadConjugate B (T delta X)).toReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (X, q.toReal)) :=
    hpos.prodMk_nhds (hfin.tendsto.comp hval)
  have hclosure : (X, q.toReal) ∈ closure (Set.range y) := by
    apply mem_closure_of_tendsto hpair
    filter_upwards [eventually_mem_nhdsWithin] with delta hd
    obtain ⟨F, hF⟩ := hrange delta hd
    change B F = T delta X at hF
    refine ⟨F, ?_⟩
    rw [← hF, current_conjugate_apply_range hB, EReal.toReal_coe]
  obtain ⟨F, hF⟩ := current_metric_diagonal x y (X, q.toReal) hx hclosure
  have hfst : Tendsto (fun n => Bseq n (F n)) atTop (𝓝 X) :=
    continuous_fst.continuousAt.tendsto.comp hF
  have hsnd : Tendsto (fun n => inner ℝ (F n) (Bseq n (F n))) atTop (𝓝 q.toReal) :=
    continuous_snd.continuousAt.tendsto.comp hF
  refine ⟨F, hfst, ?_⟩
  change Tendsto _ atTop (𝓝 q)
  rw [← hreal]
  simpa only [current_conjugate_apply_range (hBseq _), Function.comp_def] using
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hsnd)

/-- The two-load forms have strong recovery at arbitrary prescribed
viscosities. Conditional on `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_mosco_recovery_cond
    (h_legendre : legendreStmt.{0}) (h_loadsRate : loadsRateStmt) (h_twoLoads : twoLoadsStmt)
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      let K := LoadPair (triadicCube d M : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      let B := twoLoadOperator lam R S
      ∀ root : K →L[ℝ] K, isPositiveSquareRoot B root →
      ∀ (nu : ℕ → {r : ℝ // 0 < r}),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∀ X : K, twoLoadConjugate B X < ⊤ →
      ∃ Xseq : ℕ → K, Tendsto Xseq atTop (𝓝 X) ∧
        (∀ n, loadsForm hg sample (nu n) lam (Xseq n) < ⊤) ∧
        Tendsto (fun n => (loadsForm hg sample (nu n) lam (Xseq n) : EReal)) atTop
          (𝓝 (twoLoadConjugate B X)) := by
  intro sample H K Rpos R S hpos hR hS B root hroot nu hnu X hX
  have hnu' : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨hnu, ?_⟩)
    exact Eventually.of_forall fun n => (nu n).2
  obtain ⟨hB, hstrong, _⟩ := h_loadsRate d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS
  let Bseq n := twoLoadOperator lam (Rpos (nu n)) (Rpos (nu n)).adjoint
  have htwo n := (h_twoLoads d gamma hg sample M (nu n) lam hlam).2.2.2.2
    (Rpos (nu n)) (hpos (nu n))
  obtain ⟨F, hF, hval⟩ := currents_conjugate_recovery_cond h_legendre
    (fun n => (htwo n).2.1) hB hroot (fun G => (hstrong G).comp hnu') hX
  have hform n := (htwo n).2.2.2 (Bseq n (F n))
  refine ⟨fun n => Bseq n (F n), hF, fun n => ?_, ?_⟩
  · have hft : ((loadsForm hg sample (nu n) lam (Bseq n (F n)) : ℝ≥0∞) : EReal) < ⊤ := by
      rw [hform n, current_conjugate_apply_range (htwo n).2.1]
      exact EReal.coe_lt_top _
    exact lt_top_iff_ne_top.mpr (fun he => (ne_of_lt hft) (by rw [he]; rfl))
  · simpa only [hform] using hval

end SpontaneousStochasticity.Current
