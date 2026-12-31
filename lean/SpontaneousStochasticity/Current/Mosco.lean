module

public import SpontaneousStochasticity.Interfaces.Twoform
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Weak lower bound for the two-load conjugates -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces Interfaces.Occupation Interfaces.Oplimit Interfaces.Twoform Resolvent
open scoped Topology

/-- A fixed load passes to the limit before taking the supremum
(`sections/10-currents.tex:284`). -/
theorem current_twoLoadConjugate_le_liminf {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Bseq : ℕ → H →L[ℝ] H} {B : H →L[ℝ] H} {Xseq : ℕ → H} {X : H}
    (hB : ∀ F, Tendsto (fun n => Bseq n F) atTop (𝓝 (B F)))
    (hX : ∀ F, Tendsto (fun n => inner ℝ F (Xseq n)) atTop (𝓝 (inner ℝ F X))) :
    twoLoadConjugate B X ≤ liminf (fun n => twoLoadConjugate (Bseq n) (Xseq n)) atTop := by
  unfold twoLoadConjugate
  refine iSup_le fun F => ?_
  have hPair : Tendsto (fun n => inner ℝ F (Bseq n F)) atTop (𝓝 (inner ℝ F (B F))) :=
    tendsto_const_nhds.inner (hB F)
  have hReal := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hX F)).sub hPair
  have hTest :
      Tendsto (fun n => ((2 * inner ℝ F (Xseq n) - inner ℝ F (Bseq n F) : ℝ) : EReal))
        atTop (𝓝 ((2 * inner ℝ F X - inner ℝ F (B F) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hReal
  rw [← hTest.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun G : H =>
    ((2 * inner ℝ G (Xseq n) - inner ℝ G (Bseq n G) : ℝ) : EReal)) F)

/-- The weak Mosco lower bound at positive viscosities tending to zero.
Conditional on `e.loads.rate` and `l.two.loads`. -/
theorem currents_mosco_liminf_cond
    (h_loadsRate : loadsRateStmt) (h_twoLoads : twoLoadsStmt)
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ (nu : ℕ → {r : ℝ // 0 < r}),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∀ (Xseq : ℕ → LoadPair (triadicCube d M : Set (Vec d)))
        (X : LoadPair (triadicCube d M : Set (Vec d))),
      (∀ F, Tendsto (fun n => inner ℝ F (Xseq n)) atTop (𝓝 (inner ℝ F X))) →
      twoLoadConjugate (twoLoadOperator lam R S) X ≤
        liminf (fun n => (loadsForm hg sample (nu n) lam (Xseq n) : EReal)) atTop := by
  intro sample H Rpos R S hpos hR hS nu hnu Xseq X hX
  have hnu' : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨hnu, ?_⟩)
    exact Eventually.of_forall fun n => (nu n).2
  obtain ⟨_, hstrong, _⟩ := h_loadsRate d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS
  have hform n := ((h_twoLoads d gamma hg sample M (nu n) lam hlam).2.2.2.2
    (Rpos (nu n)) (hpos (nu n))).2.2.2 (Xseq n)
  simp_rw [hform]
  exact current_twoLoadConjugate_le_liminf (fun F => (hstrong F).comp hnu') hX

end SpontaneousStochasticity.Current
