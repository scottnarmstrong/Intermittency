module

public import SpontaneousStochasticity.Pairing.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The Hölder seminorm on the closure of a window -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Filter
open scoped ENNReal Topology

/-- Continuity up to the boundary preserves a Hölder seminorm when the
observation window is closed. -/
theorem reinsertion_holder_closure_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {U : Set (Vec d)} {f : Vec d → E} (hf : ContinuousOn f (closure U)) (α : ℝ) :
    Pairing.pairingHolderSeminormOn (closure U) α f = Pairing.pairingHolderSeminormOn U α f := by
  unfold Pairing.pairingHolderSeminormOn
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hn => ?_
    obtain ⟨p, hp, hp₀⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨q, hq, hq₀⟩ := mem_closure_iff_seq_limit.mp hy
    have hp' : Tendsto p atTop (𝓝[closure U] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hp₀, Filter.Eventually.of_forall fun n => subset_closure (hp n)⟩
    have hq' : Tendsto q atTop (𝓝[closure U] y) :=
      tendsto_nhdsWithin_iff.2 ⟨hq₀, Filter.Eventually.of_forall fun n => subset_closure (hq n)⟩
    have hfp := (hf x hx).tendsto.comp hp'
    have hfq := (hf y hy).tendsto.comp hq'
    have hl : Tendsto (fun n => euclideanDist (p n) (q n)) atTop (𝓝 (euclideanDist x y)) := by
      simp only [euclideanDist_eq_norm_sub_ofVec]
      exact (((HilbertVec.ofVecL d).continuous.tendsto x |>.comp hp₀).sub
        ((HilbertVec.ofVecL d).continuous.tendsto y |>.comp hq₀)).norm
    have hpos : 0 < euclideanDist x y :=
      (euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp hn))
    have hden := (Real.continuousAt_rpow_const _ α (Or.inl hpos.ne')).tendsto.comp hl
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      ((hfp.sub hfq).norm.div hden (Real.rpow_pos_of_pos hpos α).ne')
    refine le_of_tendsto hlim ?_
    filter_upwards [hl.eventually (lt_mem_nhds hpos)] with n hh
    have hn' : p n ≠ q n := fun he => hh.ne' (euclideanDist_eq_zero_iff.mpr he)
    exact le_iSup_of_le (p n) (le_iSup_of_le (hp n) (le_iSup_of_le (q n)
      (le_iSup_of_le (hq n) (le_iSup_of_le hn' le_rfl))))
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hn => ?_
    exact le_iSup_of_le x (le_iSup_of_le (subset_closure hx) (le_iSup_of_le y
      (le_iSup_of_le (subset_closure hy) (le_iSup_of_le hn le_rfl))))

/-- Hölder seminorms may be compared by restricting the observation
window. -/
theorem reinsertion_holder_mono {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {U V : Set (Vec d)} (hUV : U ⊆ V) (α : ℝ) (f : Vec d → E) :
    Pairing.pairingHolderSeminormOn U α f ≤ Pairing.pairingHolderSeminormOn V α f := by
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hn => ?_
  exact le_iSup_of_le x (le_iSup_of_le (hUV hx) (le_iSup_of_le y
    (le_iSup_of_le (hUV hy) (le_iSup_of_le hn le_rfl))))

/-- The Hölder seminorm reads only the values on the observation window. -/
theorem reinsertion_holder_congr {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {U : Set (Vec d)} {f g : Vec d → E} (h : Set.EqOn f g U) (α : ℝ) :
    Pairing.pairingHolderSeminormOn U α f = Pairing.pairingHolderSeminormOn U α g := by
  unfold Pairing.pairingHolderSeminormOn
  exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy =>
    iSup_congr fun _ => by rw [h hx, h hy]

end SpontaneousStochasticity.Reinsert
