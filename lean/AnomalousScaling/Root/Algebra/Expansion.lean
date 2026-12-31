module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Root expansions

The algebraic part of AZ Definition 7.1 (Section 07, lines 80–94).
The carrier of atom labels supplies the flavor and regularity index. A natural
number labels the dyadic radius, with zero labeling the base radius.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra

noncomputable section

/-- An uncapped index. Admissibility is a separate restriction. -/
structure PureIndex (Atom : Type*) where
  rate : ℕ
  factors : List (Atom × ℕ)

/-- Concatenate factors and add their rates. -/
@[expose] def PureIndex.append {Atom : Type*} (i j : PureIndex Atom) : PureIndex Atom :=
  ⟨i.rate + j.rate, i.factors ++ j.factors⟩

/-- The count exponential at rate one. Natural powers give the count factor at
every rate and implement the paper's rate-zero convention even at infinity. -/
@[expose] def countExponential (CX : ℝ) (count : ℝ≥0∞) : ℝ≥0∞ :=
  if count = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * count.toReal))

/-- The pure factor in AZ (07:82), given the rate-one count exponential and the
canonical errors indexed by their labels and dyadic radius. -/
@[expose] def PureIndex.eval {Atom Ω : Type*} (i : PureIndex Atom)
    (countExp : Ω → ℝ≥0∞) (error : Atom × ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  countExp ω ^ i.rate * (i.factors.map (fun j => error j ω)).prod

theorem PureIndex.eval_append {Atom Ω : Type*} (i j : PureIndex Atom)
    (countExp : Ω → ℝ≥0∞) (error : Atom × ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    (i.append j).eval countExp error ω = i.eval countExp error ω * j.eval countExp error ω := by
  simp only [PureIndex.eval, PureIndex.append, pow_add, List.map_append, List.prod_append]
  ac_rfl

/-- The profile from AZ (07:64,82) with the supplied radius profile. -/
@[expose] def PureIndex.profile {Atom : Type*} (i : PureIndex Atom) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  4 ^ min i.rate 1 * ENNReal.ofReal (Real.exp CX) ^ i.rate *
    (i.factors.map (fun j => radiusProfile j.2)).prod

theorem PureIndex.profile_append_le {Atom : Type*} (i j : PureIndex Atom) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) :
    (i.append j).profile CX radiusProfile ≤ i.profile CX radiusProfile * j.profile CX radiusProfile := by
  have h : min (i.rate + j.rate) 1 ≤ min i.rate 1 + min j.rate 1 := by omega
  have hp := pow_le_pow_right₀ (show (1 : ℝ≥0∞) ≤ 4 by norm_num) h
  simp only [PureIndex.profile, PureIndex.append, pow_add, List.map_append, List.prod_append]
  calc
    _ ≤ (4 ^ (min i.rate 1 + min j.rate 1) *
        (ENNReal.ofReal (Real.exp CX) ^ i.rate * ENNReal.ofReal (Real.exp CX) ^ j.rate)) *
        ((i.factors.map (fun k => radiusProfile k.2)).prod *
          (j.factors.map (fun k => radiusProfile k.2)).prod) := by gcongr
    _ = _ := by rw [pow_add]; ac_rfl

/-- The degree, rate, and radius restrictions of AZ (07:90). -/
@[expose] def PureIndex.Admissible {Atom : Type*} (i : PureIndex Atom) (D aStar : ℕ) : Prop :=
  i.factors.length ≤ D ∧ i.rate ≤ aStar ∧ ∀ j ∈ i.factors, j.2 = 0

theorem PureIndex.admissible_append {Atom : Type*} {i j : PureIndex Atom} {D aStar : ℕ}
    (hdeg : i.factors.length + j.factors.length ≤ D) (hrate : i.rate + j.rate ≤ aStar)
    (hi : ∀ k ∈ i.factors, k.2 = 0) (hj : ∀ k ∈ j.factors, k.2 = 0) :
    (i.append j).Admissible D aStar := by
  refine ⟨by simpa only [PureIndex.append, List.length_append], hrate, fun k hk => ?_⟩
  exact (List.mem_append.mp hk).elim (hi k) (hj k)

/-- AZ (07:86). The countability requirement is carried by the summation type. -/
structure Expansion {Ω Atom : Type*} {m : MeasurableSpace Ω} (ι : Type*) [Countable ι]
    (μ : @Measure Ω m) (outside : MeasurableSpace Ω) (countExp : Ω → ℝ≥0∞)
    (error : Atom × ℕ → Ω → ℝ≥0∞) (Y : Ω → ℝ≥0∞) where
  coeff : ι → Ω → ℝ≥0∞
  measurable_coeff : ∀ i, Measurable[outside] (coeff i)
  index : ι → PureIndex Atom
  dominates : ∀ᵐ ω ∂μ, Y ω ≤ ∑' i, coeff i ω * (index i).eval countExp error ω

namespace Expansion

variable {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι] {μ : @Measure Ω m}
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
  {Y : Ω → ℝ≥0∞}

/-- The norm of the chosen expansion (07:88). -/
@[expose] def norm (E : Expansion (m := m) ι μ outside countExp error Y) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, (E.index i).profile CX radiusProfile * eLpNorm (E.coeff i) q μ

theorem norm_mono [hμ : @IsProbabilityMeasure Ω m μ]
    (E : Expansion (m := m) ι μ outside countExp error Y) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞)
    {q r : ℝ≥0∞} (hqr : q ≤ r) :
    E.norm CX radiusProfile q ≤ E.norm CX radiusProfile r := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le hqr

/-- A nonnegative outside-measurable variable has the empty pure factor. -/
@[expose] def ofOutside (hY : Measurable[outside] Y) :
    Expansion (m := m) Unit μ outside countExp error Y where
  coeff _ := Y
  measurable_coeff _ := hY
  index _ := ⟨0, []⟩
  dominates := ae_of_all _ fun ω => by simp [PureIndex.eval]

theorem norm_ofOutside (hY : Measurable[outside] Y) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    (ofOutside (μ := μ) (countExp := countExp) (error := error) hY).norm CX radiusProfile q =
      eLpNorm Y q μ := by
  simp [norm, ofOutside, PureIndex.profile]

end Expansion
end
end AnomalousScaling.Root.Algebra
