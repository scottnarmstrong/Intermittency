module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Restrict
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.Filter.CountableSeparatingOn
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.dim_upper
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.Positive
import ScalarMultifractal.One.Pair.CellDim
import ScalarMultifractal.One.Pair.Constants
import ScalarMultifractal.One.Pair.Recurrence

/-! # The pair of local dimensions is deterministic (Section 14.1, Step 3)

Source: `sections/14b-one.tex:140-153`. A set of pairs which carries half of the mean energy of `A_*`
carries all of it, so the law of the pair takes only the values zero and one, and it is a Dirac mass. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

open Blocks

/-- A statement which holds almost surely at almost every point holds for `S` or for its complement for
every measurable `S`: then the value is deterministic. -/
private theorem exists_const_of_zero_one {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace.CountablySeparated Y] {P : Measure Ω}
    {τ : Ω → Measure X} {L : Ω → X → Y}
    (h : ∀ S : Set Y, MeasurableSet S →
      (∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ S) ∨ ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ Sᶜ) :
    ∃ y, ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x = y := by
  let l : Filter Y :=
    { sets := {S | ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ S}
      univ_sets := by
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ univ
        exact .of_forall fun _ ↦ .of_forall fun _ ↦ mem_univ _
      sets_of_superset := fun {S T} h1 h2 ↦ by
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ T
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ S at h1
        filter_upwards [h1] with ω h
        filter_upwards [h] with x h using h2 h
      inter_sets := fun {S T} h1 h2 ↦ by
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ S ∩ T
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ S at h1
        change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ T at h2
        filter_upwards [h1, h2] with ω h h'
        filter_upwards [h, h'] with x h h' using ⟨h, h'⟩ }
  have hl : CountableInterFilter l := ⟨fun s hs hsl ↦ by
    change ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, L ω x ∈ ⋂₀ s
    filter_upwards [(ae_ball_iff hs).2 hsl] with ω hω
    filter_upwards [(ae_ball_iff hs).2 hω] with x hx using mem_sInter.2 hx⟩
  exact exists_singleton_mem_of_forall_separating (l := l) MeasurableSet h

/-- One of two complementary sets carries half of the mean energy of `A_*`. -/
private theorem half_or_half {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → VectorMeasure (Vec d) (Mat d)} (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E)
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) {S : Set (EReal × EReal)} (hS : MeasurableSet S) :
    (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂P) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂P ∨
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂P) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet Sᶜ (μ ω) (hμ ω)) ∂P := by
  have h1 : Measurable fun ω ↦ traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) := by
    have h (ω : Ω) : traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) =
        ENNReal.ofReal (Matrix.trace (dimRestrict S (μ ω) (hμ ω) univ)) := by
      rw [traceMeasure_apply (hμ ω) (measurableSet_dimSet (hμ ω) hS), dimRestrict_apply (hμ ω) hS .univ,
        univ_inter]
    simp only [h]
    exact (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp (measurable_dimRestrict hμ hm hS .univ))).ennreal_ofReal
  have h2 : ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂P =
      ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂P +
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet Sᶜ (μ ω) (hμ ω)) ∂P := by
    rw [← lintegral_add_left h1]
    refine lintegral_congr fun ω ↦ ?_
    rw [← measure_union _ (measurableSet_dimSet (hμ ω) hS.compl)]
    · rw [dimSet, dimSet, preimage_compl, ← inter_union_distrib_left, union_compl_self, inter_univ]
    · exact disjoint_left.2 fun x hx hx' ↦ hx'.2 hx.2
  by_contra h
  obtain ⟨h3, h4⟩ := not_or.1 h
  have h5 := ENNReal.add_lt_add (not_le.1 h3) (not_le.1 h4)
  rw [ENNReal.add_halves, ← h2] at h5
  exact h5.false

open Classical in
/-- **Zero–one law.** A set of pairs which carries half of the mean energy of `A_*` carries all of it. -/
theorem exists_ae_localDims_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
      (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂(traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)),
        localDims (traceMeasure (μ ω) (hμ ω)) x ∈ S := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s₀, J, H, B, K, a, γ₁, hBH, hK, ha, hγ₁, Hrec⟩ := exists_recurrence d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, Hface⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμE hμ S hS hhalf ↦ ?_⟩
  obtain ⟨Z, -, -, -, hmass, hrec⟩ :=
    Hrec γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμE hμ S hS hhalf
  have hc : ENNReal.ofReal (a / (2 * K)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hanti : Antitone fun j : ℕ ↦ -2 - ((j * H + B : ℕ) : ℤ) := fun i j hij ↦ by
    have : i * H ≤ j * H := Nat.mul_le_mul_right _ hij
    simp only; omega
  have hbot : Tendsto (fun j : ℕ ↦ -2 - ((j * H + B : ℕ) : ℤ)) atTop atBot := by
    have h0 : Tendsto (fun j : ℕ ↦ -(j : ℤ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    refine tendsto_atBot_mono (fun j ↦ ?_) h0
    have : j * 1 ≤ j * H := Nat.mul_le_mul_left _ (by omega)
    omega
  filter_upwards [hrec, Hface γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμE] with ω h1 ⟨_, h2⟩
  have h2' : ∀ (n : ℤ) (z : Fin d → ℤ),
      traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0 := (h2 none).2.1
  refine ae_localDims_mem_of_frequently h2' (cube_isDomain 0 (-2)).1 hS hc hanti hbot ?_
  filter_upwards [h1] with x hx
  refine frequently_atTop.2 fun N ↦ ?_
  obtain ⟨k, hk, hkN⟩ := (hx.and (eventually_gt_atTop (2 * N))).exists
  by_contra! hno
  have hsub : {j ∈ Finset.range k | cellLaw (traceMeasure (μ ω) (hμ ω)) (-2 - ((j * H + B : ℕ) : ℤ))
      (cellOf (-2 - ((j * H + B : ℕ) : ℤ)) x) ∈ commonSet Z s₀ J K a} ⊆ Finset.range N := by
    intro j hj
    by_contra hjN
    obtain ⟨h0, hlt⟩ := hno j (not_lt.1 fun h ↦ hjN (Finset.mem_range.2 h))
    exact hlt.not_ge (hmass _ (Finset.mem_filter.1 hj).2 (isProbabilityMeasure_cellLaw h0))
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

/-- **Step 3.** There is a pair of real numbers `(s₋, s₊)` such that almost surely
`L(τ, x) = (s₋, s₊)` at `τ`-almost every `x ∈ A_*`. -/
theorem exists_deterministic_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      ∃ s₁ s₂ : ℝ, ∀ᵐ ω ∂M.P.toMeasure,
        ∀ᵐ x ∂(traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)),
          localDims (traceMeasure (μ ω) (hμ ω)) x = ((s₁ : EReal), (s₂ : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ae_localDims_mem d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_lt_lowerLocalDim d hd cstar hcstar one_pos
  obtain ⟨γ₃, hγ₃, H₃⟩ := dim_upper d hd cstar hcstar (3 / 4) (by norm_num) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_traceMeasure_eq_zero_le d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄),
    fun γ hγ hle M hM hrot μ hμE hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨⟨y₁, y₂⟩, hy⟩ := exists_const_of_zero_one (P := M.P.toMeasure)
    (τ := fun ω ↦ (traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)))
    (L := fun ω ↦ localDims (traceMeasure (μ ω) (hμ ω))) fun S hS ↦
      (half_or_half hμE.2.1 hμ hS).imp (H₁ γ hγ hle1 M hM hrot μ hμE hμ S hS)
        (H₁ γ hγ hle1 M hM hrot μ hμE hμ Sᶜ hS.compl)
  -- the entries are finite, at a realization with `τ(A_*) > 0`
  have hpos := H₄ γ hγ hle4 M hM hrot μ hμE hμ
  have hae := (hy.and (H₂ γ hγ hle2 M hM hrot μ hμE hμ)).and (((H₃ γ hγ hle3).2 M hM hrot μ hμE).2)
  have hex : ∃ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ≠ 0 := by
    intro h
    have h1 : M.P.toMeasure {ω | traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) = 0} = 1 :=
      (measure_congr (eventuallyEqSet_univ.2 (h.mono fun ω hω ↦ not_not.1 hω))).trans measure_univ
    rw [h1] at hpos
    norm_num at hpos
  obtain ⟨ω, h0, ⟨h1, h2⟩, _, h3, -⟩ := (hex.and_eventually hae).exists
  have : NeBot (ae ((traceMeasure (μ ω) (hμ ω)).restrict (cube 0 (-2)))) :=
    ae_neBot.2 fun h ↦ h0 (Measure.restrict_eq_zero.1 h)
  obtain ⟨x, h4, h5, h6⟩ := (h1.and ((ae_restrict_of_ae h2).and (ae_restrict_of_ae h3))).exists
  have h7 : lowerLocalDim (traceMeasure (μ ω) (hμ ω)) x = y₁ := (Prod.ext_iff.1 h4).1
  have h8 : upperLocalDim (traceMeasure (μ ω) (hμ ω)) x = y₂ := (Prod.ext_iff.1 h4).2
  have hle' : lowerLocalDim (traceMeasure (μ ω) (hμ ω)) x ≤ upperLocalDim (traceMeasure (μ ω) (hμ ω)) x :=
    liminf_le_limsup
  rw [h7] at h5 hle'
  rw [h8] at h6 hle'
  have hb1 : y₁ ≠ ⊥ := ((EReal.bot_lt_coe _).trans h5).ne'
  have ht2 : y₂ ≠ ⊤ := (h6.trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨y₁.toReal, y₂.toReal, ?_⟩
  rw [EReal.coe_toReal (hle'.trans_lt (lt_top_iff_ne_top.2 ht2)).ne hb1,
    EReal.coe_toReal ht2 ((bot_lt_iff_ne_bot.2 hb1).trans_le hle').ne']
  exact hy

end ScalarMultifractal.One.Pair
