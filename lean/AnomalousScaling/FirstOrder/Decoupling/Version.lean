module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.FirstOrder.Decoupling.Resample
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.FirstOrder.Decoupling.Condition
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The versions used in the decoupling

AZ proof of Theorem `t.decoupling` (`sections/13-first-order.tex:527-547`). The coarse slope is a
function of the shells of scales at most `m`, the lagged factor `P_i` is a function of the shells
in `(L', m]`, and the random maps `Φ_{i,y}` are replaced by versions which are continuous for
every sample.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open AnomalousScaling.Root (completedSigma completedLaw)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- The coarse slope has, entry by entry, a version which is a function of the shells of scales
at most `m`. -/
theorem dec_slope_version (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    ∃ S : (ℤ → ShellField d) → Mat d,
      (∀ a b, StronglyMeasurable[shellsSigma d (Set.Iic m)] fun ω ↦ S ω a b) ∧
        coarseSlope M hs i =ᵐ[M.P.toMeasure] S := by
  have : NeZero d := neZero_of_model M
  have hle : ∀ l ≤ m, sigmaLE M l Set.univ ≤
      completion M.P.toMeasure (shellsSigma d (Set.Iic m)) := fun l hl ↦
    (Block.blk_sigmaLE_le_shellSigma M l Set.univ).trans
      (Block.blk_shellSigma_mono M (Set.Iic_subset_Iic.2 hl))
  have hG : Measurable[completion M.P.toMeasure (shellsSigma d (Set.Iic m))]
      (osaG M hs i m) := by
    refine measurable_osaG_of M hs i m (fun x a b ↦ ?_) (fun x a b ↦ ?_) (fun a b ↦ ?_)
    · exact (measurable_coeffField_entry_sigmaLE M M.nu m (Set.mem_univ x) a b).mono
        (hle m le_rfl) le_rfl
    · exact (measurable_coeffField_entry_sigmaLE M M.nu (min L m) (Set.mem_univ x) a b).mono
        (hle _ (min_le_right _ _)) le_rfl
    · let : MeasurableSpace (ℤ → ShellField d) :=
        completion M.P.toMeasure (shellsSigma d (Set.Iic m))
      simp only [osaT, Matrix.sum_apply]
      refine Finset.measurable_fun_sum _ fun j hj ↦ ?_
      simp only [AnomalousScaling.Block.blkShellTerm, Matrix.smul_apply, smul_eq_mul]
      have hD : MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
          cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) m ∧
          0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
        subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)
      have hj' : Measurable fun ω : ℤ → ShellField d ↦ ω j :=
        Block.blk_measurable_shell M (Set.mem_Iic.2 (Finset.mem_Ioc.1 hj).2)
      exact ((AnomalousScaling.Fresh.measurable_average_oneShellMatrix (cube_isDomain _ m) hD.1 hD.2.1 hD.2.2
        a b).comp hj').const_mul _
  have h : ∀ a b : Fin d, ∃ f₀, StronglyMeasurable[shellsSigma d (Set.Iic m)] f₀ ∧
      (fun ω ↦ osaG M hs i m ω a b) =ᵐ[M.P.toMeasure] f₀ := fun a b ↦
    dec_exists_version M _ (by
      let : MeasurableSpace (ℤ → ShellField d) :=
        completion M.P.toMeasure (shellsSigma d (Set.Iic m))
      exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG))
  choose S hSm hSe using h
  refine ⟨fun ω a b ↦ S a b ω, hSm, ?_⟩
  filter_upwards [osaG_top_ae M hs i, ae_all_iff.2 fun a ↦ ae_all_iff.2 (hSe a)] with ω h1 h2
  rw [← h1]
  exact Matrix.ext h2

/-- The lagged factor does not see the shells of scales at most `L'`. -/
theorem dec_laggedFactor_merge (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    ∀ᵐ x ∂M.P.toMeasure.prod M.P.toMeasure,
      laggedFactor M hs i (decMerge (Set.Iic L')ᶜ x) = laggedFactor M hs i x.2 := by
  have : NeZero d := neZero_of_model M
  have hfresh := AnomalousScaling.Fresh.freshMatrix_eq_sum_oneShellMatrix M
  have h1 := (measurePreserving_decMerge M (Set.Iic L')ᶜ).quasiMeasurePreserving.ae hfresh
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd
      (M.P.toMeasure.prod M.P.toMeasure) M.P.toMeasure := Measure.quasiMeasurePreserving_snd
  filter_upwards [h1, hsnd.ae hfresh] with x hx hy
  have key : ∀ (y : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
      (hD : MeasurableSet D ∧ D ⊆ cube y l ∧ 0 < volume D), L' ≤ l - g →
      freshMatrix M y l g D hD (decMerge (Set.Iic L')ᶜ x) = freshMatrix M y l g D hD x.2 := by
    intro y l g D hD hg
    rw [hx y l g D hD, hy y l g D hD]
    refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk' : k ∈ (Set.Iic L')ᶜ := by
      have := (Finset.mem_Ioc.1 hk).1
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
      omega
    simp only [decMerge, ite_eq_left hk']
  have hLm := hs.2.2
  have hL'L := hs.2.1
  unfold laggedFactor blockFresh
  rw [key _ _ _ _ _ (by omega), key _ _ _ _ _ (by omega)]

/-- A function which is measurable in the first variable and continuous in the second is jointly
measurable. -/
private theorem dec_measurable_joint {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : Ω → E → ℝ} (hm : ∀ A, Measurable fun ω ↦ f ω A)
    (hc : ∀ ω, Continuous (f ω)) : Measurable fun x : Ω × E ↦ f x.1 x.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun A ω ↦ f ω A) hc hm).comp
    measurable_swap

/-- A version of `Φ`, measurable in the sample for every `A`, with the bounds for every sample:
the entries are jointly measurable and `Φ` is continuous in `A`. The σ-algebra is the completion
of `m₀` for `μ`, on an arbitrary probability space. -/
theorem dec_phi_version {Ω : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω}
    {p : ℝ} (hp : 0 ≤ p) {Φ : Ω → Mat d → Mat d} {v : Ω → ℝ} (hv : ∀ ω, 0 ≤ v ω)
    (hΦm : ∀ A, Measurable[completion μ m₀] fun ω ↦ Φ ω A)
    (hΦb : ∀ᵐ ω ∂μ, ∀ A A' : Mat d,
      matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v ω ∧
      matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * v ω) :
    ∃ Ψ : Ω → Mat d → Mat d,
      (∀ᵐ ω ∂μ, Ψ ω = Φ ω) ∧
      (∀ a b, @Measurable _ _ (@Prod.instMeasurableSpace _ _ (completion μ m₀) MeasurableSpace.pi)
        _ fun x : Ω × (Fin d → Fin d → ℝ) ↦ Ψ x.1 (Matrix.of x.2) a b) ∧
      (∀ ω A, matrixOperatorNorm (Ψ ω A) ≤
        Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v ω) ∧
      (∀ ω A A', matrixOperatorNorm (Ψ ω A - Ψ ω A') ≤ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * v ω) ∧
      ∀ ω, Continuous (Ψ ω) := by
  classical
  set G : Set Ω := {ω | ∀ A A' : Mat d,
    matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v ω ∧
      matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * v ω} with hG
  have hGm : MeasurableSet[completion μ m₀] G :=
    MeasurableSet.of_compl ((le_sup_right (α := MeasurableSpace Ω)) _
      (MeasurableSpace.measurableSet_generateFrom
        (s := {s | μ s = 0}) (ae_iff.1 hΦb)))
  set Ψ : Ω → Mat d → Mat d := fun ω A ↦ if ω ∈ G then Φ ω A else 0 with hΨ
  have h0 : matrixOperatorNorm (0 : Mat d) = 0 := by
    simp [Homogenization.Book.Ch02.matrixOperatorNorm]
  have hbound : ∀ ω A, matrixOperatorNorm (Ψ ω A) ≤
      Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v ω := by
    intro ω A
    by_cases h : ω ∈ G
    · simp only [hΨ, ite_eq_left h]
      exact (h A A).1
    · simp only [hΨ, ite_eq_right h, h0]
      exact mul_nonneg (Real.exp_nonneg _) (hv ω)
  have hlip : ∀ ω A A', matrixOperatorNorm (Ψ ω A - Ψ ω A') ≤ p * Real.exp ((p - 2) *
      (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
        matrixOperatorNorm (A - A') * v ω := by
    intro ω A A'
    by_cases h : ω ∈ G
    · simp only [hΨ, ite_eq_left h]
      exact (h A A').2
    · simp only [hΨ, ite_eq_right h, sub_self, h0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hp (Real.exp_nonneg _))
        (matrixOperatorNorm_nonneg _)) (hv ω)
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  have hcont : ∀ ω, Continuous (Ψ ω) := by
    intro ω
    refine continuous_iff_continuousAt.2 fun A ↦ ?_
    have hb : Continuous fun A' : Mat d ↦ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * v ω := by fun_prop
    have ht := hb.tendsto A
    rw [sub_self, h0, mul_zero, zero_mul] at ht
    refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun A' ↦ ?_) ht)
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact (Homogenization.Book.Ch02.abs_entry_le_matrixOperatorNorm
      (Ψ ω A - Ψ ω A') a b).trans (hlip ω A A')
  refine ⟨Ψ, ?_, fun a b ↦ ?_, hbound, hlip, hcont⟩
  · filter_upwards [hΦb] with ω hω
    funext A
    exact ite_eq_left (show ω ∈ G from hω)
  · let : MeasurableSpace Ω := completion μ m₀
    have hm : ∀ A : Fin d → Fin d → ℝ, Measurable fun ω ↦ Ψ ω (Matrix.of A) a b := by
      intro A
      have e : (fun ω ↦ Ψ ω (Matrix.of A) a b) =
          G.indicator fun ω ↦ Φ ω (Matrix.of A) a b := by
        funext ω
        by_cases h : ω ∈ G <;> simp [hΨ, h]
      rw [e]
      exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hΦm _))).indicator hGm
    exact dec_measurable_joint (E := Fin d → Fin d → ℝ)
      (f := fun ω A ↦ Ψ ω (Matrix.of A) a b) hm
      fun ω ↦ ((hcont ω).comp (continuous_id : Continuous fun A : Fin d → Fin d → ℝ ↦
        (Matrix.of A : Mat d))).matrix_elem a b

end AnomalousScaling.FirstOrder
