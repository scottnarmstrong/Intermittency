module

public import AnomalousScaling.Model.Core.Model
public import QuenchedIntermittency.Lower.Cells.Good
public import ScalarMultifractal.Increments.Viscous.Skew
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Lower.Bad.BottomLocality
import QuenchedIntermittency.Lower.Bad.CountLocality
import QuenchedIntermittency.Lower.Bad.ErrorLocality
import QuenchedIntermittency.Lower.Main.GoodScale

/-!
# The good cells of a surface test

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). The conditions (T1), (T2), (B1)-(B3) of
a good cell of *Quenched intermittency*, with the top cutoffs restricted to the scales up to `l̄` and a free threshold
in (T2). They depend only on the cutoffs up to `l̄` near the cell.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open IntermittentField QuenchedIntermittency QuenchedIntermittency.Moments ScalarMultifractal.Viscous
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The top conditions with the top `l̄`: (T1) for the cutoffs `m'' ≤ l̄` and (T2) for `k_l̄ - k_{l+2}` with the threshold `τ`. -/
@[expose] def LocalTop (M : ABKModel d) (ω : ℤ → ShellField d) (ε₂ τ : ℝ) (b : ℕ) (lb l : ℤ) (zQ : Fin d → ℤ) : Prop :=
  (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∀ m'' : ℤ, r ≤ m'' → m'' ≤ lb →
    pathError M.nu (sigmaBar M) ∅ 1 ω (latticePt l zQ) r m'' ≤ ε₂) ∧
  lowSkewTop M ω lb l zQ ≤ ENNReal.ofReal τ

/-- The bottom conditions (B1)-(B3) at the cell `J` of index `uJ`. -/
@[expose] def BottomAt (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (p : ℝ) (n : ℤ) (cw Cδ K2 ε₀ δcnt h CX : ℝ)
    (l : ℤ) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ) : Prop :=
  LowBottomOne M ω e' p n (3 / 4 * cw) l hnl zQ uJ ∧ LowBottomTwo M ω e' p n Cδ K2 l hnl zQ uJ ∧
    LowBottomThree M ω ε₀ δcnt h CX l zQ uJ

/-- The bottom conditions (B1)-(B3) for some cell `J`. -/
@[expose] def LocalBottom (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (p : ℝ) (n : ℤ) (cw Cδ K2 ε₀ δcnt h CX : ℝ)
    (l : ℤ) (zQ : Fin d → ℤ) : Prop :=
  ∃ hnl : n ≤ l, ∃ uJ : Fin d → ℤ, latticePt (l - 5) uJ ∈ cube (latticePt l zQ) l ∧
    BottomAt M ω e' p n cw Cδ K2 ε₀ δcnt h CX l hnl zQ uJ

/-- The error of a cube depends on two cutoffs on the closed cube. -/
private theorem pathError_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} (x : Vec d) (r m : ℤ) {S : Set (Vec d)}
    (hS : closure (cube x r) ⊆ S) (hm : Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m ω') S)
    (hr : Set.EqOn (coeffField M.nu r ω) (coeffField M.nu r ω') S) :
    pathError M.nu (sigmaBar M) ∅ 1 ω x r m = pathError M.nu (sigmaBar M) ∅ 1 ω' x r m := by
  have h (η : ℤ → ShellField d) : pathError M.nu (sigmaBar M) ∅ 1 η x r m =
      qiresampleZ M r m (N := 0) (fun _ ↦ x) η - 1 := by
    have e : (fun z ↦ coeffField M.nu m η z - coeffField M.nu r η z) = shellBand η r m := funext fun z ↦ by
      rw [coeffField_eq_add_shellBand M.nu η r m z, add_sub_cancel_left]
    simp only [pathError, pathCentre_empty, qiresampleZ, ciSup_const, add_sub_cancel_left, e]
    rfl
  rw [h, h, qilowB_resampleZ_eq M r m _ (fun _ ↦ by rw [compare_rotCube_one]; exact hS) hm hr]

/-- The mean slopes in a cube depend on the cutoff field on the closed cube. -/
theorem cubeMatrix_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} (s : ℤ) (x : Vec d) {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hQx : Q ⊆ cube x s)
    (h : Set.EqOn (coeffField M.nu s ω) (coeffField M.nu s ω') (closure (cube x s))) :
    cubeMatrix M.nu_pos s x Q ω = cubeMatrix M.nu_pos s x Q ω' := by
  let f (η : ℤ → ShellField d) : closure (cube x s) → Mat d := fun y ↦ coeffField M.nu s η y
  ext i k
  let g := MeasurableSpace.comap f inferInstance
  have hf : Measurable[g] f := Measurable.of_comap_le le_rfl
  have hm : ∀ z ∈ closure (cube x s), ∀ a b, Measurable[g] fun η ↦ coeffField M.nu s η z a b := fun z hz a b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ((measurable_pi_apply (⟨z, hz⟩ : closure (cube x s))).comp hf))
  exact (measurable_cubeAverage_of (mΩ := g) M.nu_pos s x hm hQ hQx (Pi.single k 1) i).factorsThrough
    (funext fun y ↦ h y.2)

private theorem lowBottomOne_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} (e' : Vec d) (p : ℝ) {n : ℤ} (cw : ℝ) {l : ℤ}
    (hnl : n ≤ l) (hn : n ≤ l - 5) (zQ uJ : Fin d → ℤ)
    (h : Set.EqOn (coeffField M.nu (l + 2) ω) (coeffField M.nu (l + 2) ω') (closure (cube (latticePt l zQ) (l + 2))))
    (hB : LowBottomOne M ω e' p n cw l hnl zQ uJ) : LowBottomOne M ω' e' p n cw l hnl zQ uJ := by
  intro ζ hζ
  refine (hB ζ hζ).trans_eq (congrArg ENNReal.ofReal (ivcells_cellAvg_congr rfl fun z ↦ ?_))
  obtain ⟨u, hu, hz⟩ := Set.mem_iUnion₂.1 z.2
  rw [cubeMatrix_congr M (l + 2) (latticePt l zQ) (measurableSet_cube _ _) ?_ h]
  exact (qilowC_aligned_subcell hn hz).trans ((qilowC_aligned_subcell (by omega) hu.1).trans (chainA_cube_subset _ (by omega)))

/-- **The good cells of a surface test are local.** -/
theorem localTop_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} {ε₂ τ : ℝ} {b : ℕ} {lb l : ℤ} {zQ : Fin d → ℤ}
    (hlb : l + 2 + b ≤ lb) (h : CutoffsAgree M lb (closure (cube (latticePt l zQ) (l + 2 + b))) ω ω')
    (ht : LocalTop M ω ε₂ τ b lb l zQ) : LocalTop M ω' ε₂ τ b lb l zQ := by
  refine ⟨fun r hr m hrm hm ↦ ?_, ?_⟩
  · rw [← pathError_congr M (latticePt l zQ) r m (closure_mono (chainA_cube_subset _ (Finset.mem_Icc.1 hr).2)) (h m hm)
      (h r (hrm.trans hm))]
    exact ht.1 r hr m hrm hm
  · have h1 := (h.mono (subset_closure.trans' (chainA_cube_subset _ (show l + 2 ≤ l + 2 + b by omega)))).shellBand
      (i := l + 2) (j := lb) (by omega) le_rfl
    have h2 := skewSize_congr_on (σ := 1) (l := l + 2) (cube_isDomain (latticePt l zQ) (l + 2)).1 h1
    have h3 := ht.2
    unfold lowSkewTop at h3 ⊢
    unfold shellBand at h2
    rwa [h2] at h3

theorem localBottom_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d} {e' : Vec d} {p : ℝ} {n : ℤ}
    {cw Cδ K2 ε₀ δcnt h CX : ℝ} {l : ℤ} {zQ : Fin d → ℤ} (hn : n ≤ l - 5)
    (ha : CutoffsAgree M (l + 2) (closure (cube (latticePt l zQ) (l + 2))) ω ω')
    (hb : LocalBottom M ω e' p n cw Cδ K2 ε₀ δcnt h CX l zQ) : LocalBottom M ω' e' p n cw Cδ K2 ε₀ δcnt h CX l zQ := by
  obtain ⟨hnl, uJ, huJ, h1, h2, h3⟩ := hb
  have hag (u : Fin d → ℤ) (hu : u ∈ lowFarIndex l zQ uJ) (r : ℤ) (hr : r ≤ l + 2) :
      Set.EqOn (coeffField M.nu r ω) (coeffField M.nu r ω') (closure (cube (latticePt (l - 5) u) (l - 1))) := by
    refine (ha r hr).mono (closure_mono fun w hw ↦ ?_)
    have h1 := mem_cube_iff_norm_sub_lt.1 hw
    have h2 := mem_cube_iff_norm_sub_lt.1 hu.1
    refine mem_cube_iff_norm_sub_lt.2 ((norm_sub_le_norm_sub_add_norm_sub w (latticePt (l - 5) u) (latticePt l zQ)).trans_lt ?_)
    have e1 : (3 : ℝ) ^ (l - 1) = (3 : ℝ) ^ l / 3 := by rw [zpow_sub₀ three_ne_zero]; norm_num
    have e2 : (3 : ℝ) ^ (l + 2) = (3 : ℝ) ^ l * 9 := by rw [zpow_add₀ three_ne_zero]; norm_num
    have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
    rw [e1] at h1
    rw [e2]
    linarith
  refine ⟨hnl, uJ, huJ, lowBottomOne_congr M e' p _ hnl hn zQ uJ (ha _ le_rfl) h1,
    (qilowB_bottomTwo_iff M e' p n Cδ K2 l hnl zQ uJ hag).1 h2, fun u hu ↦ ?_⟩
  rw [← qilowB_lowCount_eq M ε₀ δcnt h l u (hag u hu)]
  exact h3 u hu

end ScalarMultifractal.Levels.OneParent
