module

public import AnomalousScaling.TwoLevel.WindowAB.ScaleMajorants
public import AnomalousScaling.TwoLevel.WindowAB.Chain
public import AnomalousScaling.TwoLevel.WindowAB.BoxComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-!
# Pointwise readout of the expanded window majorants

Scale the sum and the threshold by the same positive constant before applying
the exceptional-event estimate. This preserves the threshold test.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Rescaling only the threshold test leaves the majorant unchanged. -/
theorem affineWindowMajorant_rescale {Ω K : Type*} (I : Finset K)
    (ε : K → Ω → ℝ≥0∞) (χ : Ω → ℝ≥0∞) (w : K → ℝ≥0∞)
    (C v cap : ℝ≥0∞) {α t : ℝ} (hα : 0 < α) (ω : Ω) :
    affineWindowMajorant I ε χ w C v (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap ω =
      affineWindowMajorant I ε χ w C v 1 (ENNReal.ofReal t) cap ω := by
  unfold affineWindowMajorant
  rw [← Finset.mul_sum, mul_comm t α, ENNReal.ofReal_mul hα.le]
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  simp only [ENNReal.mul_lt_mul_iff_right hα0 ENNReal.ofReal_ne_top, one_mul]

/-- Pointwise monotonicity in the comparison errors, including the exceptional term. -/
theorem affineWindowMajorant_mono_errors {Ω K : Type*} (I : Finset K)
    {ε ε' : K → Ω → ℝ≥0∞} (χ : Ω → ℝ≥0∞) (w : K → ℝ≥0∞)
    (C v α τ cap : ℝ≥0∞) (ω : Ω) (hε : ∀ k ∈ I, ε k ω ≤ ε' k ω) :
    affineWindowMajorant I ε χ w C v α τ cap ω ≤
      affineWindowMajorant I ε' χ w C v α τ cap ω := by
  unfold affineWindowMajorant
  apply mul_le_mul' le_rfl
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul' le_rfl
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul' le_rfl (hε k hk)))
  · split_ifs with h h'
    · exact le_rfl
    · exact (h' (h.trans_le (Finset.sum_le_sum fun k hk ↦ mul_le_mul' le_rfl (hε k hk)))).elim
    · exact zero_le
    · exact le_rfl

private theorem windowAB_majorant_ofReal {K : Type*} (I : Finset K) (ε w : K → ℝ)
    (hε : ∀ k ∈ I, 0 ≤ ε k) (hw : ∀ k ∈ I, 0 ≤ w k) {χ C v t cap : ℝ}
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (hv : 0 ≤ v) (ht : 0 ≤ t) (hcap : 0 ≤ cap) :
    affineWindowMajorant I (fun k (_ : Unit) ↦ ENNReal.ofReal (ε k))
        (fun _ ↦ ENNReal.ofReal χ) (fun k ↦ ENNReal.ofReal (w k)) (ENNReal.ofReal C)
        (ENNReal.ofReal v) 1 (ENNReal.ofReal t) (ENNReal.ofReal cap) () =
      ENNReal.ofReal (C * (v * χ + (1 + χ) * (∑ k ∈ I, w k * ε k) +
        if t < ∑ k ∈ I, ε k then cap * χ else 0)) := by
  have hs : ∑ k ∈ I, ENNReal.ofReal (w k) * ENNReal.ofReal (ε k) =
      ENNReal.ofReal (∑ k ∈ I, w k * ε k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (hw k hk) (hε k hk)]
    exact Finset.sum_congr rfl fun k hk ↦ (ENNReal.ofReal_mul (hw k hk)).symm
  have hsum : ∑ k ∈ I, ENNReal.ofReal (ε k) = ENNReal.ofReal (∑ k ∈ I, ε k) :=
    (ENNReal.ofReal_sum_of_nonneg hε).symm
  unfold affineWindowMajorant
  simp only [one_mul, hs, hsum, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  have hnon : 0 ≤ (1 + χ) * ∑ k ∈ I, w k * ε k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (hε k hk))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hχ,
    ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul (add_nonneg zero_le_one hχ),
    ← ENNReal.ofReal_add (mul_nonneg hv hχ) hnon]
  split_ifs with h
  · rw [← ENNReal.ofReal_mul hcap,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hv hχ) hnon) (mul_nonneg hcap hχ),
      ← ENNReal.ofReal_mul hC]
  · rw [add_zero, add_zero, ← ENNReal.ofReal_mul hC]

/-- The two local majorants bound the oscillation plus slope and the excess,
respectively. The full range of errors can also be used for the threshold
test and the unweighted sum. -/
theorem exists_two_window_majorant_readout (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s θ : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ) (hθ1 : θ < 1) :
    ∃ t C : ℝ, t ∈ Set.Ioc 0 1 ∧ 0 < C ∧
      ∀ (M : ABKModel d) (z x : Vec d) (m c' : ℤ) (H : ℝ),
      x ∈ cube z m → c' < m → (m : ℝ) - c' ≤ H →
      ∀ (χ : (ℤ → ShellField d) → ℝ≥0∞) (ω : ℤ → ShellField d), χ ω ≠ ⊤ →
      ∀ (e : Vec d), vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      let U := fun k ↦ cube x k ∩ cube z m
      ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f) ≤ χ ω →
      let I := Finset.Icc c' m
      let ε := fun k ω ↦ ENNReal.ofReal (cubeError M (s / 8) x k m ω)
      let cap := ENNReal.ofReal (Real.exp ((2 + (d : ℝ)) * H))
      ∀ (l : ℤ) (_hl : l ∈ Set.Icc c' m) (hU : IsBox (U l) l)
        (hf : MemLp f 2 (volume.restrict (U l))) (α : ℝ), 0 < α →
        (ENNReal.ofReal (cubeOscillation (U l) l f +
          vecNorm (affineSlope (U l) hU.affineDomain (hf.toLp f))) ≤
          affineWindowMajorant I ε χ (fun _ ↦ 1) (ENNReal.ofReal C)
            1 (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap ω) ∧
        (ENNReal.ofReal (affineExcessScaled l (U l) f) ≤
          affineWindowMajorant I ε χ (fun k ↦ if l ≤ k then ENNReal.ofReal (θ ^ (k - l)) else 0)
            (ENNReal.ofReal C) (ENNReal.ofReal (θ ^ (m - l)))
            (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap ω) := by
  classical
  obtain ⟨t, C, ht, hC, HC⟩ := exists_two_window_chain_majorants d hd hs hs4 hθ hθ1
  refine ⟨t, C, ht, hC, ?_⟩
  intro M z x m c' H hx hcm hH χ ω hχ e he u hu hbc f U htop I ε cap l hl hU hf α hα
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos three_pos _).trans hθ
  let χr := (χ ω).toReal
  let er : ℤ → ℝ := fun k ↦ cubeError M (s / 8) x k m ω
  let w : ℤ → ℝ := fun k ↦ if l ≤ k then θ ^ (k - l) else 0
  have hχr : 0 ≤ χr := ENNReal.toReal_nonneg
  have her (k : ℤ) : 0 ≤ er k := homogErrorS_nonneg (by positivity) ..
  have hw (k : ℤ) : 0 ≤ w k := by dsimp only [w]; split_ifs <;> positivity
  have htopr : (3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f ≤ χr :=
    (ENNReal.ofReal_le_iff_le_toReal hχ).1 htop
  obtain ⟨hν, hϑ⟩ := HC M ω z x m c' H hx hcm hH e he u hu hbc χr hχr htopr l hl hU hf
  let S := ∑ k ∈ Finset.Ioc c' m, er k
  let S' := ∑ k ∈ I, er k
  let b := Real.exp ((2 + (d : ℝ)) * H)
  have hSS' : S ≤ S' := Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Ioc.1 hk).1.le, (Finset.mem_Ioc.1 hk).2⟩)
    (fun k _ _ ↦ her k)
  have htail : (if S ≤ t then 0 else C * b * χr) ≤ C * (if t < S' then b * χr else 0) := by
    by_cases h : S ≤ t
    · rw [ite_eq_left h]
      exact mul_nonneg hC.le (by split_ifs <;> positivity)
    · rw [ite_eq_right h, ite_eq_left ((lt_of_not_ge h).trans_le hSS'), mul_assoc]
  have hsum : (∑ k ∈ I, w k * er k) = ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * er k := by
    have hfilter : I.filter (l ≤ ·) = Finset.Icc l m := by
      ext k
      simp only [I, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hl.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [← hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]
    split_ifs <;> simp only [zero_mul]
  have rep (wr : ℤ → ℝ) (hwr : ∀ k, 0 ≤ wr k) {v : ℝ} (hv : 0 ≤ v) :
      affineWindowMajorant I ε χ (fun k ↦ ENNReal.ofReal (wr k)) (ENNReal.ofReal C)
          (ENNReal.ofReal v) (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap ω =
        ENNReal.ofReal (C * (v * χr + (1 + χr) * (∑ k ∈ I, wr k * er k) +
          if t < S' then b * χr else 0)) := by
    rw [affineWindowMajorant_rescale I ε χ _ _ _ _ hα]
    have hχr' : ENNReal.ofReal χr = χ ω := ENNReal.ofReal_toReal hχ
    simpa only [affineWindowMajorant, hχr', ε, er, cap, b, S'] using
      windowAB_majorant_ofReal I er wr (fun k _ ↦ her k) (fun k _ ↦ hwr k)
        hχr hC.le hv ht.1.le (Real.exp_nonneg _)
  constructor
  · have hrep := rep (fun _ ↦ 1) (fun _ ↦ zero_le_one) zero_le_one
    simp only [ENNReal.ofReal_one, one_mul] at hrep
    rw [hrep]
    apply ENNReal.ofReal_le_ofReal
    refine hν.trans ?_
    change C * (χr + (1 + χr) * S) + (if S ≤ t then 0 else C * b * χr) ≤ _
    calc
      _ ≤ C * (χr + (1 + χr) * S') + C * (if t < S' then b * χr else 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hSS' (by positivity))) hC.le) htail
      _ = _ := by ring
  · have heq (k : ℤ) : ENNReal.ofReal (w k) = if l ≤ k then ENNReal.ofReal (θ ^ (k - l)) else 0 := by
      dsimp only [w]
      split_ifs <;> simp only [ENNReal.ofReal_zero]
    simp_rw [← heq]
    rw [rep w hw (zpow_nonneg hθ0.le _), hsum]
    apply ENNReal.ofReal_le_ofReal
    refine hϑ.trans ?_
    let R := ∑ k ∈ Finset.Icc l m, θ ^ (k - l) * er k
    change C * θ ^ (m - l) * χr + C * (1 + χr) * R + (if S ≤ t then 0 else C * b * χr) ≤
      C * (θ ^ (m - l) * χr + (1 + χr) * R + if t < S' then b * χr else 0)
    calc
      _ ≤ C * θ ^ (m - l) * χr + C * (1 + χr) * R + C * (if t < S' then b * χr else 0) :=
        add_le_add le_rfl htail
      _ = _ := by ring

/-- The box and averaged-oscillation conclusions of (09:261 and 09:289–291)
from a common grid majorant. -/
theorem two_window_box_readout {z : Vec d} {m c' : ℤ} (hc : c' < m) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z m))) {χ Y : ℝ≥0∞}
    (htop : ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f) ≤ χ)
    (hgrid : ∀ (j : Fin d → ℤ), let x := z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j a : ℝ))
      x ∈ cube z m → ∀ l ∈ Set.Icc c' m, ENNReal.ofReal (cubeOscillation (cube x l ∩ cube z m) l f) ≤ Y)
    (e : Vec d) (he : vecNorm e = 1) :
    let A := ENNReal.ofReal (3 * Real.sqrt (12 ^ d)) * (Y + χ)
    (∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ cube z m → c' - 1 ≤ i →
      ENNReal.ofReal (cubeOscillation B i f) ≤ A) ∧
    ∀ (U : Set (Vec d)) (j l : ℤ), IsBox U j → U ⊆ cube z m → c' - 1 ≤ l →
      ENNReal.ofReal (averagedOscillation z m l f U) ≤ A ∧
      ENNReal.ofReal (averagedOscillation z m l (fun x ↦ f x + vecDot e x) U) ≤ 1 + A := by
  intro A
  let C := (3 : ℝ) * Real.sqrt (12 ^ d)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD := isBox_cube z m
  have : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 hD.isBounded.measure_lt_top.ne
  by_cases hfin : Y + χ = ⊤
  · have hA : A = ⊤ := by
      change ENNReal.ofReal C * (Y + χ) = ⊤
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    simp only [hA, le_top, add_top, and_self, implies_true]
  have hY := (ENNReal.add_ne_top.1 hfin).1
  have hχ := (ENNReal.add_ne_top.1 hfin).2
  have hA : A = ENNReal.ofReal (C * (Y.toReal + χ.toReal)) := by
    change ENNReal.ofReal C * (Y + χ) = _
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hY, ENNReal.ofReal_toReal hχ]
  have hosc : cubeOscillation (cube z m) m f ≤ χ.toReal := by
    have H := normalizedL2On_sub_average_le_sub_const
      (pos_iff_ne_zero.2 (ENNReal.toReal_ne_zero.1 hD.volume_toReal_pos.ne').1)
      hD.isBounded.measure_lt_top.ne (hf.integrable one_le_two) hf.integrable_sq 0
    simp only [sub_zero] at H
    exact (mul_le_mul_of_nonneg_left H (zpow_nonneg three_pos.le _)).trans
      ((ENNReal.ofReal_le_iff_le_toReal hχ).1 htop)
  have hbr (B : Set (Vec d)) (i : ℤ) (hB : IsBox B i) (hBD : B ⊆ cube z m) (hi : c' - 1 ≤ i) :
      cubeOscillation B i f ≤ C * (Y.toReal + χ.toReal) :=
    (two_window_box_bound hc hf (fun j hx l hl ↦ (ENNReal.ofReal_le_iff_le_toReal hY).1
      (hgrid j hx l hl)) hB hBD hi).trans (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
          (hosc.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg))) hC.le)
  refine ⟨fun B i hB hBD hi ↦ hA.symm ▸ ENNReal.ofReal_le_ofReal (hbr B i hB hBD hi), ?_⟩
  intro U j l hU hUD hl
  have hZ : 0 ≤ C * (Y.toReal + χ.toReal) :=
    mul_nonneg hC.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hc' : c' - 1 ≤ m := by omega
  constructor
  · rw [hA]
    exact ENNReal.ofReal_le_ofReal (two_window_averaged_le_of_boxes hc' hf hZ hbr hU hUD hl)
  · let fe := fun x ↦ f x + vecDot e x
    have hlin : MemLp (fun x ↦ vecDot e x) 2 (volume.restrict (cube z m)) :=
      (H1Function.affineOnIsSobolevRegularDomain hD.isDomain.isSobolevRegularDomain e).memL2.ae_eq
        (.of_forall fun x ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ x)
    have hfe : MemLp fe 2 (volume.restrict (cube z m)) := hf.add hlin
    have hbr' (B : Set (Vec d)) (i : ℤ) (hB : IsBox B i) (hBD : B ⊆ cube z m)
        (hi : c' - 1 ≤ i) : cubeOscillation B i fe ≤ 1 + C * (Y.toReal + χ.toReal) :=
      (two_window_oscillation_add_datum hB (hf.mono_measure (Measure.restrict_mono hBD le_rfl)) e he).trans
        (add_le_add le_rfl (hbr B i hB hBD hi))
    rw [hA, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hZ]
    exact ENNReal.ofReal_le_ofReal (two_window_averaged_le_of_boxes hc' hfe
      (add_nonneg zero_le_one hZ) hbr' hU hUD hl)

end AnomalousScaling.TwoLevel
