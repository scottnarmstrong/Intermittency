module

public import AnomalousScaling.LocalStability.Whitney.Patch
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.TwoLevel.Dipole.Representer
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Local volume of the signed radius layer

The layer is measured inside the starting cube, which can be much smaller than the patch.
We contract the expanded patch about the grandchild centre and bound the part of its image
that leaves the starting cube by an enlargement of that cube.
-/

public section

open Homogenization MeasureTheory Metric Set
open AnomalousScaling.LocalStability.Whitney
open scoped Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem modified_cube_ball (z : Vec d) (L : ℤ) :
    cube z L = ball z ((3 : ℝ) ^ L / 2) := TwoLevel.azDipole_cube_eq_ball z L

private theorem modified_patch_contract (z x : Vec d) (L : ℤ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (3 : ℝ) ^ L + (1 - t) * patchRadius (cube z L) L x ≤
      patchRadius (cube z L) L ((1 - t) • (x - z) + z) := by
  let N := nearNeighbourhood (cube z L) L
  let X : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  let Z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hN : Convex ℝ N := by
    refine Convex.thickening ?_ _
    change Convex ℝ ((WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap '' cube z L)
    rw [modified_cube_ball]
    exact (convex_ball _ _).linear_image _
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have hz : Z ∈ N := by
    apply self_subset_thickening (by positivity : 0 < 2 * Real.sqrt d * (3 : ℝ) ^ L)
    apply mem_image_of_mem
    rw [modified_cube_ball]
    exact mem_ball_self (by positivity)
  have he : WithLp.toLp 2 ((1 - t) • (x - z) + z) = (1 - t) • X + t • Z := by
    rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_sub]
    change (1 - t) • (X - Z) + Z = (1 - t) • X + t • Z
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hdist : infDist ((1 - t) • X + t • Z) N ≤ (1 - t) * infDist X N := by
    have hg : ∀ y ∈ N, infDist ((1 - t) • X + t • Z) N ≤ (1 - t) * dist X y := by
      intro y hy
      refine (infDist_le_dist_of_mem (hN hy hz (sub_nonneg.2 ht') ht (by ring))).trans_eq ?_
      rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ht'), ← dist_eq_norm]
    by_cases h : t = 1
    · simpa only [h, sub_self, zero_smul, one_smul, zero_add, zero_mul] using hg Z hz
    · have hpos : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht' h)
      apply (div_le_iff₀ hpos).1 ?_ |>.trans_eq (mul_comm _ _)
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨y, hy, hy'⟩ := (infDist_lt_iff ⟨Z, hz⟩).mp
        (lt_add_of_pos_right (infDist X N) hε)
      exact ((div_le_iff₀ hpos).2 ((hg y hy).trans_eq (mul_comm _ _))).trans hy'.le
  have h := mul_le_mul_of_nonneg_left hdist (show 0 ≤ patchDelta d by unfold patchDelta; positivity)
  change t * (3 : ℝ) ^ L + (1 - t) * ((3 : ℝ) ^ L - patchDelta d * infDist X N) ≤
    (3 : ℝ) ^ L - patchDelta d * infDist (WithLp.toLp 2 ((1 - t) • (x - z) + z)) N
  rw [he]
  nlinarith only [h]

private theorem modified_radius_gt_neg_subset_ball (z : Vec d) (L : ℤ) (h : ℝ) :
    {x | -h < patchRadius (cube z L) L x} ⊆
      ball z ((1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L + 4 * Real.sqrt d * h) := by
  let W := (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' cube z L
  let R : ℝ := 4 * Real.sqrt d * ((3 : ℝ) ^ L + h)
  let N := nearNeighbourhood (cube z L) L
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have hc : 0 < patchDelta d := by unfold patchDelta; positivity
  have hz : z ∈ cube z L := by
    rw [modified_cube_ball]
    exact mem_ball_self (by positivity)
  have hW : W.Nonempty := ⟨WithLp.toLp 2 z, mem_image_of_mem _ hz⟩
  have hN : N.Nonempty := hW.mono (self_subset_thickening (by positivity) _)
  intro x hx
  have hr : -h < (3 : ℝ) ^ L - patchDelta d * infDist (WithLp.toLp 2 x) N := hx
  have hR : infDist (WithLp.toLp 2 x) N < R := by
    have he : ((3 : ℝ) ^ L + h) / patchDelta d = R := by
      rw [patchDelta, div_inv_eq_mul, mul_comm]
    rw [← he, lt_div_iff₀ hc, mul_comm]
    linarith only [hr]
  have hxN := (mem_thickening_iff_infDist_lt hN).2 hR
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hW).1
    ((mem_thickening_iff_infDist_lt hW).1 (thickening_thickening_subset R _ W hxN))
  obtain ⟨u, hu, rfl⟩ := hy
  rw [modified_cube_ball, mem_ball] at hu
  rw [mem_ball]
  have hxule : dist x u ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 u) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.norm_vec_le_vecNorm (x - u)
  have ht := dist_triangle x u z
  dsimp only [R] at hxy
  linarith only [ht, hxule, hxy, hu]

omit [NeZero d] in
private theorem modified_layer_ball_shell (c : Vec d) {s h D : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hD : 0 ≤ D) :
    volume.real (ball c ((s + 2 * D * h) / 2) \ ball c (s / 2)) ≤
      (2 * D * d * (1 + 2 * D) ^ (d - 1)) * h * s ^ (d - 1) := by
  let a := s + 2 * D * h
  have hs0 : 0 ≤ s := hh.le.trans hs
  have ha : s ≤ a := le_add_of_nonneg_right (by positivity)
  have ha0 : 0 ≤ a := hs0.trans ha
  have hsub : ball c (s / 2) ⊆ ball c (a / 2) :=
    ball_subset_ball (div_le_div_of_nonneg_right ha zero_le_two)
  rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
    AnomalousScaling.TwoLevel.azDipole_volume_real_ball c ((hh.trans_le hs).trans_le ha),
    AnomalousScaling.TwoLevel.azDipole_volume_real_ball c (hh.trans_le hs)]
  have hpow := abs_pow_sub_pow_le (a := a) (b := s) (n := d)
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs0 ha d)), abs_of_nonneg (sub_nonneg.2 ha),
    abs_of_nonneg ha0, abs_of_nonneg hs0, max_eq_left ha] at hpow
  refine hpow.trans ?_
  have hle : a ≤ (1 + 2 * D) * s := by
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_left hs hD]
  rw [show a - s = 2 * D * h by dsimp [a]; ring]
  calc
    _ ≤ (2 * D * h) * d * (((1 + 2 * D) * s) ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hle _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

omit [NeZero d] in
private theorem modified_volume_contract (z : Vec d) (A : Set (Vec d)) {t : ℝ} (ht : 0 ≤ 1 - t) :
    volume.real (translateSet z ((1 - t) • translateSet (-z) A)) =
      (1 - t) ^ d * volume.real A := by
  rw [measureReal_def, volume_translateSet_eq, Measure.addHaar_smul_of_nonneg _ ht,
    volume_translateSet_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]
  simp [measureReal_def]

private theorem modified_contract_subset (z c : Vec d) (L : ℤ)
    {s h D : ℝ} (hh : 0 < h) (hsmall : h < (3 : ℝ) ^ L / 8)
    (hD : D = 8 + 104 * Real.sqrt d) :
    let P := {x | -h < patchRadius (cube z L) L x}
    let A := P ∩ ball c (s / 2)
    let t := 5 * h / ((3 : ℝ) ^ L + h)
    translateSet z ((1 - t) • translateSet (-z) A) ⊆
      {x | 4 * h < patchRadius (cube z L) L x} ∩ ball c ((s + 2 * D * h) / 2) := by
  dsimp only
  let S : ℝ := (3 : ℝ) ^ L
  let t : ℝ := 5 * h / (S + h)
  have hS : 0 < S := by positivity
  change h < S / 8 at hsmall
  have htS : t * (S + h) = 5 * h := div_mul_cancel₀ _ (by positivity)
  have ht : 0 < t := by positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).2 (by linarith only [hsmall, hh])
  rintro _ ⟨_, ⟨_, ⟨x, ⟨hxP, hxB⟩, rfl⟩, rfl⟩, rfl⟩
  rw [← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · have hb := modified_patch_contract z x L ht.le ht'.le
    have hc := mul_lt_mul_of_pos_left hxP (sub_pos.2 ht')
    change t * S + (1 - t) * patchRadius (cube z L) L x ≤ _ at hb
    change 4 * h < _
    nlinarith only [hb, hc, htS]
  · have hx := mem_ball.1 (modified_radius_gt_neg_subset_ball z L h hxP)
    change dist x z < (1 / 2 + 6 * Real.sqrt d) * S + 4 * Real.sqrt d * h at hx
    have hdist : dist ((1 - t) • (x - z) + z) x = t * dist x z := by
      have he : (1 - t) • (x - z) + z - x = (-t) • (x - z) := by
        simp only [sub_smul, one_smul, neg_smul]
        abel
      rw [dist_eq_norm, he, norm_smul, norm_neg, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
    have hmove : t * dist x z ≤ D * h := by
      have hb : (1 / 2 + 6 * Real.sqrt d) * S + 4 * Real.sqrt d * h ≤
          (1 / 2 + 10 * Real.sqrt d) * (S + h) := by
        nlinarith only [Real.sqrt_nonneg (d : ℝ), mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hS.le,
          mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hh.le, hS, hh]
      calc
        _ ≤ t * ((1 / 2 + 10 * Real.sqrt d) * (S + h)) :=
          mul_le_mul_of_nonneg_left (hx.le.trans hb) ht.le
        _ = (1 / 2 + 10 * Real.sqrt d) * (5 * h) := by rw [mul_left_comm, htS]
        _ ≤ _ := by rw [hD]; nlinarith only [hh, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hh.le]
    have htri := dist_triangle ((1 - t) • (x - z) + z) x c
    rw [hdist] at htri
    exact mem_ball.2 (by linarith only [htri, hmove, mem_ball.1 hxB])

/-- The signed radius layer of thickness proportional to h occupies at most a fraction C h/s
of an arbitrary axis-aligned cube of side s. -/
theorem modified_patch_layer_volume (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z c : Vec d) (L : ℤ) (s h : ℝ), 0 < h → h ≤ s →
      volume.real ({x | -h < patchRadius (cube z L) L x ∧
        patchRadius (cube z L) L x ≤ 4 * h} ∩ ball c (s / 2)) ≤ C * h * s ^ (d - 1) := by
  let D : ℝ := 8 + 104 * Real.sqrt d
  let D' : ℝ := 2 * D * d * (1 + 2 * D) ^ (d - 1)
  have hD : 0 ≤ D := by positivity
  have hD' : 0 ≤ D' := by positivity
  refine ⟨D ^ d + 5 * d * max 1 (D ^ d) + D', by positivity, ?_⟩
  intro z c L s h hh hs
  let r := patchRadius (cube z L) L
  let S : ℝ := (3 : ℝ) ^ L
  let B := ball c (s / 2)
  let G := {x | -h < r x ∧ r x ≤ 4 * h} ∩ B
  have hS : 0 < S := by positivity
  have hs0 : 0 < s := hh.trans_le hs
  have hpow (x : ℝ) : x ^ d = x * x ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by have := NeZero.pos d; omega, pow_succ']
  by_cases hsmall : h < S / 8
  swap
  · have hrad : (1 / 2 + 6 * Real.sqrt d) * S + 4 * Real.sqrt d * h ≤ D * h / 2 := by
      dsimp [D]
      have h := mul_le_mul_of_nonneg_left (show S ≤ 8 * h by linarith only [hsmall])
        (show 0 ≤ 1 / 2 + 6 * Real.sqrt d by positivity)
      linarith only [h]
    have hsub : G ⊆ ball z ((D * h) / 2) := fun x hx ↦
      ball_subset_ball hrad (modified_radius_gt_neg_subset_ball z L h hx.1.1)
    refine (measureReal_mono hsub measure_ball_lt_top.ne).trans ?_
    rw [AnomalousScaling.TwoLevel.azDipole_volume_real_ball z (by positivity), mul_pow, hpow h]
    calc
      _ ≤ D ^ d * (h * s ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hs _) hh.le)
          (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD' |>.trans' (le_add_of_nonneg_right (by positivity)))
          (by positivity)
  let P := {x | -h < r x}
  let A := P ∩ B
  let t := 5 * h / (S + h)
  let T := translateSet z ((1 - t) • translateSet (-z) A)
  let B' := ball c ((s + 2 * D * h) / 2)
  have ht : 0 < t := by positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hB : B ⊆ B' := ball_subset_ball (by linarith [mul_nonneg hD hh.le])
  have hgA : G ⊆ A := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hA : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hG : MeasurableSet G := by
    have hr : Continuous r := by
      apply LipschitzWith.continuous (K := (1 / 4 : NNReal))
      exact LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_patchRadius_sub_le (cube z L) L x y).trans_eq (by norm_num; ring)
    exact ((isOpen_lt continuous_const hr).measurableSet.inter
      (isClosed_le hr continuous_const).measurableSet).inter measurableSet_ball
  have hT := modified_contract_subset z c L (s := s) hh hsmall rfl
  change T ⊆ {x | 4 * h < r x} ∩ B' at hT
  have hsub : T ⊆ (A \ G) ∪ (B' \ B) := by
    intro x hx
    obtain ⟨hr, hB'⟩ := hT hx
    change 4 * h < r x at hr
    by_cases hxB : x ∈ B
    · exact Or.inl ⟨⟨by change -h < r x; linarith only [hr, hh], hxB⟩, fun hxG ↦ hr.not_ge hxG.1.2⟩
    · exact Or.inr ⟨hB', hxB⟩
  have hvol : volume.real T ≤ volume.real A - volume.real G + volume.real (B' \ B) := by
    have hfin : volume ((A \ G) ∪ (B' \ B)) ≠ ⊤ :=
      measure_ne_top_of_subset (union_subset (fun x hx ↦ hB hx.1.2) sdiff_subset)
        measure_ball_lt_top.ne
    refine (measureReal_mono hsub hfin).trans ?_
    rw [← measureReal_sdiff hgA hG hA]
    exact measureReal_union_le _ _
  rw [show volume.real T = (1 - t) ^ d * volume.real A from
    modified_volume_contract z A (sub_nonneg.2 ht'.le)] at hvol
  have hbern := one_add_mul_le_pow (a := -t) (show (-2 : ℝ) ≤ -t by linarith) d
  rw [← sub_eq_add_neg] at hbern
  have hdefect : 1 - (1 - t) ^ d ≤ d * t := by linarith only [hbern]
  have hAvol : volume.real A ≤ s ^ d :=
    (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans_eq
      (AnomalousScaling.TwoLevel.azDipole_volume_real_ball c hs0)
  -- A large starting cube is bounded using the patch size in the contraction term.
  have hAsmall : volume.real A ≤ (D * S) ^ d := by
    have hb : (1 / 2 + 6 * Real.sqrt d) * S + 4 * Real.sqrt d * h ≤ D * S / 2 := by
      dsimp [D]
      nlinarith only [mul_le_mul_of_nonneg_left (show h ≤ S by linarith) (Real.sqrt_nonneg (d : ℝ)),
        mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hS.le, hS]
    refine (measureReal_mono (fun x hx ↦ ball_subset_ball hb
      (modified_radius_gt_neg_subset_ball z L h hx.1)) measure_ball_lt_top.ne).trans_eq ?_
    exact AnomalousScaling.TwoLevel.azDipole_volume_real_ball z (by positivity)
  have hcontribution : (d : ℝ) * t * volume.real A ≤
      (5 * d * max 1 (D ^ d)) * h * s ^ (d - 1) := by
    rcases le_total s S with hle | hle
    · have hts : t * s ≤ 5 * h := by
        calc
          _ ≤ t * (S + h) := mul_le_mul_of_nonneg_left (by linarith only [hle, hh]) ht.le
          _ = _ := div_mul_cancel₀ _ (by positivity)
      refine (mul_le_mul_of_nonneg_left hAvol (by positivity)).trans ?_
      rw [hpow s]
      calc
        _ = (t * s) * d * s ^ (d - 1) := by ring
        _ ≤ (5 * h) * d * s ^ (d - 1) := by gcongr
        _ ≤ _ := by
          calc
            _ = (5 * d * 1) * h * s ^ (d - 1) := by ring
            _ ≤ _ := by gcongr; exact le_max_left _ _
    · refine (mul_le_mul_of_nonneg_left hAsmall (by positivity)).trans ?_
      rw [mul_pow, hpow S]
      have hts : t * S ≤ 5 * h :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) ht.le).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      calc
        _ = (t * S) * d * D ^ d * S ^ (d - 1) := by ring
        _ ≤ (5 * h) * d * (max 1 (D ^ d)) * s ^ (d - 1) := by
          gcongr
          exact le_max_right _ _
        _ = _ := by ring
  have houter := modified_layer_ball_shell c hh hs hD
  have hvol' : volume.real G ≤ (1 - (1 - t) ^ d) * volume.real A +
      volume.real (B' \ B) := by linarith only [hvol]
  refine hvol'.trans ((add_le_add (mul_le_mul_of_nonneg_right hdefect
    ENNReal.toReal_nonneg) houter).trans ?_)
  change (d : ℝ) * t * volume.real A + D' * h * s ^ (d - 1) ≤ _
  refine (add_le_add hcontribution le_rfl).trans ?_
  calc
    _ = (5 * d * max 1 (D ^ d) + D') * h * s ^ (d - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pow_nonneg hD d]) hh.le) (by positivity)

end AnomalousScaling.LocalStability
