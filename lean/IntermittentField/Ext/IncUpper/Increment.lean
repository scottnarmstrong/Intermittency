module

public import IntermittentField.Exponents.Projections.Face
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
import IntermittentField.Ext.IncUpper.Cover
import IntermittentField.Ext.IncUpper.Lp
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Descent.Point
import AnomalousScaling.Model.CellPartition.Basic
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Diff
import IntermittentField.Inviscid.MeasureExists.Approx
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The upper bound for increments (Lemma 11.6)

The rounded chains at both endpoints and their common enlarged cube bound
the pointwise increment. Minkowski and the cell-overlap estimate yield the
normalized spatial norm. Regrouping the two depths produces the weight (s+1).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

private theorem incUpper_tsum_depths (b : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, ∑' j : ℕ, b (i + j)) = ∑' s : ℕ, ((s + 1 : ℕ) : ℝ≥0∞) * b s := by
  rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  rw [ENNReal.summable.tsum_sigma' (fun _ ↦ ENNReal.summable)]
  refine tsum_congr fun s ↦ ?_
  rw [tsum_fintype]
  calc
    _ = ∑ _ : Finset.HasAntidiagonal.antidiagonal s, b s := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change b (j.val.1 + j.val.2) = b s
      rw [Finset.HasAntidiagonal.mem_antidiagonal.1 j.property]
    _ = _ := by simp [nsmul_eq_mul]

private theorem incUpper_increment_eLpNorm {d : ℕ} {u : Vec d → ℝ} (hu : Continuous u)
    (w : Vec d) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun x ↦ ENNReal.ofReal |u (x + w) - u x|) (ENNReal.ofReal p)
      (ENNReal.ofReal ((3 : ℝ) ^ (2 * d)) • volume.restrict (cube (0 : Vec d) (-2))) =
    ENNReal.ofReal ((volumeAverage (cube 0 (-2)) fun x ↦ |u (x + w) - u x| ^ p) ^ (1 / p)) := by
  let A := cube (0 : Vec d) (-2)
  let a := (3 : ℝ) ^ (2 * d)
  let Δ (x : Vec d) := ENNReal.ofReal |u (x + w) - u x|
  have hmΔ : Measurable Δ := ((hu.measurable.comp (measurable_id.add_const _)).sub hu.measurable).abs.ennreal_ofReal
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have ha : a = (volume A).toReal⁻¹ := by
    dsimp only [a, A]
    rw [TwoLevel.chain_volume_cube]
    rw [← zpow_natCast (3 : ℝ) (2 * d), ← zpow_natCast ((3 : ℝ) ^ (-2 : ℤ)) d,
      ← zpow_mul, ← zpow_neg]
    congr 1
    push_cast
    ring
  let f (x : Vec d) := |u (x + w) - u x| ^ p
  have hf0 (x : Vec d) : 0 ≤ f x := Real.rpow_nonneg (abs_nonneg _) _
  have hfi : IntegrableOn f A volume := integrableOn_cube
    ((Real.continuous_rpow_const hp0.le).comp ((hu.comp (by fun_prop)).sub hu).abs)
  have hpow (x : Vec d) : ‖Δ x‖ₑ ^ p = ENNReal.ofReal (f x) := by
    simp only [enorm_eq_self, Δ, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rfl
  change eLpNorm Δ (ENNReal.ofReal p) (ENNReal.ofReal a • volume.restrict A) =
    ENNReal.ofReal (volumeAverage A f ^ (1 / p))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hmΔ.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp_rw [hpow]
  rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hfi
    (Filter.Eventually.of_forall hf0), ← ENNReal.ofReal_mul (by positivity : 0 ≤ a),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (integral_nonneg hf0)) (by positivity),
    ha, ← volumeAverage]

private theorem incUpper_continuous (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ), Continuous u → ∀ {n : ℤ}, n ≤ -4 →
      ∀ w : Vec d, ‖w‖ < (3 : ℝ) ^ n → ∀ p : ℝ, 2 ≤ p →
      ENNReal.ofReal ((volumeAverage (cube 0 (-2)) fun x ↦ |u (x + w) - u x| ^ p) ^ (1 / p)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ n) * ∑' s : ℕ,
          ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ)) *
            (cellAvg (cellIndex d (n - s) (-1)) fun y ↦
              Book.Ch02.vecNorm (cubeFaceGrad (latticePt (n - s) y) (n - s) u) ^ p) ^ (1 / p)) := by
  obtain ⟨C, hC, hosc⟩ := incUpper_eLpNorm_oscillation d
  let K := Real.sqrt ((3 : ℝ) ^ d)
  refine ⟨K * (8 * C), by dsimp [K]; positivity, fun u hu n hn w hw p hp ↦ ?_⟩
  let A := cube (0 : Vec d) (-2)
  let B := cube (0 : Vec d) (-1)
  let a := (3 : ℝ) ^ (2 * d)
  let μ : Measure (Vec d) := ENNReal.ofReal a • volume.restrict A
  let T (x : Vec d) := x + w
  let ν := μ.map T
  let q := ENNReal.ofReal p
  let Mscale (k : ℤ) := cellAvg (cellIndex d k (-1)) fun y ↦
    Book.Ch02.vecNorm (cubeFaceGrad (latticePt k y) k u) ^ p
  let M (s : ℕ) := Mscale (n - s)
  let b (s : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)) * M s ^ (1 / p))
  let S := ∑' s : ℕ, ((s + 1 : ℕ) : ℝ≥0∞) * b s
  let O (k : ℤ) (j : ℕ) (x : Vec d) := ENNReal.ofReal (normalizedL2On
    (cube (latticePt k (cellOf k x)) (k + j))
    (fun y ↦ u y - volumeAverage (cube (latticePt k (cellOf k x)) (k + j)) u))
  have hq : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_two.trans hp)
  have hmO (k : ℤ) (j : ℕ) : Measurable (O k j) :=
    (Measurable.of_discrete : Measurable (fun z : Fin d → ℤ ↦ ENNReal.ofReal (normalizedL2On
      (cube (latticePt k z) (k + j))
      (fun y ↦ u y - volumeAverage (cube (latticePt k z) (k + j)) u)))).comp (gnsplit_measurable_cellOf k)
  have hT : Measurable T := measurable_id.add_const _
  have hμ : μ ≤ ENNReal.ofReal a • volume := smul_le_smul_left (ENNReal.ofReal a) Measure.restrict_le_self
  have hν : ν ≤ ENNReal.ofReal a • volume := by
    refine (Measure.map_mono hμ hT).trans_eq ?_
    rw [Measure.map_smul _ hT.aemeasurable, (measurePreserving_add_right volume w).map_eq]
  have hA : ∀ᵐ x ∂μ, x ∈ A :=
    Measure.ae_smul_measure (ae_restrict_mem ((cube_isDomain (0 : Vec d) (-2)).1.measurableSet)) _
  have hshift : ∀ x ∈ A, T x ∈ B := by
    intro x hx
    change x ∈ cube (0 : Vec d) (-2) at hx
    change T x ∈ cube (0 : Vec d) (-1)
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at hx ⊢
    have hn' := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
    norm_num at hn' hx ⊢
    exact (norm_add_le _ _).trans_lt (by linarith only [hn', hx, hw])
  have hB : ∀ᵐ x ∂μ, x ∈ B :=
    hA.mono fun _ hx ↦ TwoLevel.chainA_cube_subset _ (by norm_num) hx
  have hB' : ∀ᵐ x ∂ν, x ∈ B :=
    (ae_map_iff hT.aemeasurable ((cube_isDomain (0 : Vec d) (-1)).1.measurableSet)).2
      (hA.mono hshift)
  have hS (i : ℕ) :
      ENNReal.ofReal (C * (3 : ℝ) ^ (n - i)) * (∑' j : ℕ,
        ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ)) * Mscale (n - i - j) ^ (1 / p))) =
        ENNReal.ofReal (C * (3 : ℝ) ^ n) * ∑' j : ℕ, b (i + j) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [b, M]
    rw [show n - (i : ℤ) - j = n - (↑(i + j) : ℤ) by push_cast; ring]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hz : (3 : ℝ) ^ (n - i) * 3 ^ (-(j : ℤ)) = 3 ^ n * 3 ^ (-(↑(i + j) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1
      push_cast
      ring
    calc
      _ = C * ((3 : ℝ) ^ (n - i) * 3 ^ (-(j : ℤ))) * M (i + j) ^ (1 / p) := by ring
      _ = _ := by rw [hz]; ring
  let G (x : Vec d) := ∑' i : ℕ, O (n - i) 0 x
  have hmG : Measurable G := Measurable.tsum fun i ↦ hmO _ _
  have hchain {ρ : Measure (Vec d)} (hρ : ρ ≤ ENNReal.ofReal a • volume)
      (hρB : ∀ᵐ x ∂ρ, x ∈ B) :
      eLpNorm G q ρ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n) * S := by
    refine (TwoLevel.windowAB_eLpNorm_tsum_le (μ := ρ) (fun i : ℕ ↦ hmO (n - i) 0) hq
      ENNReal.ofReal_ne_top).trans ?_
    dsimp only [S]
    rw [← incUpper_tsum_depths, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    have hni : n - (i : ℤ) ≤ -1 := by omega
    have hc : ∀ᵐ x ∂ρ, cube (latticePt (n - i) (cellOf (n - i) x)) (n - i + (0 : ℕ)) ⊆ B :=
      hρB.mono fun x hx ↦ by
        simp only [Nat.cast_zero, add_zero]
        simpa [latticePt] using
          (cube_cellPartition hni (0 : Vec d)).2.1 _ (gndesc_cellOf_mem hni hx)
    have h := hosc u hu p hp hρ _ hni 0 (by omega) hc
    simp only [Nat.cast_zero, add_zero] at h
    simpa only [O, Nat.cast_zero, add_zero, q] using h.trans_eq (hS i)
  have hchain' : eLpNorm (G ∘ T) q μ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n) * S := by
    rw [← eLpNorm_map_measure hmG.aestronglyMeasurable hT.aemeasurable]
    exact hchain hν hB'
  have hcover : ∀ᵐ x ∂μ, cube (latticePt n (cellOf n x)) (n + (1 : ℕ)) ⊆ B :=
    hA.mono fun x hx ↦ (incUpper_shift_cover hn hx hw).2.2
  have hb : (∑' j, b j) ≤ S := ENNReal.tsum_le_tsum fun j ↦
    le_mul_of_one_le_left' (by exact_mod_cast (show 1 ≤ j + 1 by omega))
  have hmid : eLpNorm (O n 1) q μ ≤ 3 * (ENNReal.ofReal (C * (3 : ℝ) ^ n) * S) := by
    have h := hosc u hu p hp hμ n (by omega) 1 le_rfl hcover
    change eLpNorm (O n 1) q μ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (n + 1)) * ∑' j, b j at h
    refine h.trans ((mul_le_mul' le_rfl hb).trans_eq ?_)
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), ← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat, mul_comm _ (3 : ℝ≥0∞), mul_assoc]
  let Δ (x : Vec d) := ENNReal.ofReal |u (T x) - u x|
  have hmΔ : Measurable Δ := ((hu.measurable.comp hT).sub hu.measurable).abs.ennreal_ofReal
  let H : Vec d → ℝ≥0∞ := G + (G ∘ T) + fun x ↦ 2 * O n 1 x
  have hpt : ∀ᵐ x ∂μ, ‖Δ x‖ₑ ≤ ENNReal.ofReal K * ‖H x‖ₑ := hA.mono fun x hx ↦ by
    simpa only [enorm_eq_self, Δ, H, G, T, O, K, Pi.add_apply, Nat.cast_zero, add_zero, Nat.cast_one,
      Function.comp_apply] using incUpper_increment_le_oscillations hu hn hx hw
  have h2 : eLpNorm (fun x ↦ 2 * O n 1 x) q μ ≤ 2 * eLpNorm (O n 1) q μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (measurable_const.mul (hmO _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp only [enorm_eq_self, le_refl])
  have hnorm : eLpNorm Δ q μ ≤ ENNReal.ofReal ((K * (8 * C)) * (3 : ℝ) ^ n) * S := calc
    _ ≤ ENNReal.ofReal K * eLpNorm H q μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hmΔ.aestronglyMeasurable hpt
    _ ≤ ENNReal.ofReal K * ((eLpNorm G q μ + eLpNorm (G ∘ T) q μ) +
        2 * eLpNorm (O n 1) q μ) := mul_le_mul' le_rfl
      ((eLpNorm_add_le hq).trans (add_le_add (eLpNorm_add_le hq) h2))
    _ ≤ ENNReal.ofReal K * ((ENNReal.ofReal (C * (3 : ℝ) ^ n) * S +
          ENNReal.ofReal (C * (3 : ℝ) ^ n) * S) +
        2 * (3 * (ENNReal.ofReal (C * (3 : ℝ) ^ n) * S))) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add (hchain hμ hB) hchain') (mul_le_mul' le_rfl hmid))
    _ = _ := by
      have h8 : (2 : ℝ≥0∞) + 2 * 3 = 8 := by norm_num
      rw [← two_mul, ← mul_assoc (2 : ℝ≥0∞) 3, ← add_mul, h8,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (show 0 ≤ K from Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
  have hread : eLpNorm Δ q μ =
      ENNReal.ofReal ((volumeAverage A fun x ↦ |u (x + w) - u x| ^ p) ^ (1 / p)) :=
    incUpper_increment_eLpNorm hu w hp
  rw [hread] at hnorm
  refine hnorm.trans_eq ?_
  congr 1
  refine tsum_congr fun s ↦ ?_
  change ((s + 1 : ℕ) : ℝ≥0∞) * b s =
    ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ)) * M s ^ (1 / p))
  dsimp only [b]
  rw [← ENNReal.ofReal_natCast (s + 1), ← ENNReal.ofReal_mul (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc]

/-- Lemma 11.6 of *The intermittent field*, the upper increment bound by weighted face-gradient
moments. -/
theorem increment_le_faceGrad_lib (d : ℕ) (_hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, ContinuousOn u (closure (cube 0 0)) →
      ∀ N : ℤ, 4 ≤ N → ∀ r : ℝ, (3 : ℝ) ^ (-N - 1) ≤ r → r < (3 : ℝ) ^ (-N) →
      ∀ v : Vec d, Book.Ch02.vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
        ENNReal.ofReal ((volumeAverage (cube 0 (-2)) fun x ↦ |u (x + r • v) - u x| ^ p) ^ (1 / p)) ≤
          ENNReal.ofReal (C * r) * ∑' s : ℕ, ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ)) *
            (cellAvg (cellIndex d (-N - s) (-1)) fun y ↦
              Book.Ch02.vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p) ^ (1 / p)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := incUpper_continuous d
  refine ⟨3 * C, by positivity, fun u hu N hN r hr hr' v hv p hp ↦ ?_⟩
  have hu' := hu
  rw [Dimension.closure_cube_eq] at hu'
  norm_num at hu'
  obtain ⟨U, hU, hEq⟩ := ivmex_extend hu'
  have hOn : Set.EqOn U u (closure (cube (0 : Vec d) 0)) := by
    rw [Dimension.closure_cube_eq]
    norm_num
    exact hEq
  have hr0 : 0 < r := (zpow_pos (by norm_num) _).trans_le hr
  have hw : ‖r • v‖ < (3 : ℝ) ^ (-N) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hv' := AnomalousScaling.norm_le_vecNorm v
    rw [hv] at hv'
    exact (mul_le_of_le_one_right hr0.le hv').trans_lt hr'
  have hincr : volumeAverage (cube (0 : Vec d) (-2)) (fun x ↦ |U (x + r • v) - U x| ^ p) =
      volumeAverage (cube (0 : Vec d) (-2)) (fun x ↦ |u (x + r • v) - u x| ^ p) := by
    unfold volumeAverage
    congr 1
    refine setIntegral_congr_fun ((cube_isDomain (0 : Vec d) (-2)).1.measurableSet) fun x hx ↦ ?_
    have h1 : x ∈ cube (0 : Vec d) 0 := TwoLevel.chainA_cube_subset _ (by norm_num) hx
    have h2 : x + r • v ∈ cube (0 : Vec d) 0 := by
      rw [mem_cube_iff_norm_sub_lt, sub_zero] at hx ⊢
      have hh := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show -N ≤ -4 by omega)
      have hsmall := hw.trans_le hh
      norm_num at hsmall hx ⊢
      exact (norm_add_le _ _).trans_lt (by linarith only [hx, hsmall])
    rw [hOn (subset_closure h1), hOn (subset_closure h2)]
  have hface (s : ℕ) (y : cellIndex d (-N - s) (-1)) :
      cubeFaceGrad (latticePt (-N - s) y) (-N - s) U =
        cubeFaceGrad (latticePt (-N - s) y) (-N - s) u := by
    let k := -N - (s : ℤ)
    let c : Vec d := latticePt k y.val
    have hsub₁ : cube c k ⊆ cube (0 : Vec d) (-1) := by
      simpa [c, latticePt] using (cube_cellPartition (by omega : k ≤ -1) (0 : Vec d)).2.1 _ y.property
    have hsub : cube c k ⊆ cube (0 : Vec d) 0 :=
      hsub₁.trans (TwoLevel.chainA_cube_subset _ (by norm_num))
    have hfaceAvg (a : Fin d) (t : ℝ)
        (ht : t ∈ Set.Icc (c a - (3 : ℝ) ^ k / 2) (c a + (3 : ℝ) ^ k / 2)) :
        cubeFaceAvg c k a t U = cubeFaceAvg c k a t u := by
      unfold cubeFaceAvg volumeAverage
      congr 1
      exact setIntegral_congr_fun (cube_isDomain c k).1.measurableSet fun x hx ↦
        hOn (ivcells_update_mem_closure hsub a x hx t ht)
    funext a
    have hk : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) _
    change ((3 : ℝ) ^ k)⁻¹ * (cubeFaceAvg c k a _ U - cubeFaceAvg c k a _ U) =
      ((3 : ℝ) ^ k)⁻¹ * (cubeFaceAvg c k a _ u - cubeFaceAvg c k a _ u)
    rw [hfaceAvg a _ ⟨by linarith, le_rfl⟩, hfaceAvg a _ ⟨le_rfl, by linarith⟩]
  have hbound := h U hU (n := -N) (by omega) (r • v) hw p hp
  rw [hincr] at hbound
  simp_rw [hface] at hbound
  refine hbound.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have he : (3 : ℝ) ^ (-N) = 3 * (3 : ℝ) ^ (-N - 1) := by
    rw [← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hr hC.le]

end IntermittentField
