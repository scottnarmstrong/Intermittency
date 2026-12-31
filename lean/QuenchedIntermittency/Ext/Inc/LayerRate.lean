module

public import QuenchedIntermittency.Ext.Inc.Lower
public import QuenchedIntermittency.Ext.Inc.Upper
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The boundary-layer error in the lower increment bound

Use the coarse depth N + 1 - floor (δ N) and the fine depth N
(sections/06-zero.tex:40–44).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open IntermittentField IntermittentField.Dimension Filter Set
open scoped ENNReal Topology

namespace QuenchedIntermittency.Inc

private theorem qiinc_eventually_const_mul_exp_le (A : ℝ) {B a b : ℝ} (hB : 0 < B) (hab : a < b) :
    ∀ᶠ N : ℤ in atTop, A * (3 : ℝ) ^ ((N : ℝ) * a) ≤ B * (3 : ℝ) ^ ((N : ℝ) * b) := by
  have ht : Tendsto (fun N : ℤ ↦ (3 : ℝ) ^ ((N : ℝ) * (b - a))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_intCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab))
  filter_upwards [ht.eventually_ge_atTop (A / B)] with N hN
  have hh := (div_le_iff₀ hB).1 hN
  have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ (3 : ℝ) ^ ((N : ℝ) * a) by positivity)
  rwa [mul_right_comm, ← Real.rpow_add (by norm_num), show (N : ℝ) * (b - a) + N * a = N * b by ring,
    mul_comm _ B] at h

/-- At every small positive radius, both directional averages obey the lower power envelope
from the central-cube cell exponent. The cell exponent can be taken from any source giving
upper and lower cell moment bounds at that order. -/
theorem qiinc_averaged_lower_power (d : ℕ) (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u)
    {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hap : a < p / 2)
    (hcell : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℤ in atTop,
      let moment := cellAvg (cellIndex d (-N) (-2)) (fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p)
      (3 : ℝ) ^ ((N : ℝ) * (a - η)) ≤ moment ∧ moment ≤ (3 : ℝ) ^ ((N : ℝ) * (a + η))) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let I (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r.val • v) - u x| ^ p)
        r.val ^ (p - a + ε) ≤ ∫ v : USphere d, I (WithLp.ofLp v.1) ∂sphereProb d ∧
        r.val ^ (p - a + ε) ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, I (Pi.single i 1) := by
  intro ε hε
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  let e := min ε (a / 2)
  have he : 0 < e := lt_min hε (half_pos ha)
  have hea : e < a := (min_le_right _ _).trans_lt (by linarith)
  let δ := min (1 / 2) (e / (4 * a))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδe : δ * a ≤ e / 4 := by
    have := (le_div_iff₀ (show 0 < 4 * a by positivity)).1 (min_le_right (1 / 2) (e / (4 * a)))
    linarith
  let η := min (e / 4) (δ * (p - 1 - a) / 4)
  have hgap : 0 < p - 1 - a := by linarith
  have hη : 0 < η := lt_min (by positivity) (div_pos (mul_pos hδ hgap) (by norm_num))
  have hηe : η ≤ e / 4 := min_le_left _ _
  have hηgap : η ≤ δ * (p - 1 - a) / 4 := min_le_right _ _
  have hηa : 0 < a - η := by linarith
  let L := (1 - δ) * (a - η)
  let B := a + η - δ * (p - 1)
  have hEL : a - e < L := by
    dsimp [L]
    nlinarith only [hδe, hηe, he, mul_pos hδ hη]
  have hBL : B < L := by
    dsimp [B, L]
    nlinarith only [hηgap, mul_pos hδ hgap, mul_pos hδ hη]
  have hbp : (a + η) / p < 1 := (div_lt_one hp0).2 (by linarith)
  obtain ⟨T, hT, hTail⟩ := qiinc_triadic_tail_le hbp
  obtain ⟨C, hC, hLower⟩ := qiinc_averaged_lower_comparison d hd
  obtain ⟨c, hc, hLower⟩ := hLower hp
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcell η hη)
  have hEsmall := qiinc_eventually_const_mul_exp_le ((C * T) ^ p * 3 ^ (2 * (p - 1)))
    (B := c / (2 * (2 : ℝ) ^ p)) (by positivity) hBL
  have hRsmall := qiinc_eventually_const_mul_exp_le (3 ^ (a - e))
    (B := c / (2 * (2 : ℝ) ^ p)) (by positivity) hEL
  let k (N : ℤ) := ⌊δ * (N : ℝ)⌋
  have hkTop : Tendsto k atTop atTop :=
    tendsto_floor_atTop.comp (tendsto_intCast_atTop_atTop.atTop_mul_const hδ |>.congr
      fun _ ↦ mul_comm _ _)
  apply qiinc_eventually_of_triadic
  filter_upwards [eventually_ge_atTop (max 4 (2 * max K 0 + 4)), hkTop.eventually_ge_atTop 3,
    hEsmall, hRsmall] with N hN hkN hEn hRn r hr hr'
  let n := -N - 1
  let j := N + 1 - k N
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (show 0 ≤ N by omega)
  have hkhi : (k N : ℝ) ≤ δ * N := Int.floor_le _
  have hklo : δ * (N : ℝ) < k N + 1 := Int.lt_floor_add_one _
  have hkHalf : (k N : ℝ) ≤ N / 2 :=
    hkhi.trans (by linarith only [mul_le_mul_of_nonneg_right hδ2 hN0])
  have hjHalf : (N : ℝ) / 2 ≤ j := by
    dsimp [j]
    push_cast
    linarith
  have hjK : K ≤ j := by
    have hN' : (2 * (max K 0 : ℤ) + 4 : ℤ) ≤ N := by omega
    have hk' : (K : ℝ) ≤ max (K : ℝ) 0 := le_max_left _ _
    have hN'' : 2 * max (K : ℝ) 0 + 4 ≤ (N : ℝ) := by exact_mod_cast hN'
    exact_mod_cast (show (K : ℝ) ≤ j by linarith)
  have hj2 : 2 ≤ j := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    exact_mod_cast (show (2 : ℝ) ≤ j by linarith)
  have hscale : n + k N = -j := by dsimp [n, j]; omega
  have hcoarse : (3 : ℝ) ^ ((N : ℝ) * L) ≤ cellAvg (cellIndex d (n + k N) (-2))
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (n + k N) y) (n + k N) u) ^ p) := by
    rw [hscale]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (hK j hjK).1
    have hjlo : (1 - δ) * (N : ℝ) ≤ j := by
      dsimp [j]; push_cast; linarith
    have := mul_le_mul_of_nonneg_right hjlo hηa.le
    dsimp [L]
    simpa only [mul_left_comm (N : ℝ) (1 - δ), ← mul_assoc] using this
  let f (s : ℕ) := (cellAvg (cellIndex d (-N - s) (-2)) (fun y ↦
    vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p)) ^ (1 / p)
  have hf (s : ℕ) : f s ≤ (3 : ℝ) ^ (((N : ℝ) + s) * ((a + η) / p)) := by
    have hs := (hK (N + s) (by omega)).2
    rw [neg_add, ← sub_eq_add_neg, Int.cast_add, Int.cast_natCast] at hs
    have hnn : 0 ≤ cellAvg (cellIndex d (-N - s) (-2)) (fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N - s) y) (-N - s) u) ^ p) :=
      div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
    apply (Real.rpow_le_rpow hnn hs (by positivity : 0 ≤ 1 / p)).trans_eq
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  let E := (C * T) * (3 : ℝ) ^ ((N : ℝ) * ((a + η) / p) - ((k N : ℝ) - 1) * (1 - 1 / p))
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hSeries : (∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)) * f s)) ≤
      ENNReal.ofReal (T * (3 : ℝ) ^ ((N : ℝ) * ((a + η) / p))) := by
    refine le_trans (ENNReal.tsum_le_tsum fun s ↦ ENNReal.ofReal_le_ofReal ?_) (hTail N f hf)
    have hf0 : 0 ≤ f s := Real.rpow_nonneg
      (div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)) _
    have hnon : 0 ≤ (3 : ℝ) ^ (-(s : ℤ)) * f s := mul_nonneg (by positivity) hf0
    rw [mul_assoc]
    exact le_mul_of_one_le_left hnon (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hns : n + 1 = -N := by dsimp [n]; omega
  have hrup : r.val < (3 : ℝ) ^ (n + 1) := hns ▸ hr'
  have hEn' : E ^ p ≤ c / (2 * (2 : ℝ) ^ p) * (3 : ℝ) ^ ((N : ℝ) * L) := by
    apply le_trans _ hEn
    dsimp [E]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
    have hklo' : δ * (N : ℝ) - 2 ≤ (k N : ℝ) - 1 := by linarith
    have hkerr := mul_le_mul_of_nonneg_right hklo' (show 0 ≤ p - 1 by linarith)
    have heq : ((N : ℝ) * ((a + η) / p) - ((k N : ℝ) - 1) * (1 - 1 / p)) * p =
        N * (a + η) - ((k N : ℝ) - 1) * (p - 1) := by field_simp
    rw [heq]
    dsimp [B]
    linarith only [hkerr]
  have hR' : r.val ^ (-(a - e)) ≤ c / (2 * (2 : ℝ) ^ p) * (3 : ℝ) ^ ((N : ℝ) * L) := by
    refine le_trans ?_ hRn
    have hh := Real.rpow_le_rpow_of_nonpos (zpow_pos (by norm_num : (0 : ℝ) < 3) (-N - 1)) hr
      (show -(a - e) ≤ 0 by linarith)
    refine hh.trans_eq ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    push_cast
    congr 1
    ring
  obtain ⟨_, hσ, haxes⟩ := hLower hu n (k N) hkN (by omega) hr hrup hE0 (by
    rw [hns]
    change ENNReal.ofReal _ * (∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)) * f s)) ≤ _
    refine (mul_le_mul' le_rfl hSeries).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [E]
    rw [show (N : ℝ) * ((a + η) / p) - ((k N : ℝ) - 1) * (1 - 1 / p) =
      -((k N : ℝ) - 1) * (1 - 1 / p) + (N : ℝ) * ((a + η) / p) by ring,
      Real.rpow_add (by norm_num)]
    ring)
  have solve {I : ℝ} (hI : c * (3 : ℝ) ^ ((N : ℝ) * L) ≤ 2 ^ p * (r.val ^ (-p) * I + E ^ p)) :
      r.val ^ (p - a + ε) ≤ I := by
    have h₂ : (0 : ℝ) < 2 ^ p := by positivity
    have hR : r.val ^ (-(a - e)) ≤ r.val ^ (-p) * I := by
      have hh : c * (3 : ℝ) ^ ((N : ℝ) * L) / (2 : ℝ) ^ p ≤ r.val ^ (-p) * I + E ^ p :=
        (div_le_iff₀ h₂).2 (by rwa [mul_comm (r.val ^ (-p) * I + E ^ p)])
      have hh' : c * (3 : ℝ) ^ ((N : ℝ) * L) / (2 : ℝ) ^ p =
          2 * (c / (2 * (2 : ℝ) ^ p) * (3 : ℝ) ^ ((N : ℝ) * L)) := by field_simp
      rw [hh'] at hh
      linarith only [hR', hEn', hh]
    have hr0 := r.property.1
    have hrr : r.val < 1 := hr'.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    have hεe : e ≤ ε := min_le_left _ _
    refine (Real.rpow_le_rpow_of_exponent_ge hr0 hrr.le (show p - a + e ≤ p - a + ε by linarith)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hr0.le p)
    rw [← Real.rpow_add hr0, mul_right_comm, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero,
      one_mul, show -(a - e) + p = p - a + e by ring] at hh
    exact hh
  exact ⟨solve ((mul_le_mul_of_nonneg_left hcoarse hc.le).trans hσ),
    solve ((mul_le_mul_of_nonneg_left hcoarse hc.le).trans haxes)⟩

end QuenchedIntermittency.Inc
