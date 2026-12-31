module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace

/-!
# The cells of a shell

AZ §13 (`sections/13-first-order.tex:51-64`): the cubes `Q̃_l(U)` of scale `l` in `U` with
centres in `x_U + 3^{l-1}ℤ^d`, the amplitude of a forcing at a shell, the scale `k^+`, the
neighbourhood `U^{[k]}` and the three oscillation quantities `B^0_φ(U)`, `B_φ(U)`, `B̄_φ`.

The scalar seminorm `𝔥_s(φ;Q)` is `fracSeminorm` of the field `φ e₀`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-! ### The cubes `Q̃_l(U)` -/

/-- A cube `c + □_l` lies in `x + □_t` when the centres are close enough. -/
theorem foCube_subset_cube {c x : Vec d} {l t : ℤ}
    (h : ‖c - x‖ + (3 : ℝ) ^ l / 2 ≤ (3 : ℝ) ^ t / 2) : cube c l ⊆ cube x t := fun y hy ↦ by
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  have h' := norm_sub_le_norm_sub_add_norm_sub y c x
  linarith only [h, h', hy]

/-- The points of a box of integers of side `L` with real endpoints: at most `L^d`. -/
theorem fo_finite_ncard_intBox (a : Fin d → ℝ) (L : ℕ) :
    {w : Fin d → ℤ | ∀ i, a i < w i ∧ (w i : ℝ) < a i + L}.Finite ∧
      {w : Fin d → ℤ | ∀ i, a i < w i ∧ (w i : ℝ) < a i + L}.ncard ≤ L ^ d := by
  set S := Fintype.piFinset fun i ↦ Finset.Ioc ⌊a i⌋ (⌊a i⌋ + L) with hS
  have hsub : {w : Fin d → ℤ | ∀ i, a i < w i ∧ (w i : ℝ) < a i + L} ⊆ ↑S := by
    intro w hw
    rw [hS, Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ioc, Int.floor_lt]
    refine ⟨(hw i).1, ?_⟩
    have h : (w i : ℝ) - L < ((⌊a i⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith only [(hw i).2, Int.lt_floor_add_one (a i)]
    have h' : w i - (L : ℤ) < ⌊a i⌋ + 1 := by exact_mod_cast h
    lia
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans_eq ?_⟩
  rw [Set.ncard_coe_finset, hS, Fintype.card_piFinset]
  simp

/-- The index set of `Q̃_l(U)` for a cube `U = x + □_t`: the `z` with
`x + 3^{l-1}z + □_l ⊆ U` (`13:51`); it does not depend on `x`. -/
@[expose] def foCentres (d : ℕ) (l t : ℤ) : Set (Fin d → ℤ) :=
  {z | cube (latticePt (l - 1) z) l ⊆ cube (0 : Vec d) t}

/-- The cubes of `Q̃_l(U)` lie in `U`. -/
theorem foCentres_cube_subset {l t : ℤ} {z : Fin d → ℤ} (hz : z ∈ foCentres d l t)
    (x : Vec d) : cube (x + latticePt (l - 1) z) l ⊆ cube x t := fun y hy ↦ by
  have h : y - x ∈ cube (latticePt (l - 1) z) l := by
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    rwa [sub_sub]
  have h' := hz h
  rw [mem_cube_iff_norm_sub_lt] at h' ⊢
  rwa [sub_zero] at h'

theorem foCentres_subset_cellIndex (l t : ℤ) : foCentres d l t ⊆ cellIndex d (l - 1) t := by
  intro z hz
  have h : latticePt (l - 1) z ∈ cube (latticePt (l - 1) z) l := by
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    exact div_pos (zpow_pos three_pos _) two_pos
  have h' := hz h
  rw [cube_zero_eq] at h'
  exact h'

theorem finite_foCentres {l t : ℤ} (h : l ≤ t) : (foCentres d l t).Finite :=
  (finite_cellIndex_of_le (by lia)).subset (foCentres_subset_cellIndex l t)

/-- **`13:51`**: `Q̃_l(U)` contains `𝒬_l(U)`, the cube of index `z` being that of index `3z`. -/
theorem three_smul_mem_foCentres {l t : ℤ} (h : l ≤ t) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d l t) :
    (3 : ℤ) • z ∈ foCentres d l t ∧ latticePt (l - 1) ((3 : ℤ) • z) = latticePt l z := by
  have heq : latticePt (l - 1) ((3 : ℤ) • z) = latticePt l z := by
    funext i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    rw [← mul_assoc, ← zpow_add_one₀ (three_ne_zero' ℝ), sub_add_cancel]
  refine ⟨?_, heq⟩
  have hn : t - ((t - l).toNat : ℤ) = l := by lia
  have hsub := rotCube_subcube_subset (1 : Mat d) (0 : Vec d) (l := t) (n := (t - l).toNat)
    (z := z) (by rwa [hn])
  rw [hn, compare_rotCube_one, compare_rotCube_one, zero_add] at hsub
  change cube (latticePt (l - 1) ((3 : ℤ) • z)) l ⊆ cube 0 t
  rw [heq]
  exact hsub

/-- **`13:158`**: `Q̃_l(U)` has at most `3^d` times as many cubes as `𝒬_l(U)`. -/
theorem ncard_foCentres_le {l t : ℤ} (h : l ≤ t) :
    (foCentres d l t).ncard ≤ 3 ^ d * (cellIndex d l t).ncard := by
  refine (Set.ncard_le_ncard (foCentres_subset_cellIndex l t)
    (finite_cellIndex_of_le (by lia))).trans_eq ?_
  have hdepth : ∀ k : ℤ, k ≤ t → (cellIndex d k t).ncard =
      (descendantsAtDepth (originCube d t) (t - k).toNat).card := fun k hk ↦ by
    rw [ncard_cellIndex_eq hk, descendantsAtScale_eq_descendantsAtDepth (originCube d t)
      (by exact hk)]
    rfl
  rw [hdepth _ h, hdepth _ (by lia), show (t - (l - 1)).toNat = (t - l).toNat + 1 by lia,
    descendantsAtDepth_card_succ, mul_comm]

/-- **`13:51`**: a point lies in at most `3^d` cubes of `Q̃_l(U)`. -/
theorem ncard_foCentres_mem_le (x p : Vec d) (l t : ℤ) :
    {z | z ∈ foCentres d l t ∧ p ∈ cube (x + latticePt (l - 1) z) l}.ncard ≤ 3 ^ d := by
  set h : ℝ := (3 : ℝ) ^ (l - 1) with hh
  have h0 : 0 < h := zpow_pos three_pos _
  have h3 : (3 : ℝ) ^ l = 3 * h := by
    rw [hh, mul_comm, ← zpow_add_one₀ (three_ne_zero' ℝ), sub_add_cancel]
  have hbox := fo_finite_ncard_intBox (fun i ↦ (p i - x i) / h - 3 / 2) 3
  refine (Set.ncard_le_ncard ?_ hbox.1).trans hbox.2
  intro z hz i
  have hp := (norm_le_pi_norm (p - (x + latticePt (l - 1) z)) i).trans_lt
    (mem_cube_iff_norm_sub_lt.1 hz.2)
  simp only [Pi.sub_apply, Pi.add_apply, latticePt, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, ← hh, h3, abs_lt] at hp
  have e : (p i - x i) / h * h = p i - x i := div_mul_cancel₀ _ h0.ne'
  constructor
  · refine lt_of_mul_lt_mul_right ?_ h0.le
    linear_combination hp.2 + e
  · refine lt_of_mul_lt_mul_right ?_ h0.le
    push_cast
    linear_combination hp.1 - e

/-- **`13:51`**: a set of diameter at most `3^{l-1}` in `U` lies in one cube of `Q̃_l(U)`. -/
theorem exists_foCentres_superset {x : Vec d} {l t : ℤ} (hlt : l ≤ t) {S : Set (Vec d)}
    (hS : S ⊆ cube x t) (hdiam : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ ≤ (3 : ℝ) ^ (l - 1)) :
    ∃ z ∈ foCentres d l t, S ⊆ cube (x + latticePt (l - 1) z) l := by
  set h : ℝ := (3 : ℝ) ^ (l - 1) with hh
  have h0 : 0 < h := zpow_pos three_pos _
  have h3 : (3 : ℝ) ^ l = 3 * h := by
    rw [hh, mul_comm, ← zpow_add_one₀ (three_ne_zero' ℝ), sub_add_cancel]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, 2 * N + 3 = (3 : ℤ) ^ ((t - l).toNat + 1) := by
    obtain ⟨M, hM⟩ : Odd ((3 : ℤ) ^ ((t - l).toNat + 1)) := Odd.pow (by decide)
    exact ⟨M - 1, by lia⟩
  have hN0 : 0 ≤ N := by
    have : (3 : ℤ) ≤ 3 ^ ((t - l).toNat + 1) := le_self_pow₀ (by norm_num) (by lia)
    lia
  have ht : (3 : ℝ) ^ t = h * (2 * N + 3) := by
    have hcast : (2 * (N : ℝ) + 3) = (3 : ℝ) ^ ((t - l).toNat + 1) := by exact_mod_cast hN
    rw [hcast, hh, ← zpow_natCast (3 : ℝ), ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    lia
  -- the midpoint of each coordinate of `S`
  have hmid : ∀ i, ∃ m : ℝ, ∀ p ∈ S, |p i - x i - m| ≤ h / 2 := by
    intro i
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨0, fun p hp ↦ hp.elim⟩
    set A := (fun p : Vec d ↦ p i - x i) '' S with hA
    have hne : A.Nonempty := ⟨_, Set.mem_image_of_mem _ hp₀⟩
    have hpq : ∀ a ∈ A, ∀ b ∈ A, a - b ≤ h := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      have h1 := (norm_le_pi_norm (p - q) i).trans (hdiam p hp q hq)
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      simpa only [sub_sub_sub_cancel_right] using (le_abs_self _).trans h1
    have hbdd : BddAbove A := ⟨h + (p₀ i - x i), fun a ha ↦ by
      linarith only [hpq a ha _ (Set.mem_image_of_mem _ hp₀)]⟩
    have hbdd' : BddBelow A := ⟨p₀ i - x i - h, fun a ha ↦ by
      linarith only [hpq _ (Set.mem_image_of_mem _ hp₀) a ha]⟩
    have hsup : sSup A - h ≤ sInf A := le_csInf hne fun b hb ↦ by
      have := csSup_le hne (a := b + h) fun a ha ↦ by linarith only [hpq a ha b hb]
      linarith only [this]
    refine ⟨(sSup A + sInf A) / 2, fun p hp ↦ ?_⟩
    have h1 := le_csSup hbdd (Set.mem_image_of_mem (fun p : Vec d ↦ p i - x i) hp)
    have h2 := csInf_le hbdd' (Set.mem_image_of_mem (fun p : Vec d ↦ p i - x i) hp)
    rw [abs_le]
    constructor <;> linarith only [h1, h2, hsup]
  choose m hm using hmid
  set z : Fin d → ℤ := fun i ↦ max (-N) (min N (round (m i / h))) with hz
  have hzN : ∀ i, -(N : ℝ) ≤ z i ∧ (z i : ℝ) ≤ N := fun i ↦ by
    have h1 : -N ≤ z i := le_max_left _ _
    have h2 : z i ≤ N := max_le (by lia) (min_le_left _ _)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine ⟨z, ?_, fun p hp ↦ ?_⟩
  · refine foCube_subset_cube ?_
    have hn : ‖latticePt (l - 1) z - 0‖ ≤ h * N := by
      rw [sub_zero]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0.le (by exact_mod_cast hN0))).2 fun i ↦ ?_
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, ← hh, Real.norm_eq_abs, abs_mul,
        abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (abs_le.2 (hzN i)) h0.le
    rw [h3, ht]
    linarith only [hn]
  · rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (div_pos (zpow_pos three_pos _) two_pos)]
    intro i
    have hpt := (mem_cube_iff_norm_sub_lt.1 (hS hp))
    have hpi := (norm_le_pi_norm (p - x) i).trans_lt hpt
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, ht] at hpi
    have ham := abs_le.1 (hm i p hp)
    have hr := abs_le.1 (abs_sub_round (m i / h))
    have e : m i / h * h = m i := div_mul_cancel₀ _ h0.ne'
    have hr1 := mul_le_mul_of_nonneg_right hr.1 h0.le
    have hr2 := mul_le_mul_of_nonneg_right hr.2 h0.le
    rw [sub_mul, e] at hr1 hr2
    simp only [Pi.sub_apply, Pi.add_apply, latticePt, Pi.smul_apply, smul_eq_mul, ← hh,
      Real.norm_eq_abs, h3, abs_lt]
    rcases lt_trichotomy (round (m i / h)) (-N) with hlow | hmidr
    · have hzi : z i = -N := max_eq_left ((min_le_right _ _).trans hlow.le)
      have hc : (round (m i / h) : ℝ) ≤ -N - 1 := by
        exact_mod_cast (by lia : round (m i / h) ≤ -N - 1)
      have hc' := mul_le_mul_of_nonneg_right hc h0.le
      rw [hzi, Int.cast_neg]
      constructor <;> linarith only [hpi.1, ham.2, hr2, hc', h0]
    rcases le_or_gt (round (m i / h)) N with hin | hhigh
    · have hzi : z i = round (m i / h) := by
        have hge : -N ≤ round (m i / h) := hmidr.elim (fun e ↦ e.ge) fun e ↦ e.le
        simp only [hz, min_eq_right hin, max_eq_right hge]
      rw [hzi]
      constructor <;> linarith only [ham.1, ham.2, hr1, hr2, h0]
    · have hzi : z i = N := by simp only [hz, min_eq_left hhigh.le, max_eq_right (by lia : -N ≤ N)]
      have hc : (N : ℝ) + 1 ≤ round (m i / h) := by
        exact_mod_cast (by lia : N + 1 ≤ round (m i / h))
      have hc' := mul_le_mul_of_nonneg_right hc h0.le
      rw [hzi]
      constructor <;> linarith only [hpi.2, ham.1, hr1, hc', h0]

/-! ### The amplitude of a forcing at a shell -/

/-- `θ_Q = σ⁻¹ (‖g‖_{L̲²(Q)} + 3^{sk} 𝔥_s(g;Q))` for a cube `Q = x + □_k` (`13:56`, `13:156`). -/
@[expose] noncomputable def foCellSize (σ s : ℝ) (x : Vec d) (k : ℤ) (g : Vec d → Vec d) : ℝ :=
  σ⁻¹ * (normalizedL2On (cube x k) (fun y ↦ vecNorm (g y)) +
    (3 : ℝ) ^ (s * k) * (fracSeminorm s (cube x k) g).toReal)

/-- **`13:53-58`**: `g` has amplitude `θ` at the shell `k` on `U = x + □_t`. The field is in
`H^s(U)`, and the second condition is imposed only when `t ≥ k`. -/
@[expose] def HasFoAmplitude (σ s θ : ℝ) (x : Vec d) (t k : ℤ) (g : Vec d → Vec d) : Prop :=
  MemVectorL2 (cube x t) g ∧ fracSeminorm s (cube x t) g ≠ ∞ ∧
    σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) +
        (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) * foForcing σ s x t g ≤ θ ∧
      (k ≤ t → Real.sqrt ((∑ᶠ z ∈ foCentres d k t,
          foCellSize σ s (x + latticePt (k - 1) z) k g ^ 2) / (foCentres d k t).ncard) ≤ θ)

/-- `𝔥_s(g;Q) ≤ (|U|/|Q|)^{1/2} 𝔥_s(g;U)` for `Q ⊆ U`; in particular the seminorms of the
cells of a field in `H^s(U)` are finite. -/
theorem foFracSeminorm_subset_le {Q U : Set (Vec d)} (h : Q ⊆ U) (hU : volume U ≠ 0)
    (hU' : volume U ≠ ∞) (s : ℝ) (g : Vec d → Vec d) :
    fracSeminorm s Q g ≤ (volume U / volume Q) ^ (1 / 2 : ℝ) * fracSeminorm s U g := by
  unfold fracSeminorm
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc (volume U), ENNReal.mul_inv_cancel hU hU',
    one_mul]
  refine mul_le_mul' le_rfl ((lintegral_mono' (Measure.restrict_mono h le_rfl) fun y ↦ ?_))
  exact lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

/-! ### The oscillations of a function on the cells -/

/-- `k^+ = min {k+2, m_V}`. -/
@[expose] def foPlus (mV k : ℤ) : ℤ := min (k + 2) mV

/-- `U^{[k]} = U + (-3^{k+1}, 3^{k+1})^d`. -/
@[expose] def foNbhd (k : ℤ) (U : Set (Vec d)) : Set (Vec d) :=
  U + Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))

/-- The cubes `c + □_l`, as pairs `(c,l)`, in the definition of `B_φ(U)` for `U = y + □_t`
and `V = x_V + □_{m_V}` (`13:60-64`): those of `Q̃_{k^+}(V)` which meet `U^{[k]}` and, if
`t < k`, those between `U` and `V` with scales in `[t, k^+]`. -/
@[expose] def foCubes (xV : Vec d) (mV k : ℤ) (y : Vec d) (t : ℤ) : Set (Vec d × ℤ) :=
  {q | (q.2 = foPlus mV k ∧
        (∃ z ∈ foCentres d q.2 mV, q.1 = xV + latticePt (q.2 - 1) z) ∧
        (cube q.1 q.2 ∩ foNbhd k (cube y t)).Nonempty) ∨
      (t < k ∧ cube y t ⊆ cube q.1 q.2 ∧ cube q.1 q.2 ⊆ cube xV mV ∧ t ≤ q.2 ∧
        q.2 ≤ foPlus mV k)}

/-- `M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q)` for `Q = x + □_l`. -/
@[expose] noncomputable def foOsc [NeZero d] (s : ℝ) (x : Vec d) (l : ℤ) (φ : Vec d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cubeOscillation (cube x l) l φ) +
    ENNReal.ofReal ((3 : ℝ) ^ ((s - 1) * l)) *
      fracSeminorm s (cube x l) fun y ↦ Pi.single 0 (φ y)

/-- `B^0_φ(U)`, the supremum of `M(Q;φ)` over the cubes of `foCubes`. -/
@[expose] noncomputable def foB0 (xV : Vec d) (mV k : ℤ) (y : Vec d) (t : ℤ)
    (φ : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ q ∈ foCubes xV mV k y t, ENNReal.ofReal (cubeOscillation (cube q.1 q.2) q.2 φ)

/-- `B_φ(U)`, the supremum of `M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q)` over the cubes of `foCubes`. -/
@[expose] noncomputable def foB [NeZero d] (s : ℝ) (xV : Vec d) (mV k : ℤ) (y : Vec d) (t : ℤ)
    (φ : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ q ∈ foCubes xV mV k y t, foOsc s q.1 q.2 φ

/-- `B̄_φ`, the quadratic mean of `M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q)` over `Q̃_{k^+}(V)`. -/
@[expose] noncomputable def foBbar [NeZero d] (s : ℝ) (xV : Vec d) (mV k : ℤ)
    (φ : Vec d → ℝ) : ℝ≥0∞ :=
  ((∑ᶠ z ∈ foCentres d (foPlus mV k) mV,
      foOsc s (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) φ ^ 2) /
    (foCentres d (foPlus mV k) mV).ncard) ^ (1 / 2 : ℝ)

theorem foB0_le_foB [NeZero d] (s : ℝ) (xV : Vec d) (mV k : ℤ) (y : Vec d) (t : ℤ)
    (φ : Vec d → ℝ) : foB0 xV mV k y t φ ≤ foB s xV mV k y t φ :=
  iSup₂_mono fun _ _ ↦ le_self_add

/-- The cubes of `foCubes` lie in `V`. -/
theorem foCubes_subset {xV y : Vec d} {mV k t : ℤ} {q : Vec d × ℤ}
    (hq : q ∈ foCubes xV mV k y t) : cube q.1 q.2 ⊆ cube xV mV := by
  rcases hq with ⟨-, ⟨z, hz, h⟩, -⟩ | h
  · rw [h]
    exact foCentres_cube_subset hz xV
  · exact h.2.2.1

/-- A function of `H¹(V)` has a finite scalar seminorm `𝔥_s(φ;V)`, `s ≤ 1/2`. -/
private theorem foScalarFrac_ne_top [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (x : Vec d) (l : ℤ) (φ : H1Function (cube x l)) :
    fracSeminorm s (cube x l) (fun y ↦ Pi.single 0 (φ.toFun y)) ≠ ∞ := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot : rotCube (1 : Mat d) x l = cube x l := compare_rotCube_one x l
  set φ' : H1Function (rotCube (1 : Mat d) x l) :=
    φ.restrict (by rw [hrot]; exact (cube_isDomain x l).1) hrot.le with hφ'
  set u := H1Function.rigidPull h1 x l φ' with hu
  obtain ⟨C, -, H⟩ := exists_fracSeminorm_le_l2_grad d
  have h := H l s hs hs2 u
  have h0 : fracSeminorm s (openCubeSet (originCube d l)) (fun y ↦ Pi.single 0 (u.toFun y)) =
      fracSeminorm s (cube (0 : Vec d) l) fun y ↦ Pi.single 0 (u.toFun y) := by
    rw [cube_zero_eq]
  rw [h0] at h
  have hpull : (fun y ↦ (Pi.single 0 (u.toFun y) : Vec d)) =
      rigidPullVec 1 x fun y ↦ Pi.single 0 (φ.toFun y) := funext fun y ↦ by
    have h0 : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
    have ht : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    rw [hu, H1Function.rigidPull_toFun]
    simp only [rigidPullVec, ht, h0]
    rfl
  rw [hpull, fracSeminorm_rigidPullVec h1, add_zero, hrot] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- The oscillation of a subcube of `V` is bounded in terms of its scale alone. -/
private theorem foOscillation_le {xV c : Vec d} {mV l : ℤ} (h : cube c l ⊆ cube xV mV)
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube xV mV))) :
    cubeOscillation (cube c l) l φ ≤ (3 : ℝ) ^ (-l) *
      Real.sqrt ((((3 : ℝ) ^ l) ^ d)⁻¹ * ∫ y in cube xV mV, φ y ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (cube c l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top c l).ne
  have hvol := (compare_cube_domain c l).2.2.2
  have hφc : MemLp φ 2 (volume.restrict (cube c l)) :=
    hφ.mono_measure (Measure.restrict_mono h le_rfl)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_nonneg zero_le_three _)
  rw [volumeAverage, hvol]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.2 (pow_nonneg (zpow_nonneg zero_le_three _) _))
  refine (foVariance_le (by rw [hvol]; positivity) hφc).trans ?_
  exact setIntegral_mono_set hφ.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) h.eventuallyLE

/-- `B_φ(U)` (hence `B^0_φ(U)`) is finite for `φ ∈ H¹(V)`. -/
theorem foB_ne_top [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (xV : Vec d) (mV k : ℤ)
    (y : Vec d) (t : ℤ) (φ : H1Function (cube xV mV)) :
    foB s xV mV k y t φ.toFun ≠ ∞ := by
  set C : ℤ → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal ((3 : ℝ) ^ (-l) * Real.sqrt ((((3 : ℝ) ^ l) ^ d)⁻¹ *
      ∫ p in cube xV mV, φ.toFun p ^ 2)) +
    ENNReal.ofReal ((3 : ℝ) ^ ((s - 1) * l)) *
      ((volume (cube xV mV) / ENNReal.ofReal (((3 : ℝ) ^ l) ^ d)) ^ (1 / 2 : ℝ) *
        fracSeminorm s (cube xV mV) fun p ↦ Pi.single 0 (φ.toFun p)) with hC
  have hCtop : ∀ l, C l ≠ ∞ := fun l ↦ by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.div_ne_top (volume_cube_lt_top _ _).ne ?_))
        (foScalarFrac_ne_top hs hs2 _ _ φ))⟩
    exact (ENNReal.ofReal_pos.2 (pow_pos (zpow_pos three_pos _) _)).ne'
  refine ne_top_of_le_ne_top (b := ∑ l ∈ Finset.Icc (min t (foPlus mV k)) (foPlus mV k), C l)
    (ENNReal.sum_ne_top.2 fun l _ ↦ hCtop l) (iSup₂_le fun q hq ↦ ?_)
  have hmem : q.2 ∈ Finset.Icc (min t (foPlus mV k)) (foPlus mV k) := by
    rw [Finset.mem_Icc]
    rcases hq with ⟨h, -⟩ | h
    · exact ⟨h ▸ min_le_right _ _, h.le⟩
    · exact ⟨(min_le_left _ _).trans h.2.2.2.1, h.2.2.2.2⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
  have hsub := foCubes_subset hq
  have hvol : volume (cube q.1 q.2) = ENNReal.ofReal (((3 : ℝ) ^ q.2) ^ d) := by
    rw [← (compare_cube_domain q.1 q.2).2.2.2,
      ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne]
  refine add_le_add (ENNReal.ofReal_le_ofReal (foOscillation_le hsub φ.memL2))
    (mul_le_mul' le_rfl ?_)
  rw [← hvol]
  exact foFracSeminorm_subset_le hsub (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne _ _

end AnomalousScaling.FirstOrder
