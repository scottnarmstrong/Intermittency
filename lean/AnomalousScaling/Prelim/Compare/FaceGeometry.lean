module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryLaneWindows
public import Algsuperdiff.Section4.Provider.ExcessDecay.SealCaccioppoliGeometry
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shared.Subdivision

/-!
# Cubes meeting a face, and averages

For `l.pre.compare`(b) on `D = □_m`: the well-placed cube `K` of scale `n - 1` around
`z ∈ D`, the cores of the Caccioppoli inequality inside it, and elementary facts about averages.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

theorem compare_mem_cube {c : Vec d} {k : ℤ} {p : Vec d} :
    p ∈ cube c k ↔ ∀ i, |p i - c i| < (3 : ℝ) ^ k / 2 :=
  Root.rootNear_mem_cube_iff

theorem compare_mem_originCube {m : ℤ} {p : Vec d} :
    p ∈ openCubeSet (originCube d m) ↔ ∀ i, |p i| < (3 : ℝ) ^ m / 2 := by
  rw [mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  rw [abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

theorem compare_cube_mono (p : Vec d) {k l : ℤ} (h : k ≤ l) : cube p k ⊆ cube p l := by
  intro q hq
  rw [compare_mem_cube] at hq ⊢
  intro i
  have h3 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h
  exact (hq i).trans_le (by linarith only [h3])

theorem compare_cube_domain (c : Vec d) (k : ℤ) :
    IsOpenBoundedConvexDomain (cube c k) ∧ (cube c k).Nonempty ∧ volume (cube c k) ≠ ∞ ∧
      (volume (cube c k)).toReal = ((3 : ℝ) ^ k) ^ d := by
  rw [← compare_rotCube_one]
  exact ⟨isOpenBoundedConvexDomain_rotCube (one_mem _) c k,
    (rotCube_isDomain (one_mem _) c k).2.2,
    (rotCube_isDomain (one_mem _) c k).2.1.measure_lt_top.ne,
    volume_toReal_rotCube (one_mem _) c k⟩

theorem compare_three_zpow (n : ℤ) :
    (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 ∧ (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ n / 9 ∧
      (3 : ℝ) ^ (n - 3) = (3 : ℝ) ^ n / 27 ∧ (3 : ℝ) ^ (n - 5) = (3 : ℝ) ^ n / 243 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] <;> norm_num

/-- The volume ratios of the cubes and windows used at a face are at most `243^d`. -/
theorem compare_pow_ratio {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ 243 * b) :
    a ^ d ≤ (3 : ℝ) ^ (5 * d) * b ^ d := by
  refine (pow_le_pow_left₀ ha h d).trans_eq ?_
  rw [mul_pow, pow_mul]
  norm_num

/-! ### The well-placed cube -/

/-- Coordinates of the centre `c` of the well-placed cube of scale `n - 1`. -/
private theorem centre_coord {z : Vec d} {m n : ℤ} (hnm : n + 1 ≤ m)
    (hz : z ∈ openCubeSet (originCube d m)) (i : Fin d) :
    let gap := wellPlacedHalfGap m (n - 1)
    let c := wellPlacedCentre z m (n - 1)
    gap = (3 : ℝ) ^ m / 2 - (3 : ℝ) ^ n / 6 ∧ |c i| ≤ gap ∧ |z i - c i| < (3 : ℝ) ^ n / 6 ∧
      (|z i| ≤ gap → c i = z i) ∧ (gap < z i → c i = gap) ∧ (z i < -gap → c i = -gap) := by
  intro gap c
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have htm : 3 * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ m := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hnm
    rwa [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm] at h
  have hgapv : gap = (3 : ℝ) ^ m / 2 - (3 : ℝ) ^ n / 6 := by
    change wellPlacedHalfGap m (n - 1) = _
    rw [wellPlacedHalfGap, (compare_three_zpow n).1]
    ring
  have hgap0 : 0 ≤ gap := by rw [hgapv]; linarith only [htm, ht0]
  have hci : c i = max (-gap) (min gap (z i)) := rfl
  have hz' := abs_lt.1 (compare_mem_originCube.1 hz i)
  have h1 : gap < z i → c i = gap := fun h ↦ by
    rw [hci, min_eq_left h.le, max_eq_right (by linarith only [hgap0])]
  have h2 : z i < -gap → c i = -gap := fun h ↦ by
    rw [hci, min_eq_right (by linarith only [h, hgap0]), max_eq_left h.le]
  have h3 : |z i| ≤ gap → c i = z i := fun h ↦ by
    have h' := abs_le.1 h
    rw [hci, min_eq_right h'.2, max_eq_right h'.1]
  refine ⟨hgapv, abs_le.2 ⟨le_max_left _ _, max_le (by linarith only [hgap0]) (min_le_left _ _)⟩,
    ?_, h3, h1, h2⟩
  rw [abs_lt]
  rcases lt_or_ge gap (z i) with h | h
  · rw [h1 h]
    constructor <;> linarith only [h, hz'.2, hgapv, ht0]
  rcases lt_or_ge (z i) (-gap) with h' | h'
  · rw [h2 h']
    constructor <;> linarith only [h', hz'.1, hgapv, ht0]
  rw [h3 (abs_le.2 ⟨h', h⟩), sub_self]
  constructor <;> linarith only [ht0]

/-- The well-placed cube `K` lies in `D` and in `z + □_n`, and sees the whole of the core around
`z`. -/
theorem compare_wellPlaced {z : Vec d} {m n : ℤ} (hnm : n + 1 ≤ m)
    (hz : z ∈ openCubeSet (originCube d m)) :
    let K := cube (wellPlacedCentre z m (n - 1)) (n - 1)
    K ⊆ openCubeSet (originCube d m) ∧ K ⊆ cube z n ∧
      z - wellPlacedCentre z m (n - 1) ∈ openCubeSet (originCube d (n - 1)) ∧
      cube z (n - 2) ∩ openCubeSet (originCube d m) ⊆ K ∧
      ((∀ i, |z i| ≤ wellPlacedHalfGap m (n - 1)) → wellPlacedCentre z m (n - 1) = z) := by
  intro K
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  obtain ⟨h31, h32, -, -⟩ := compare_three_zpow n
  have hc := centre_coord hnm hz
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_, fun h ↦ funext fun i ↦ (hc i).2.2.2.1 (h i)⟩
  · rw [compare_mem_originCube]
    intro i
    have h1 := abs_lt.1 (compare_mem_cube.1 hp i)
    have h2 := abs_le.1 (hc i).2.1
    have h3 := (hc i).1
    rw [h31] at h1
    exact abs_lt.2 ⟨by linarith only [h1.1, h2.1, h3], by linarith only [h1.2, h2.2, h3]⟩
  · rw [compare_mem_cube]
    intro i
    have h1 := abs_lt.1 (compare_mem_cube.1 hp i)
    have h2 := abs_lt.1 (hc i).2.2.1
    rw [h31] at h1
    exact abs_lt.2 ⟨by linarith only [h1.1, h2.2, ht0], by linarith only [h1.2, h2.1, ht0]⟩
  · rw [mem_openCubeSet_originCube_iff]
    intro i
    have h := abs_lt.1 (hc i).2.2.1
    rw [h31, Pi.sub_apply]
    constructor <;> linarith only [h.1, h.2]
  · rintro p ⟨hp, hpD⟩
    refine compare_mem_cube.2 fun i ↦ ?_
    obtain ⟨hgapv, -, -, h3, h4, h5⟩ := hc i
    have h1 := abs_lt.1 (compare_mem_cube.1 hp i)
    have h2 := abs_lt.1 (compare_mem_originCube.1 hpD i)
    rw [h32] at h1
    rw [h31, abs_lt]
    rcases lt_or_ge (wellPlacedHalfGap m (n - 1)) (z i) with h | h
    · rw [h4 h]
      constructor <;> linarith only [h, h1.1, h2.2, hgapv, ht0]
    rcases lt_or_ge (z i) (-wellPlacedHalfGap m (n - 1)) with h' | h'
    · rw [h5 h']
      constructor <;> linarith only [h', h1.2, h2.1, hgapv, ht0]
    rw [h3 (abs_le.2 ⟨h', h⟩)]
    constructor <;> linarith only [h1.1, h1.2, ht0]

/-- The flush subcube `K'` of scale `n - 3` at a face which `K` touches. -/
theorem compare_flush {z : Vec d} {m n : ℤ} (hnm : n + 1 ≤ m)
    (hz : z ∈ openCubeSet (originCube d m)) {i : Fin d} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hover : wellPlacedHalfGap m (n - 1) < τ * z i) :
    let K := cube (wellPlacedCentre z m (n - 1)) (n - 1)
    let q := flushSubCentre z m (n - 3) i τ
    cube q (n - 3) ⊆ K ∧ q - wellPlacedCentre z m (n - 1) ∈ openCubeSet (originCube d (n - 1)) ∧
      cube q (n - 2) ∩ openCubeSet (originCube d m) ⊆ K := by
  intro K q
  have ht0 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  obtain ⟨h31, h32, h33, -⟩ := compare_three_zpow n
  have hn0 : n - 3 + 2 = n - 1 := by ring
  set c := wellPlacedCentre z m (n - 1) with hc
  have hgapv := (centre_coord hnm hz i).1
  set gap := wellPlacedHalfGap m (n - 1) with hgap
  have h1τ : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  have h2τ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hqr : ∀ r, r ≠ i → q r = c r := fun r hr ↦ by
    change flushSubCentre z m (n - 3) i τ r = c r
    rw [flushSubCentre_apply_of_ne _ _ _ _ hr, hn0]
  have hqi : q i = c i + τ * (((3 : ℝ) ^ n / 3 - (3 : ℝ) ^ n / 27) / 2) := by
    change flushSubCentre z m (n - 3) i τ i = _
    rw [flushSubCentre_apply_self, hn0, h31, h33]
  have hτc : τ * c i = gap := by
    have h := centre_coord hnm hz i
    rcases hτ with rfl | rfl
    · rw [one_mul] at hover ⊢
      exact h.2.2.2.2.1 hover
    · rw [neg_one_mul] at hover ⊢
      rw [hc, h.2.2.2.2.2 (by rw [← hgap]; linarith only [hover]), neg_neg]
  have hτq : ∀ p : Vec d, |p i - q i| =
      |τ * p i - (gap + ((3 : ℝ) ^ n / 3 - (3 : ℝ) ^ n / 27) / 2)| := fun p ↦ by
    have h3 : τ * q i = gap + ((3 : ℝ) ^ n / 3 - (3 : ℝ) ^ n / 27) / 2 := by
      rw [hqi, mul_add, hτc, ← mul_assoc, h2τ, one_mul]
    rw [← h3, ← mul_sub, abs_mul, h1τ, one_mul]
  have hτci : ∀ p : Vec d, |p i - c i| = |τ * p i - gap| := fun p ↦ by
    rw [← hτc, ← mul_sub, abs_mul, h1τ, one_mul]
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · refine compare_mem_cube.2 fun r ↦ ?_
    have h1 := compare_mem_cube.1 hp r
    rw [h33] at h1
    rw [h31]
    rcases eq_or_ne r i with rfl | hr
    · rw [hτci]
      rw [hτq] at h1
      have h1' := abs_lt.1 h1
      exact abs_lt.2 ⟨by linarith only [h1'.1, ht0], by linarith only [h1'.2, ht0]⟩
    · rw [hqr r hr] at h1
      exact h1.trans_le (by linarith only [ht0])
  · rw [mem_openCubeSet_originCube_iff]
    intro r
    rw [h31, Pi.sub_apply]
    rcases eq_or_ne r i with rfl | hr
    · rw [hqi]
      rcases hτ with rfl | rfl <;> constructor <;> linarith only [ht0]
    · rw [hqr r hr, sub_self]
      constructor <;> linarith only [ht0]
  · rintro p ⟨hp, hpD⟩
    refine compare_mem_cube.2 fun r ↦ ?_
    have h1 := compare_mem_cube.1 hp r
    rw [h32] at h1
    rw [h31]
    rcases eq_or_ne r i with rfl | hr
    · rw [hτci]
      rw [hτq] at h1
      have h1' := abs_lt.1 h1
      have h2 : τ * p r < (3 : ℝ) ^ m / 2 := by
        refine (le_abs_self _).trans_lt ?_
        rw [abs_mul, h1τ, one_mul]
        exact compare_mem_originCube.1 hpD r
      exact abs_lt.2 ⟨by linarith only [h1'.1, ht0], by linarith only [h2, hgapv]⟩
    · rw [hqr r hr] at h1
      exact h1.trans_le (by linarith only [ht0])

/-! ### Averages -/

theorem compare_average_nonneg {S : Set (Vec d)} {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ volumeAverage S f :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hf)

/-- An average over a subset of comparable volume. -/
theorem compare_volumeAverage_le {S T : Set (Vec d)} (hST : S ⊆ T) {vS vT K : ℝ}
    (hS : vS ≤ (volume S).toReal) (hvS : 0 < vS) (hT : (volume T).toReal ≤ vT)
    (hK : vT ≤ K * vS) (hK0 : 0 ≤ K) {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hint : IntegrableOn f T) (hTtop : volume T ≠ ∞) :
    volumeAverage S f ≤ K * volumeAverage T f := by
  have hS0 : 0 < (volume S).toReal := lt_of_lt_of_le hvS hS
  have hT0 : 0 < (volume T).toReal :=
    lt_of_lt_of_le hS0 (ENNReal.toReal_mono hTtop (measure_mono hST))
  have h := volumeAverage_le_of_subset hST hT0 hS0 hf0 hint
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (compare_average_nonneg hf0))
  rw [div_le_iff₀ hS0]
  exact hT.trans (hK.trans (mul_le_mul_of_nonneg_left hS hK0))

theorem compare_integrable_vecNormSq {S : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemVectorL2 S F) : IntegrableOn (fun y ↦ vecNormSq (F y)) S :=
  integrableOn_vecDot_of_memVectorL2 hF hF

/-- `|a + b|² ≤ 2|a|² + 2|b|²`, averaged. -/
theorem compare_average_vecNormSq_add_le {S : Set (Vec d)} {F G H : Vec d → Vec d}
    (hF : MemVectorL2 S F) (hG : MemVectorL2 S G) (h : ∀ y, H y = F y + G y)
    (hH : MemVectorL2 S H) :
    volumeAverage S (fun y ↦ vecNormSq (H y)) ≤
      2 * volumeAverage S (fun y ↦ vecNormSq (F y)) +
        2 * volumeAverage S (fun y ↦ vecNormSq (G y)) := by
  have hF' := (compare_integrable_vecNormSq hF).const_mul 2
  have hG' := (compare_integrable_vecNormSq hG).const_mul 2
  have hpt : ∀ y, vecNormSq (H y) ≤ 2 * vecNormSq (F y) + 2 * vecNormSq (G y) := fun y ↦ by
    rw [h]
    simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith only [sq_nonneg (F y i - G y i)]
  have hi := integral_mono (compare_integrable_vecNormSq hH) (hF'.add hG') hpt
  simp only [Pi.add_apply] at hi
  rw [integral_add hF' hG', integral_const_mul, integral_const_mul] at hi
  unfold volumeAverage
  refine (mul_le_mul_of_nonneg_left hi (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
  ring

/-- The energy of a field with symmetric part `ν I`. -/
theorem compare_average_energy {S : Set (Vec d)} {a : CoeffField d} {ν : ℝ}
    (has : ∀ᵐ p ∂volume.restrict S, symmPart (a p) = ν • (1 : Mat d)) (F : Vec d → Vec d) :
    volumeAverage S (fun p ↦ vecDot (F p) (matVecMul (a p) (F p))) =
      ν * volumeAverage S (fun p ↦ vecNormSq (F p)) := by
  have h : ∀ᵐ p ∂volume.restrict S,
      vecDot (F p) (matVecMul (a p) (F p)) = ν * vecNormSq (F p) := by
    filter_upwards [has] with p hp
    have h2 : matVecMul (ν • (1 : Mat d)) (F p) = ν • F p := matVecMul_scalarMatrix ν _
    rw [← vecDot_matVecMul_symmPart, hp, h2]
    exact dotProduct_smul ν _ _
  unfold volumeAverage
  rw [integral_congr_ae h, integral_const_mul]
  ring

theorem compare_average_const {S : Set (Vec d)} (hS : (volume S).toReal ≠ 0) (k : ℝ) :
    volumeAverage S (fun _ ↦ k) = k := by
  rw [volumeAverage, setIntegral_const, measureReal_def, smul_eq_mul, inv_mul_cancel_left₀ hS]

/-- The mean gives the least quadratic deviation. -/
theorem compare_average_sq_sub_le {S : Set (Vec d)} (hS : (volume S).toReal ≠ 0)
    (hfin : volume S ≠ ∞) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict S)) (κ : ℝ) :
    volumeAverage S (fun p ↦ (f p - volumeAverage S f) ^ 2) ≤
      volumeAverage S (fun p ↦ (f p - κ) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin
  set m := volumeAverage S f with hm
  have h1 : Integrable (fun p ↦ (f p - m) ^ 2) (volume.restrict S) :=
    (hf.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun p ↦ f p - m) (volume.restrict S) :=
    (hf.sub (memLp_const m)).integrable one_le_two
  have h3 : ∫ p in S, (f p - m) = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), setIntegral_const,
      measureReal_def, smul_eq_mul, hm, volumeAverage, mul_inv_cancel_left₀ hS, sub_self]
  have h4 : ∫ p in S, (f p - κ) ^ 2 =
      (∫ p in S, (f p - m) ^ 2) + (volume S).toReal * (m - κ) ^ 2 := by
    have hfun : (fun p ↦ (f p - κ) ^ 2) = fun p ↦
        (f p - m) ^ 2 + (m - κ) ^ 2 + 2 * (m - κ) * (f p - m) := funext fun p ↦ by ring
    have h5 : Integrable (fun p ↦ (f p - m) ^ 2 + (m - κ) ^ 2) (volume.restrict S) :=
      h1.add (integrable_const _)
    rw [hfun, integral_add h5 (h2.const_mul _), integral_add h1 (integrable_const _),
      integral_const_mul, h3, mul_zero, add_zero, setIntegral_const, measureReal_def, smul_eq_mul]
  unfold volumeAverage
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [h4]
  exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- `(a + b + c)² ≤ 3(a² + b² + c²)`, averaged, with `b` constant. -/
theorem compare_average_sq_three_le {S : Set (Vec d)} (hS : (volume S).toReal ≠ 0)
    (hfin : volume S ≠ ∞) {f g w : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) (hw : MemLp w 2 (volume.restrict S)) (k : ℝ)
    (h : ∀ p, w p = f p + k + g p) :
    volumeAverage S (fun p ↦ w p ^ 2) ≤
      3 * volumeAverage S (fun p ↦ f p ^ 2) + 3 * k ^ 2 +
        3 * volumeAverage S (fun p ↦ g p ^ 2) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin
  have h1 : Integrable (fun p ↦ 3 * f p ^ 2) (volume.restrict S) := hf.integrable_sq.const_mul 3
  have h2 : Integrable (fun p ↦ 3 * g p ^ 2) (volume.restrict S) := hg.integrable_sq.const_mul 3
  have h3 : Integrable (fun p ↦ 3 * f p ^ 2 + 3 * k ^ 2) (volume.restrict S) :=
    h1.add (integrable_const _)
  have hi : ∫ p in S, w p ^ 2 ≤ ∫ p in S, (3 * f p ^ 2 + 3 * k ^ 2 + 3 * g p ^ 2) := by
    refine integral_mono hw.integrable_sq (h3.add h2) fun p ↦ ?_
    dsimp only
    rw [h]
    nlinarith only [sq_nonneg (f p - k), sq_nonneg (f p - g p), sq_nonneg (k - g p)]
  rw [integral_add h3 h2, integral_add h1 (integrable_const _), integral_const_mul,
    integral_const_mul, setIntegral_const, measureReal_def, smul_eq_mul] at hi
  have h5 := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume S)))
  have e : (volume S).toReal⁻¹ * (3 * ((volume S).toReal * k ^ 2)) = 3 * k ^ 2 := by
    rw [mul_left_comm (3 : ℝ), inv_mul_cancel_left₀ hS]
  rw [mul_add, mul_add, e] at h5
  unfold volumeAverage
  refine h5.trans_eq ?_
  simp only [integral_const_mul]
  ring

/-- `|ξ_j| ≤ |ξ|`. -/
theorem compare_abs_le_vecNorm (ξ : Vec d) (j : Fin d) : |ξ j| ≤ vecNorm ξ := by
  refine abs_le_of_sq_le_sq ?_ (vecNorm_nonneg ξ)
  rw [vecNorm_sq_eq_vecNormSq, sq]
  exact Finset.single_le_sum (f := fun j ↦ ξ j * ξ j) (fun _ _ ↦ mul_self_nonneg _)
    (Finset.mem_univ j)

end AnomalousScaling
