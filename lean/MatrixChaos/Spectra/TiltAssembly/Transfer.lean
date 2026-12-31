module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Addresses.Subdivision
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Spectra.TiltAssembly.CellTime
import MatrixChaos.Spectra.TiltAssembly.Cells
import MatrixChaos.Spectra.Addresses.LowerBound
import MatrixChaos.Spectra.TiltUniform.Nearby
import MatrixChaos.Spectra.TiltUniform.BadTransfer
import MatrixChaos.Spectra.TiltUniform.TransferSum
import MatrixChaos.Spectra.Variational.Geometry

/-! The pathwise part of Step 4 of Lemma 12.9 (`12-spectra.tex:163`): badness and its mass are
transferred from the nets to every tilt, and the address measures give the dimension bound. -/

public section

open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ}

/-- A cell that is bad at a tilt for one of the three tests of the address theorem is bad at every
nearby net tilt with half the tolerance, at large depth. -/
private theorem eventually_badCube_of_nearby [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv0 : 0 < v)
    {K : Set (Fin d → ℝ)} (hK : Bornology.IsBounded K) (hK₀ : K ⊆ sumZero d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {mass : ∀ n : ℕ, TriadicIndex d n → (Fin d → ℝ) → ℝ}
    (hpos : ∀ n k, ∀ θ ∈ K, 0 ≤ mass n k θ) {C : ℝ} (hC : 0 ≤ C)
    {ε : ∀ n : ℕ, TriadicIndex d n → ℝ} (hε : ∀ n k, 0 ≤ ε n k)
    (hcomp : ∀ᶠ n : ℕ in atTop, ∑ k, ε n k ≤ Real.exp (-((d : ℝ) + 2) * cellTime r n) ∧
      ∀ θ ∈ K, ∀ θ' ∈ K, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1)) →
        ∀ k, mass n k θ ≤ C * mass n k θ' + (1 + C) * ε n k)
    {δ : ℝ} (hδ : 0 < δ) :
    let lev (θ : Fin d → ℝ) := qrLevel d v (qrDrift d hd v + spectraK d hd v • θ)
    let rate (θ : Fin d → ℝ) := qrRate d hd v hv0 (qrDrift d hd v + spectraK d hd v • θ)
    ∀ᶠ n : ℕ in atTop, ∀ θ ∈ K, ∀ θ' ∈ K, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1)) →
      ∀ σ : Measure (EuclideanSpace ℝ (Fin d)),
        (∀ k, ENNReal.ofReal (mass n k θ') = σ (triadicCell a hr n k)) →
        (∀ i j : TriadicIndex d n, i ≠ j → σ (triadicCell a hr n i ∩ triadicCell a hr n j) = 0) →
        ∀ k : TriadicIndex d n,
          let u := r / 3 ^ n
          have hu : 0 < u := by dsimp only [u]; positivity
          have hu1 : u ≤ 1 := (div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr1
          let T := tripleCube (a + WithLp.toLp 2 (fun i => u * (k i : ℝ))) u hu
          σ (closure T \ T) = 0 →
          ¬ IsBadCube μ σ (lev θ') (rate θ') (δ / 2) (half_pos hδ) a u hu hu1 (fun i => (k i : ℤ)) →
          ENNReal.ofReal u ^ (lev θ + δ) ≤ μ (triadicCell a hr n k) ∧
            μ T ≤ ENNReal.ofReal u ^ (lev θ - δ) ∧
            (∑ j ∈ triadicNeighbors n k, ENNReal.ofReal (mass n j θ)) ≤
              ENNReal.ofReal u ^ ((d : ℝ) - rate θ - δ) := by
  intro lev rate
  let k₁ := spectraK d hd v
  have hk₁ : 0 < k₁ := spectraK_pos hd hv0
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : Fin d → ℝ)
  have hR' (θ : Fin d → ℝ) (hθ : θ ∈ K) : ‖θ‖ ≤ max R 0 :=
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hθ : ‖θ‖ ≤ R).trans
      (le_max_left _ _)
  let W := -Real.log r + 1
  have hW : 0 ≤ W := by linarith only [Real.log_nonpos hr.le hr1, show W = -Real.log r + 1 from rfl]
  have htend : Tendsto (cellTime r) atTop atTop :=
    tendsto_atTop_mono (natCast_le_cellTime hr hr1) tendsto_natCast_atTop_atTop
  have hB : 0 ≤ k₁ * d * max R 0 * W := by positivity
  filter_upwards [hcomp, htend.eventually (nearbyTilt_goodCell_of_comparison (d := (d : ℝ)) (δ := δ)
    (C := C) (A := 2 * k₁ * W) hδ hC hB), eventually_gt_atTop 0]
    with n hn hgood hn0 θ hθ θ' hθ' hdist σ hσ hface k u hu hu1 T hT hbad
  let t := cellTime r n
  have ht0 : 0 < t := (Nat.cast_pos.2 hn0).trans_le (natCast_le_cellTime hr hr1 n)
  have hdist' : ‖θ - θ'‖ ≤ W / t := by
    rw [← dist_eq_norm]
    refine hdist.trans ?_
    have hm : 0 < Real.log 3 * ((n : ℝ) + 1) :=
      mul_pos (zero_lt_one.trans_le one_le_log_three) (by positivity)
    rw [div_le_div_iff₀ hm ht0, one_mul]
    exact cellTime_le_mesh hr hr1 n
  have hlev : |lev θ - lev θ'| ≤ 2 * k₁ * W / t := by
    refine (abs_tiltLevel_sub_le hd hv0 (hK₀ hθ) (hK₀ hθ')).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdist' (by positivity)
  have hrate : |rate θ - rate θ'| ≤ k₁ * d * max R 0 * W / t := by
    refine (abs_tiltRate_sub_le hd hv0 (hK₀ hθ) (hK₀ hθ') (hR' θ hθ) (hR' θ' hθ')).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdist' (by positivity)
  have hrate0 : 0 ≤ rate θ := by
    change 0 ≤ qrRate d hd v hv0 _
    rw [qrRate_eq_norm_sq]
    positivity
  have hpow (x : ℝ) : ENNReal.ofReal (u ^ x) = ENNReal.ofReal (Real.exp (-x * t)) := by
    rw [show u ^ x = _ from rpow_cellSide hr n x]
  have hpow' (x : ℝ) : ENNReal.ofReal u ^ x = ENNReal.ofReal (Real.exp (-x * t)) := by
    rw [ENNReal.ofReal_rpow_of_pos hu, hpow]
  simp only [IsBadCube, not_or, not_not, not_lt, Int.cast_natCast] at hbad
  obtain ⟨h₁, h₃, hσT⟩ := hbad
  simp only [hpow] at h₁ h₃ hσT
  have hS' : (∑ j ∈ triadicNeighbors n k, mass n j θ') ≤
      Real.exp (-((d : ℝ) - rate θ' - δ / 2) * t) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun j _ => hpos n j θ' hθ']
    simp only [hσ]
    exact (sum_triadicNeighbors_le_tripleCube a hr n k hface hT).trans hσT
  have hS : (∑ j ∈ triadicNeighbors n k, mass n j θ) ≤
      C * (∑ j ∈ triadicNeighbors n k, mass n j θ') +
        (1 + C) * Real.exp (-((d : ℝ) + 2) * t) := by
    refine (Finset.sum_le_sum fun j _ => hn.2 θ hθ θ' hθ' hdist j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    exact (Finset.sum_le_univ_sum_of_nonneg (hε n)).trans hn.1
  have H := hgood hrate0 hlev hrate ⟨h₁.1, h₁.2⟩ ⟨h₃.1, h₃.2⟩ hS' hS
  simp only [hpow']
  refine ⟨H.1.1, H.2.1.2, ?_⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hpos n j θ hθ]
  exact ENNReal.ofReal_le_ofReal H.2.2

private theorem tsum_errors_ne_top {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    {ε : ∀ n : ℕ, TriadicIndex d n → ℝ} (hε : ∀ n k, 0 ≤ ε n k)
    (h : ∀ᶠ n : ℕ in atTop, ∑ k, ε n k ≤ Real.exp (-((d : ℝ) + 2) * cellTime r n)) :
    (∑' n, ∑ k, ENNReal.ofReal ((1 + C) * ε n k)) ≠ ⊤ := by
  have hnn (n : ℕ) (k : TriadicIndex d n) : 0 ≤ (1 + C) * ε n k :=
    mul_nonneg (by linarith) (hε n k)
  have hs : Summable fun n => ∑ k, (1 + C) * ε n k := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_exp_neg_nat.mul_left (1 + C)) ?_
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hnn n k), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (hn.trans (Real.exp_le_exp.2 ?_)) (by linarith)
    have ht := natCast_le_cellTime hr hr1 n
    nlinarith only [ht, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ((Nat.cast_nonneg (α := ℝ) n).trans ht)]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun k (_ : k ∈ Finset.univ) => hnn _ k]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Finset.sum_nonneg fun k _ => hnn n k) hs]
  exact ENNReal.ofReal_ne_top

/-- The pathwise conclusion of Step 4. The masses of all cells of the root cube are consistent and
comparable at nearby tilts, agree with the tilted measures on the nets, and have a summable bad part
there. Then the level set of every tilt of `K` has dimension at least `d - I_θ` in every open set
containing the root. -/
theorem hausdorffDim_exactLevelSet_of_net_badMass [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv0 : 0 < v)
    {K : Set (Fin d → ℝ)} (hK : Bornology.IsBounded K) (hK₀ : K ⊆ sumZero d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) {mass : ∀ n : ℕ, TriadicIndex d n → (Fin d → ℝ) → ℝ}
    (hpos : ∀ n k, ∀ θ ∈ K, 0 ≤ mass n k θ)
    (hcons : ∀ n k, ∀ θ ∈ K, ∑ j, mass (n + 1) (triadicChildren d n (k, j)) θ = mass n k θ)
    (hroot : ∀ θ ∈ K, 0 < mass 0 default θ) {C : ℝ} (hC : 0 ≤ C)
    {ε : ∀ n : ℕ, TriadicIndex d n → ℝ} (hε : ∀ n k, 0 ≤ ε n k)
    (hcomp : ∀ᶠ n : ℕ in atTop, ∑ k, ε n k ≤ Real.exp (-((d : ℝ) + 2) * cellTime r n) ∧
      ∀ θ ∈ K, ∀ θ' ∈ K, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1)) →
        ∀ k, mass n k θ ≤ C * mass n k θ' + (1 + C) * ε n k)
    {T : ℕ → Finset (Fin d → ℝ)} (hTK : ∀ n, (↑(T n) : Set (Fin d → ℝ)) ⊆ K)
    (hTnet : ∀ n : ℕ, ∀ θ ∈ K, ∃ θ' ∈ T n, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1)))
    {σ : (Fin d → ℝ) → Measure (EuclideanSpace ℝ (Fin d))}
    (hσ : ∀ n, ∀ θ ∈ T n, ∀ k, ENNReal.ofReal (mass n k θ) = σ θ (triadicCell a hr n k))
    (hface : ∀ n, ∀ θ ∈ T n, ∀ i j : TriadicIndex d n, i ≠ j →
      σ θ (triadicCell a hr n i ∩ triadicCell a hr n j) = 0)
    (htriple : ∀ n, ∀ θ ∈ T n, ∀ k : TriadicIndex d n,
      let Q := tripleCube (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ))) (r / 3 ^ n)
        (by positivity)
      σ θ (closure Q \ Q) = 0) :
    let lev (θ : Fin d → ℝ) := qrLevel d v (qrDrift d hd v + spectraK d hd v • θ)
    let rate (θ : Fin d → ℝ) := qrRate d hd v hv0 (qrDrift d hd v + spectraK d hd v • θ)
    let bad (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (θ : Fin d → ℝ) : Set (TriadicIndex d n) :=
      {k | IsBadCube μ (σ θ) (lev θ) (rate θ) δ hδ a (r / 3 ^ n) (by positivity)
        ((div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr1) (fun i => (k i : ℤ))}
    (∀ (δ : ℚ) (hδ : (0 : ℝ) < δ), (∑' n, ∑ θ ∈ T n, ∑ k, (bad (δ / 2) (half_pos hδ) n θ).indicator
      (fun k => σ θ (triadicCell a hr n k)) k) ≠ ⊤) →
    ∀ θ ∈ K, rate θ < d → ∀ (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V),
      closedCube a r hr ⊆ V →
        (((d : ℝ) - rate θ : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet μ (lev θ) V hV) := by
  classical
  intro lev rate bad hsum θ hθ hI V hV hVr
  let m (n : ℕ) (k : TriadicIndex d n) : ℝ≥0 := (mass n k θ).toNNReal
  refine hausdorffDim_exactLevelSet_of_summable_addressMass (by omega) μ hI hr hV hVr m
    (fun n k => ?_) (Real.toNNReal_pos.2 (hroot θ hθ)) fun δ hδ => ?_
  · change ∑ j, (mass (n + 1) (triadicChildren d n (k, j)) θ).toNNReal = (mass n k θ).toNNReal
    rw [← hcons n k θ hθ, Real.toNNReal_sum_of_nonneg fun j _ => hpos _ _ θ hθ]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  let good (n : ℕ) (θ : Fin d → ℝ) (k : TriadicIndex d n) : Prop :=
    let u := r / 3 ^ n
    ENNReal.ofReal u ^ (lev θ + δ) ≤ μ (triadicCell a hr n k) ∧
      μ (tripleCube (a + WithLp.toLp 2 (fun i => u * (k i : ℝ))) u
        (by dsimp only [u]; positivity)) ≤
        ENNReal.ofReal u ^ (lev θ - δ) ∧
      (∑ j ∈ triadicNeighbors n k, ENNReal.ofReal (mass n j θ)) ≤
        ENNReal.ofReal u ^ ((d : ℝ) - rate θ - δ)
  let ι := Σ n, TriadicIndex d n
  let Q (n : ℕ) : Finset ι := Finset.univ.map ⟨Sigma.mk n, sigma_mk_injective⟩
  let M (_ : ℕ) (θ : Fin d → ℝ) (i : ι) := ENNReal.ofReal (mass i.1 i.2 θ)
  let badNet (_ : ℕ) (θ : Fin d → ℝ) (i : ι) : Prop := i.2 ∈ bad (δ / 2) (half_pos hδR) i.1 θ
  have hnear := eventually_badCube_of_nearby (μ := μ) hd hv0 hK hK₀ (a := a) hr hr1 hpos hC hε
    hcomp hδR
  have H := tsum_tiltBadMass_ne_top_of_net_comparison (K := K) T hTnet Q M
    (fun _ _ _ _ _ => ENNReal.ofReal_ne_top) (fun _ θ i => ¬ good i.1 θ i.2) badNet
    (fun _ i => ENNReal.ofReal ((1 + C) * ε i.1 i.2)) (C := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (by
      filter_upwards [hnear, hcomp] with n hn hc θ hθ θ' hθ' hdist i hi hbad
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
      refine ⟨not_not.1 fun hnot => hbad (hn θ hθ θ' (hTK n hθ') hdist (σ θ') (hσ n θ' hθ')
        (hface n θ' hθ') k (htriple n θ' hθ' k) hnot), ?_⟩
      change ENNReal.ofReal (mass n k θ) ≤ ENNReal.ofReal C * ENNReal.ofReal (mass n k θ') +
        ENNReal.ofReal ((1 + C) * ε n k)
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hC (hpos n k θ' (hTK n hθ')))
        (mul_nonneg (by linarith) (hε n k))]
      exact ENNReal.ofReal_le_ofReal (hc.2 θ hθ θ' (hTK n hθ') hdist k))
    (by
      convert hsum δ hδR using 4 with n θ' hθ'
      change (∑ i ∈ Q n, Set.indicator {i | badNet n θ' i} (M n θ') i) = _
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (Set.indicator {i | badNet n θ' i} (M n θ')) ⟨n, k⟩ = _
      by_cases hk : k ∈ bad (δ / 2) (half_pos hδR) n θ'
      · rw [indicator_of_mem hk, indicator_of_mem (show (⟨n, k⟩ : ι) ∈ {i | badNet n θ' i} from hk)]
        exact hσ n θ' hθ' k
      · rw [indicator_of_notMem hk,
          indicator_of_notMem (show (⟨n, k⟩ : ι) ∉ {i | badNet n θ' i} from hk)])
    (by simpa only [Q, Finset.sum_map, Function.Embedding.coeFn_mk] using
      tsum_errors_ne_top hr hr1 hC hε (hcomp.mono fun _ h => h.1)) θ hθ
  convert H using 3 with n
  change (∑ k with ¬ good n θ k, ENNReal.ofReal (mass n k θ)) =
    ∑ i ∈ Q n, Set.indicator {i : ι | ¬ good i.1 θ i.2} (M n θ) i
  rw [Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [indicator_apply]
  rfl

end MatrixChaos.Spectra
