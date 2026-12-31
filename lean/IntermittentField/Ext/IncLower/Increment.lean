module

public import IntermittentField.Exponents.Projections.Face
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Ext.IncLower.Local
import IntermittentField.Ext.IncLower.Moments
import IntermittentField.Exponents.Projections.Approx
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Inviscid.Cells.Diff
import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Topology.TietzeExtension

/-!
# The increment lower bound

*The intermittent field*, Lemma 11.7 (08-exponents.tex:350–375). Face-exact approximants give the
finite estimate with a vanishing derivative remainder. Finite Minkowski combines the resulting terms
over the coarse cells.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal

namespace IntermittentField

noncomputable section

private theorem incLower_grid {d : ℕ} [NeZero d] (i : ℤ) (a : ℕ) {j : ℕ} (hj : 2 ≤ j)
    {u : Vec d → ℝ} (hu : Continuous u) {r : ℝ} (hr : 0 < r)
    (hrh : r < (3 : ℝ) ^ i / 3 ^ (a + j))
    (v : Vec d) (hv : Book.Ch02.vecNorm v = 1) {p : ℝ} (hp : 2 ≤ p) :
    let root := originCube d i
    ENNReal.ofReal ((descendantsAverage root a fun Q ↦
      |vecDot v (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u)| ^ p) ^ (1 / p)) ≤
      ENNReal.ofReal ((cubeAverage root fun x ↦ |(u (x + r • v) - u x) / r| ^ p) ^ (1 / p)) +
      ENNReal.ofReal ((32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))) *
        ∑' s : ℕ, ENNReal.ofReal ((1 / 3 : ℝ) ^ s *
          (descendantsAverage root (a + j + s) fun Q ↦
            Book.Ch02.vecNorm (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u) ^ p) ^ (1 / p)) := by
  intro root
  classical
  have hp₀ : 0 < p := zero_lt_two.trans_le hp
  have hpinv : 0 ≤ 1 / p := by positivity
  let Δ := fun x ↦ (u (x + r • v) - u x) / r
  let H := fun x ↦ |Δ x| ^ p
  let X := fun Q : TriadicCube d ↦ |vecDot v (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u)|
  let Y := fun Q : TriadicCube d ↦ Book.Ch02.vecNorm (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u) ^ p
  let A := fun Q ↦ (cubeAverage Q H) ^ (1 / p)
  let C := (32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))
  let t (s : ℕ) := (1 / 3 : ℝ) ^ s * (descendantsAverage root (a + j + s) Y) ^ (1 / p)
  have hY (Q : TriadicCube d) : 0 ≤ Y Q := Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht (s : ℕ) : 0 ≤ t s :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (descendantsAverage_nonneg _ _ _ fun Q _ ↦ hY Q) _)
  have hH (Q : TriadicCube d) : 0 ≤ cubeAverage Q H := by
    rw [cubeAverage_eq_integral_normalizedCubeMeasure]
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hA (Q : TriadicCube d) : 0 ≤ A Q := Real.rpow_nonneg (hH Q) _
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  change ENNReal.ofReal ((descendantsAverage root a fun Q ↦ X Q ^ p) ^ (1 / p)) ≤
    ENNReal.ofReal (A root) + ENNReal.ofReal C * ∑' s : ℕ, ENNReal.ofReal (t s)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let D := 2 / r + (d : ℝ) * (3 : ℝ) ^ (a + j) * (3 : ℝ) ^ (-i)
  have hD : 0 < D := by dsimp [D]; positivity
  let ε : ℝ := δ / D
  have hε : 0 < ε := div_pos (by exact_mod_cast hδ) hD
  obtain ⟨J, happrox⟩ := exists_contDiff_faceExact i hu hε
  obtain ⟨g, hg, hclose, hderiv, hface⟩ := happrox (a + j + J) (by omega)
  let B := ε * (3 : ℝ) ^ (a + j + J) * (3 : ℝ) ^ (-i)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herror : 2 * ε / r + (d : ℝ) * B / 3 ^ J = (δ : ℝ) := by
    calc
      _ = ε * D := by dsimp [B, D]; rw [pow_add]; field_simp
      _ = _ := div_mul_cancel₀ _ hD.ne'
  let W (s : ℕ) (Q : TriadicCube d) :=
    (C * (1 / 3 : ℝ) ^ s) * (descendantsAverage Q (j + s) Y) ^ (1 / p)
  have hW (s : ℕ) (Q : TriadicCube d) : 0 ≤ W s Q := by
    exact mul_nonneg (mul_nonneg hC (by positivity))
      (Real.rpow_nonneg (descendantsAverage_nonneg _ _ _ fun T _ ↦ hY T) _)
  have hlocal (Q : TriadicCube d) (hQ : Q ∈ descendantsAtDepth root a) :
      X Q ≤ (A Q + (δ : ℝ)) + ∑ s ∈ Finset.range (J + 1), W s Q := by
    have hQr : cubeScaleFactor Q / 3 ^ j = (3 : ℝ) ^ i / 3 ^ (a + j) := by
      rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hQ, show root.scale = i from rfl,
        zpow_sub₀ (by norm_num), zpow_natCast, pow_add, div_div]
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hQ
    have hloc := incLower_local_finite Q hj hr (hQr ▸ hrh) v hv hg hu hε.le
      (fun x hx ↦ hclose x (subset_closure (hsub hx))) hB
      (fun x hx l ↦ hderiv x (hsub hx) l) hp J
    have hfaceQ := hface a (by omega) Q hQ
    have hYg (s : ℕ) (hs : s ∈ Finset.range (J + 1)) :
        descendantsAverage Q (j + s) (fun T ↦
          Book.Ch02.vecNorm (cubeFaceGrad (latticePt T.scale T.index) T.scale g) ^ p) =
          descendantsAverage Q (j + s) Y := by
      simp only [descendantsAverage]
      congr 1
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      dsimp only [Y]
      have hdepth : a + (j + s) ≤ a + j + J := by
        have := Finset.mem_range.mp hs
        omega
      rw [hface _ hdepth T (mem_descendantsAtDepth_add hQ hT)]
    rw [hfaceQ] at hloc
    change X Q ≤ A Q + (C * (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s *
      (descendantsAverage Q (j + s) (fun T ↦
        Book.Ch02.vecNorm (cubeFaceGrad (latticePt T.scale T.index) T.scale g) ^ p)) ^ (1 / p)) +
        (2 * ε / r + (d : ℝ) * B / 3 ^ J)) at hloc
    rw [herror, Finset.mul_sum] at hloc
    have he : (∑ s ∈ Finset.range (J + 1), C * ((1 / 3 : ℝ) ^ s *
      (descendantsAverage Q (j + s) (fun T ↦
        Book.Ch02.vecNorm (cubeFaceGrad (latticePt T.scale T.index) T.scale g) ^ p)) ^ (1 / p))) =
        ∑ s ∈ Finset.range (J + 1), W s Q := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hYg s hs]
      exact (mul_assoc _ _ _).symm
    rw [he] at hloc
    linarith only [hloc]
  have hnormA : (descendantsAverage root a (fun Q ↦ A Q ^ p)) ^ (1 / p) = A root := by
    have hi : IntegrableOn H (cubeSet root) volume := by
      rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
      have hΔ : Continuous Δ := ((hu.comp (by fun_prop)).sub hu).div_const r
      exact integrableOn_cube ((Real.continuous_rpow_const hp₀.le).comp hΔ.abs)
    simp_rw [A, fun Q ↦ hpow _ (hH Q)]
    rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn root a H hi]
  have hnormW (s : ℕ) : (descendantsAverage root a (fun Q ↦ W s Q ^ p)) ^ (1 / p) =
      C * t s := by
    let μ := C * (1 / 3 : ℝ) ^ s
    have hμ : 0 ≤ μ := mul_nonneg hC (by positivity)
    have hWpow (Q : TriadicCube d) : W s Q ^ p = μ ^ p * descendantsAverage Q (j + s) Y := by
      change (μ * (descendantsAverage Q (j + s) Y) ^ (1 / p)) ^ p = _
      rw [Real.mul_rpow hμ (Real.rpow_nonneg
        (descendantsAverage_nonneg _ _ _ fun Q _ ↦ hY Q) _), hpow _ (descendantsAverage_nonneg _ _ _
          fun Q _ ↦ hY Q)]
    simp_rw [hWpow]
    rw [descendantsAverage_mul_left, ← descendantsAverage_add_eq_descendantsAverage_descendantsAverage,
      Real.mul_rpow (Real.rpow_nonneg hμ _) (descendantsAverage_nonneg _ _ _ fun Q _ ↦ hY Q),
      ← Real.rpow_mul hμ, mul_one_div_cancel hp₀.ne', Real.rpow_one, ← Nat.add_assoc a j s]
    exact mul_assoc _ _ _
  have hnormδ : (descendantsAverage root a (fun _ ↦ (δ : ℝ) ^ p)) ^ (1 / p) = (δ : ℝ) := by
    rw [descendantsAverage_const_eq, ← Real.rpow_mul δ.coe_nonneg, mul_one_div_cancel hp₀.ne', Real.rpow_one]
  have hFirst := incLower_descendants_moment_le_sum ({()} : Finset Unit) root a (one_le_two.trans hp)
    A (fun _ _ ↦ (δ : ℝ)) hA (fun _ _ ↦ δ.coe_nonneg)
  simp only [Finset.sum_singleton, hnormA, hnormδ] at hFirst
  have hMixed := incLower_descendants_moment_le_sum (Finset.range (J + 1)) root a (one_le_two.trans hp)
    (fun Q ↦ A Q + (δ : ℝ)) W (fun Q ↦ add_nonneg (hA Q) δ.coe_nonneg) hW
  simp_rw [hnormW, ← Finset.mul_sum] at hMixed
  have hreal :
      (descendantsAverage root a (fun Q ↦ X Q ^ p)) ^ (1 / p) ≤
        A root + C * (∑ s ∈ Finset.range (J + 1), t s) + (δ : ℝ) := by
    have hmono := Real.rpow_le_rpow
      (descendantsAverage_nonneg root a (fun Q ↦ X Q ^ p) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (descendantsAverage_le_descendantsAverage root a fun Q hQ ↦
        Real.rpow_le_rpow (abs_nonneg _) (hlocal Q hQ) hp₀.le) hpinv
    linarith only [hmono, hMixed, hFirst]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_add (add_nonneg (hA _) (mul_nonneg hC (Finset.sum_nonneg fun s _ ↦ ht s)))
    δ.coe_nonneg, ENNReal.ofReal_add (hA _) (mul_nonneg hC (Finset.sum_nonneg fun s _ ↦ ht s)),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ ht s), ENNReal.ofReal_coe_nnreal]
  gcongr
  exact ENNReal.sum_le_tsum _

/-- Lemma 11.7, the lower bound for the directional increment on the central ninth. -/
theorem faceGrad_le_increment_lib (d : ℕ) (_hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, ContinuousOn u (closure (cube 0 0)) →
      ∀ n k : ℤ, 3 ≤ k → n + k ≤ -2 → ∀ r : ℝ, (3 : ℝ) ^ n ≤ r → r < (3 : ℝ) ^ (n + 1) →
      ∀ v : Vec d, Book.Ch02.vecNorm v = 1 → ∀ p : ℝ, 2 ≤ p →
        ENNReal.ofReal ((cellAvg (cellIndex d (n + k) (-2)) fun y ↦
            |vecDot v (cubeFaceGrad (latticePt (n + k) y) (n + k) u)| ^ p) ^ (1 / p)) ≤
          ENNReal.ofReal ((volumeAverage (cube 0 (-2)) fun x ↦
              |(u (x + r • v) - u x) / r| ^ p) ^ (1 / p)) +
            ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
              ∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)) *
                (cellAvg (cellIndex d (n + 1 - s) (-2)) fun y ↦
                  Book.Ch02.vecNorm (cubeFaceGrad (latticePt (n + 1 - s) y) (n + 1 - s) u) ^ p) ^
                    (1 / p)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨32 * d, by positivity, ?_⟩
  intro u hu n k hk hnk r hr₁ hr₂ v hv p hp
  let root := originCube d (-2)
  let a := (-2 - (n + k)).toNat
  let j := (k - 1).toNat
  have ha : (a : ℤ) = -2 - (n + k) := Int.toNat_of_nonneg (by omega)
  have hj : (j : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hj₂ : 2 ≤ j := by omega
  have hr : 0 < r := (zpow_pos (by norm_num) n).trans_le hr₁
  have hrh : r < (3 : ℝ) ^ (-2 : ℤ) / 3 ^ (a + j) := by
    rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]
    convert hr₂ using 2
    push_cast
    omega
  have hjR : (j : ℝ) = (k : ℝ) - 1 := by exact_mod_cast hj
  let f : C(closure (cube (0 : Vec d) 0), ℝ) := ⟨fun x ↦ u x, hu.domRestrict⟩
  obtain ⟨U, hU⟩ := ContinuousMap.exists_restrict_eq isClosed_closure f
  have hUeq : Set.EqOn U u (closure (cube (0 : Vec d) 0)) := fun x hx ↦
    congrArg (fun g : C(closure (cube (0 : Vec d) 0), ℝ) ↦ g ⟨x, hx⟩) hU
  have hroot : openCubeSet root = cube 0 (-2) := by
    rw [openCubeSet_eq_cube]
    congr 1
    funext l
    simp [root, originCube]
  have hrootD : cube (0 : Vec d) (-2) ⊆ cube (0 : Vec d) 0 :=
    compare_cube_mono 0 (by norm_num)
  have hface (b : ℕ) (Q : TriadicCube d) (hQ : Q ∈ descendantsAtDepth root b) :
      cubeFaceGrad (latticePt Q.scale Q.index) Q.scale U =
        cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u := by
    have hc : openCubeSet Q = cube (latticePt Q.scale Q.index) Q.scale := openCubeSet_eq_cube Q
    have hsub : cube (latticePt Q.scale Q.index) Q.scale ⊆ cube (0 : Vec d) 0 := by
      rw [← hc]
      exact (openCubeSet_subset_of_mem_descendantsAtDepth hQ).trans (hroot ▸ hrootD)
    have hmeas : MeasurableSet (cube (latticePt Q.scale Q.index) Q.scale) :=
      hc ▸ (isOpen_openCubeSet Q).measurableSet
    funext l
    have he (t : ℝ) (ht : t ∈ Set.Icc (latticePt Q.scale Q.index l - (3 : ℝ) ^ Q.scale / 2)
        (latticePt Q.scale Q.index l + (3 : ℝ) ^ Q.scale / 2)) :
        cubeFaceAvg (latticePt Q.scale Q.index) Q.scale l t U =
          cubeFaceAvg (latticePt Q.scale Q.index) Q.scale l t u := by
      simp only [cubeFaceAvg, volumeAverage]
      congr 1
      refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
      exact hUeq (ivcells_update_mem_closure hsub l x hx t ht)
    have hside : 0 ≤ (3 : ℝ) ^ Q.scale / 2 := by positivity
    simp only [cubeFaceGrad]
    rw [he _ ⟨by linarith only [hside], le_rfl⟩, he _ ⟨le_rfl, by linarith only [hside]⟩]
  have hShift (x : Vec d) (hx : x ∈ cube (0 : Vec d) (-2)) : x + r • v ∈ cube (0 : Vec d) 0 := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at hx ⊢
    have hn : n + 1 ≤ -4 := by omega
    have hr' : r ≤ (3 : ℝ) ^ (-4 : ℤ) := hr₂.le.trans
      (zpow_le_zpow_right₀ (by norm_num) hn)
    have hv₁ := (AnomalousScaling.norm_le_vecNorm v).trans_eq hv
    have hrv : ‖r • v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hv₁ hr.le).trans_eq (mul_one r)
    norm_num at hx hr' ⊢
    exact (norm_add_le _ _).trans_lt (by linarith only [hx, hr', hrv])
  have hvol :
      cubeAverage root (fun x ↦ |(U (x + r • v) - U x) / r| ^ p) =
        volumeAverage (cube 0 (-2)) (fun x ↦ |(u (x + r • v) - u x) / r| ^ p) := by
    rw [cubeAverage_eq_volumeAverage_cube, show latticePt root.scale root.index = 0 by
      funext l
      simp [root, originCube, latticePt]]
    change volumeAverage (cube (0 : Vec d) (-2)) _ = _
    simp only [volumeAverage]
    congr 1
    refine setIntegral_congr_fun (hroot ▸ (isOpen_openCubeSet root).measurableSet) fun x hx ↦ ?_
    have h₁ := hUeq (subset_closure (hrootD hx))
    have h₂ := hUeq (subset_closure (hShift x hx))
    change U x = u x at h₁
    change U (x + r • v) = u (x + r • v) at h₂
    simp only [h₁, h₂]
  have havg (b : ℕ) (m : ℤ) (hm : (-2 : ℤ) - b = m) (P : Vec d → ℝ) :
      descendantsAverage root b (fun Q ↦ P (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale U)) =
        cellAvg (cellIndex d m (-2)) (fun y ↦ P (cubeFaceGrad (latticePt m y) m u)) := by
    have hmb : m ≤ -2 := by omega
    have hD : descendantsAtDepth root b = descendantsAtScale root m := by
      have hh : m ≤ root.scale := hmb
      rw [descendantsAtScale_eq_descendantsAtDepth root hh, show root.scale = -2 from rfl, ← hm]
      congr 1
      omega
    have hfin := finite_cellIndex_of_le (d := d) hmb
    calc
      _ = descendantsAverage root b (fun Q ↦ P (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale u)) := by
        simp only [descendantsAverage]
        congr 1
        exact Finset.sum_congr rfl fun Q hQ ↦ congrArg P (hface b Q hQ)
      _ = _ := by
        change descendantsAverage (originCube d (-2)) b _ = _
        rw [descendantsAverage, hD, ← ncard_cellIndex_eq hmb,
          sum_descendantsAtScale_originCube hmb, finsum_mem_eq_finite_toFinset_sum _ hfin,
          Set.ncard_eq_toFinset_card _ hfin,
          Corollaries.LLN.cellAvg_eq_sum hfin (fun y ↦ P (cubeFaceGrad (latticePt m y) m u)),
          div_eq_inv_mul]
  have hcoarse := havg a (n + k) (by omega) (fun w ↦ |vecDot v w| ^ p)
  have hfine (s : ℕ) := havg (a + j + s) (n + 1 - s) (by push_cast; omega)
    (fun w ↦ Book.Ch02.vecNorm w ^ p)
  have hw (s : ℕ) : (1 / 3 : ℝ) ^ s = (3 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hgrid := incLower_grid (-2) a hj₂ U.continuous hr hrh v hv hp
  change ENNReal.ofReal ((descendantsAverage root a fun Q ↦
    |vecDot v (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale U)| ^ p) ^ (1 / p)) ≤
      ENNReal.ofReal ((cubeAverage root fun x ↦ |(U (x + r • v) - U x) / r| ^ p) ^ (1 / p)) +
      ENNReal.ofReal ((32 * d : ℝ) * (3 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))) *
        ∑' s : ℕ, ENNReal.ofReal ((1 / 3 : ℝ) ^ s *
          (descendantsAverage root (a + j + s) fun Q ↦
            Book.Ch02.vecNorm (cubeFaceGrad (latticePt Q.scale Q.index) Q.scale U) ^ p) ^ (1 / p)) at hgrid
  rw [hcoarse, hvol, hjR] at hgrid
  simp_rw [hfine, hw] at hgrid
  exact hgrid

end

end IntermittentField
